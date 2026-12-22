import QMA1D.IndexedRationalTableMachine
import QMA1D.RationalCorePackedBits
import QMA1D.RationalLeastSquaresPacked
import QMA1D.TuringMachineIteration

/-! Exact tape loops for the Part I Gram normalization and least-squares solve. -/

namespace QMA1D

open Turing Matrix Polynomial RationalTapeArithmetic IndexedRationalTable GaussianMatrixProgram

namespace SiteMatrixIteration

abbrev Matrices (n count : ℕ) := Fin count × Indices n n
abbrev State (n count : ℕ) := IndexedRationalTable (Matrices n count)

noncomputable def mat {n count : ℕ} (a : State n count) (k : Fin count) :
    Matrix (Fin n) (Fin n) GaussianRat := inValue (k, ·) a

private theorem mat_bits {n count : ℕ} (a : State n count) (k : Fin count) (i j : Fin n) :
    GaussianRatFitsBits (tableWord a).length (mat a k i j) :=
  inValue_bits (k, ·) a i j

noncomputable def matrixResult {X A : Type} {word : X → List A} {n count : ℕ}
    (F : Fin count → GaussianMatrixProgram word n n) (x : X) : State n count :=
  result (fun i : Matrices n count => component (F i.1) i.2) x

theorem matrixResult_at {X A : Type} {word : X → List A} {n count : ℕ}
    (F : Fin count → GaussianMatrixProgram word n n) (x : X) (k : Fin count) :
    (mat (matrixResult F x) k) = (F k).value x := by
  ext i j : 1
  apply QuadraticAlgebra.ext <;>
    simp only [mat, inValue, Matrix.of_apply, matrixResult, result_entry, component_re, component_im]

private theorem matrixLength_le {n count : ℕ} (a : State n count) (w : ℕ)
    (h : ∀ k i j, GaussianRatFitsBits w (mat a k i j)) :
    (tableWord a).length ≤ Fintype.card (Matrices n count) * (2*w+2) := by
  apply word_length_le
  intro ⟨k,i,j,b⟩
  have E := h k i j
  fin_cases b
  · exact E.1
  · exact E.2

private noncomputable def lsNextProgram {n : ℕ} (k : Fin 3) :
    GaussianMatrixProgram (tableWord (n := Fintype.card (Matrices n 3))) n n :=
  let T := inTable (fun ij : Indices n n => ((0 : Fin 3),ij))
  let B := inTable (fun ij : Indices n n => ((1 : Fin 3),ij))
  let X := inTable (fun ij : Indices n n => ((2 : Fin 3),ij))
  if k = 2 then B.add none (T.mul none X) else inTable (k, ·)

private noncomputable def lsNext {n : ℕ} (a : State n 3) : State n 3 :=
  matrixResult lsNextProgram a

private noncomputable def lsNext_polytime {n : ℕ} :
    TM2ComputableInPolyTime tableWord tableWord (lsNext (n := n)) :=
  write none (fun i : Matrices n 3 => component (lsNextProgram i.1) i.2)

private theorem lsNext_at {n : ℕ} (a : State n 3) (k : Fin 3) :
    (mat (lsNext a) k) = if k = 2 then (mat a 1) + (mat a 0) * (mat a 2) else (mat a k) := by
  simp only [lsNext, matrixResult_at, lsNextProgram]
  split <;> simp only [add_at, mul_at, inTable_at, mat]

private theorem lsIterate_at {n : ℕ} (a : State n 3) (ha : (mat a 2) = 0) (j : ℕ) :
    ((mat ((lsNext^[j]) a) 0) = (mat a 0)) ∧ ((mat ((lsNext^[j]) a) 1) = (mat a 1)) ∧
      ((mat ((lsNext^[j]) a) 2) = finiteLeastSquaresIterate ((mat a 0)) ((mat a 1)) j) := by
  induction j with
  | zero => exact ⟨rfl,rfl,ha⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    simp only [lsNext_at, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
      ite_false, ite_true, ih.1, ih.2.1, ih.2.2, finiteLeastSquaresIterate, eagerFiniteMatrix_eq, and_self]

def lsTape {n : ℕ} (a : ℕ × State n 3) : List (Option (Option RationalWordLetter)) :=
  List.replicate a.1 none ++ (tableWord a.2).map some

private noncomputable def lsWidth (n : ℕ) : Polynomial ℕ :=
  let b := C (n.log2+1) + C (2*n*n+1)*X + 1
  let w := 3*b+4+(3*b+2)*X
  C (Fintype.card (Matrices n 3))*(2*w+2)

/-- The zero-seeded finite least-squares loop, driven by its unary iteration count. -/
noncomputable def lsIterate_polytime {n : ℕ} :
    TM2ComputableInPolyTime (fun a : {a : ℕ × State n 3 // (mat a.2 2) = 0} => lsTape a.val)
      tableWord (fun a => (lsNext^[a.val.1]) a.val.2) := by
  refine machineEncodedIteration_polytime (X := {a : ℕ × State n 3 // mat a.2 2 = 0})
    lsNext_polytime none (fun a => a.val.1) (fun a => a.val.2) (lsWidth n) ?_
  rintro ⟨⟨k,a⟩,ha⟩ j hj
  let p := (tableWord a).length
  let p' := k+p
  let b := n.log2+1+(2*n*n+1)*p'+1
  let w := 3*b+4+(3*b+2)*p'
  have hb : max (n.log2+1) ((2*n*n+1)*p+1) ≤ b := by
    apply max_le
    · dsimp [b]; omega
    · dsimp [b]
      have hp : (2*n*n+1)*p ≤ (2*n*n+1)*p' := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
      omega
  have hpw : p ≤ w :=
    (Nat.le_add_left p k).trans ((Nat.le_mul_of_pos_left p' (by omega : 0 < 3*b+2)).trans (Nat.le_add_left ..))
  have he := lsIterate_at a ha j
  have hf i l := finiteLeastSquaresIterate_bits ((mat a 0)) ((mat a 1)) p j
    (mat_bits a 0) (mat_bits a 1) i l
  have hwidth : ∀ s i l, GaussianRatFitsBits w (mat ((lsNext^[j]) a) s i l) := by
    intro s i l
    fin_cases s
    · change GaussianRatFitsBits w (mat ((lsNext^[j]) a) 0 i l)
      rw [he.1]
      exact (mat_bits a 0 i l).mono hpw
    · change GaussianRatFitsBits w (mat ((lsNext^[j]) a) 1 i l)
      rw [he.2.1]
      exact (mat_bits a 1 i l).mono hpw
    · change GaussianRatFitsBits w (mat ((lsNext^[j]) a) 2 i l)
      rw [he.2.2]
      apply (hf i l).mono
      exact Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (hj.trans (Nat.le_add_right _ _)))
  have h := matrixLength_le _ w hwidth
  simpa only [lsWidth, eval_add, eval_mul, eval_C, eval_X, eval_one, eval_ofNat, b, w, p', p] using h

/-- The state and count generated by a caller suffice to evaluate the matrix inverse iterator. -/
noncomputable def lsIterateResult {n : ℕ} (a : {a : ℕ × State n 3 // (mat a.2 2) = 0}) : State n 3 :=
  (lsNext^[a.val.1]) a.val.2

theorem lsIterateResult_at {n : ℕ} (a : {a : ℕ × State n 3 // (mat a.2 2) = 0}) :
    (mat (lsIterateResult a) 2) = finiteLeastSquaresIterate ((mat a.val.2 0)) ((mat a.val.2 1)) a.val.1 :=
  (lsIterate_at a.val.2 a.property a.val.1).2.2

abbrev GramState (n : ℕ) := ℕ × State n 2
abbrev GramLetter := Unit ⊕ Option RationalWordLetter

def gramWord {n : ℕ} (a : GramState n) : List GramLetter :=
  (unaryRationalWord a.1).map Sum.inl ++ (tableWord a.2).map Sum.inr

private noncomputable def gramKeepCount_polytime {n : ℕ} :
    TM2ComputableInPolyTime (gramWord (n := n)) unaryRationalWord Prod.fst := by
  let F := wordFilterMap_polytime (fun a : GramLetter => a.elim some (fun _ => none)) ()
  refine {toTM2ComputableAux := F.toTM2ComputableAux,time := F.time,outputsFun := ?_}
  intro a
  simpa only [gramWord, List.filterMap_append, List.filterMap_map, Function.comp_def,
    Sum.elim_inl, Sum.elim_inr, List.filterMap_some, List.filterMap_none, List.append_nil]
    using F.outputsFun (gramWord a)

noncomputable def gramKeepTable_polytime {n : ℕ} :
    TM2ComputableInPolyTime (gramWord (n := n)) tableWord Prod.snd := by
  let F := wordFilterMap_polytime (fun a : GramLetter => a.elim (fun _ => none) some) none
  refine {toTM2ComputableAux := F.toTM2ComputableAux,time := F.time,outputsFun := ?_}
  intro a
  simpa only [gramWord, List.filterMap_append, List.filterMap_map, Function.comp_def,
    Sum.elim_inl, Sum.elim_inr, List.filterMap_some, List.filterMap_none, List.nil_append]
    using F.outputsFun (gramWord a)

private noncomputable def gramNextProgram {n : ℕ} (k : Fin 2) :
    GaussianMatrixProgram (tableWord (n := Fintype.card (Matrices n 2))) n n :=
  let G := inTable (fun ij : Indices n n => ((0 : Fin 2),ij))
  let Y := inTable (fun ij : Indices n n => ((1 : Fin 2),ij))
  let D := GaussianMatrixProgram.constant ((3 : GaussianRat) • (1 : Matrix (Fin n) (Fin n) GaussianRat))
  if k = 0 then G else (Y.mul none (D.sub none (G.mul none (Y.mul none Y)))).scale none (constant (2⁻¹))

private noncomputable def gramNext {n : ℕ} (a : GramState n) : GramState n :=
  (a.1, matrixResult gramNextProgram a.2)

private noncomputable def gramNext_polytime {n : ℕ} :
    TM2ComputableInPolyTime gramWord gramWord (gramNext (n := n)) := by
  let W := write none (fun i : Matrices n 2 => component (gramNextProgram i.1) i.2)
  let N := machineComposition_polytime (gramKeepTable_polytime (n := n)) W none
  let F := machineEncodedFanout_polytime (gramKeepCount_polytime (n := n)) N (.inl ()) () none
  exact {toTM2ComputableAux := F.toTM2ComputableAux,time := F.time,outputsFun := F.outputsFun}

private theorem gramNext_at {n : ℕ} (a : GramState n) :
    ((mat (gramNext a).2 0) = (mat a.2 0)) ∧
    ((mat (gramNext a).2 1) = ((2 : GaussianRat)⁻¹) • ((mat a.2 1) * ((3 : GaussianRat) • 1 - (mat a.2 0) * ((mat a.2 1))^2))) := by
  have h : gaussianRatScale (2⁻¹ : ℚ) 1 = (2 : GaussianRat)⁻¹ := by
    apply gaussianRatComplex_injective
    simp only [gaussianRatComplex_scale, map_one, mul_one, map_inv₀, map_ofNat]
    norm_num
  constructor
  · change mat (matrixResult gramNextProgram a.2) 0 = _
    rw [matrixResult_at]
    rfl
  · change mat (matrixResult gramNextProgram a.2) 1 = _
    rw [matrixResult_at]
    simp only [gramNextProgram, show (1 : Fin 2) ≠ 0 by decide, ite_false,
      mul_at, sub_at, constant_at, scale_at, inTable_at, constant_rat, mat, h, pow_two]

private theorem gramIterate_at {n : ℕ} (a : GramState n) (ha : (mat a.2 1) = 1) (j : ℕ) :
    (((gramNext^[j]) a).1 = a.1) ∧ ((mat ((gramNext^[j]) a).2 0) = (mat a.2 0)) ∧
      ((mat ((gramNext^[j]) a).2 1) = eagerGramInverseSqrtNewton ((mat a.2 0)) j) := by
  induction j with
  | zero => exact ⟨rfl,rfl,ha⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply', (gramNext_at _).1, (gramNext_at _).2, ih.2.1, ih.2.2]
    exact ⟨ih.1,rfl,(eagerFiniteMatrix_eq _).symm⟩

abbrev GramInput (n : ℕ) := {a : GramState n // 0 < a.1 ∧ (mat a.2 1) = 1}

def gramCount {n : ℕ} (a : GramInput n) : ℕ := a.val.1.log2+1

def gramFuelTape {n : ℕ} (a : GramInput n) : List (Option GramLetter) :=
  List.replicate (gramCount a) none ++ (gramWord a.val).map some

private noncomputable def gramWidth (n : ℕ) : Polynomial ℕ :=
  let b := C (n.log2+1) + C (2*n*n+1)*X + 1
  let w := 2*((4*b+4)*(2*X)^2+(4*b+4))+2
  X + C (Fintype.card (Matrices n 2))*(2*(w+X)+2)

/-- The Gram loop retains the unary precision that bounds the intermediate words. -/
noncomputable def gramIterate_polytime {n : ℕ} :
    TM2ComputableInPolyTime (gramFuelTape (n := n)) gramWord
      (fun a => (gramNext^[gramCount a]) a.val) := by
  apply machineEncodedIteration_polytime gramNext_polytime (.inl ()) gramCount Subtype.val (gramWidth n)
  intro x j hj
  let a := x.val
  let h := a.1
  let p := (tableWord a.2).length
  let q := gramCount x + (gramWord a).length
  let b := n.log2+1+(2*n*n+1)*q+1
  let w := 2*((4*b+4)*(2*q)^2+(4*b+4))+2
  have hlen : (gramWord a).length = h+p := by
    simp only [gramWord, unaryRationalWord, List.length_append, List.length_map, List.length_replicate, h, p]
  have hq : h+p ≤ q := by dsimp only [q]; rw [hlen]; omega
  have hb : max (n.log2+1) ((2*n*n+1)*p+1) ≤ b := by
    apply max_le
    · dsimp [b]; omega
    · dsimp [b]
      have H := Nat.mul_le_mul_left (2*n*n+1) (show p≤q by omega)
      omega
  have hp : (2 : ℕ)^j ≤ 2*q := by
    apply (Nat.pow_le_pow_right (by decide) hj).trans
    change 2^(h.log2+1) ≤ 2*q
    rw [pow_succ']
    apply Nat.mul_le_mul_left
    have hh : 2^h.log2 ≤ h := (Nat.le_log2 (Nat.ne_of_gt x.property.1)).mp (le_refl h.log2)
    exact hh.trans (by omega)
  have he := gramIterate_at a x.property.2 j
  have hf (i l : Fin n) := eagerGramInverseSqrtNewton_bits ((mat a.2 0)) p (2^j) 0 (mat_bits a.2 0) i l
  have hwidth : ∀ s i l, GaussianRatFitsBits (w+q) (mat ((gramNext^[j]) a).2 s i l) := by
    intro s i l
    fin_cases s
    · change GaussianRatFitsBits (w+q) (mat ((gramNext^[j]) a).2 0 i l)
      rw [he.2.1]
      exact (mat_bits a.2 0 i l).mono (by omega)
    · change GaussianRatFitsBits (w+q) (mat ((gramNext^[j]) a).2 1 i l)
      rw [he.2.2]
      have H := hf i l
      simp only [Nat.log2_two_pow, add_zero, pow_zero, mul_one] at H
      apply H.mono
      refine (show _ ≤ w from ?_).trans (Nat.le_add_right ..)
      dsimp only [w]
      gcongr
  have hw := matrixLength_le _ (w+q) hwidth
  have hL : (gramWord ((gramNext^[j]) a)).length ≤ q + Fintype.card (Matrices n 2)*(2*(w+q)+2) := by
    simp only [gramWord, unaryRationalWord, List.length_append, List.length_map, List.length_replicate, he.1]
    exact Nat.add_le_add (by omega) hw
  simpa only [gramWidth, eval_add, eval_mul, eval_C, eval_X, eval_one, eval_ofNat, eval_pow, b, w, q] using hL

noncomputable def gramIterateResult {n : ℕ} (a : GramInput n) : GramState n :=
  (gramNext^[gramCount a]) a.val

theorem gramIterateResult_at {n : ℕ} (a : GramInput n) :
    (mat (gramIterateResult a).2 1) = eagerGramInverseSqrtNewton ((mat a.val.2 0)) (a.val.1.log2+1) :=
  (gramIterate_at a.val a.property.2 (gramCount a)).2.2

end SiteMatrixIteration

end QMA1D

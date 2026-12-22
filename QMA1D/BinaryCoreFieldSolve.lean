import QMA1D.BinaryGaussianExpressions
import QMA1D.BinaryGaussianRatMatrixOps
import QMA1D.RationalCoreSiteFields
import QMA1D.FieldSolveBits

/-! Charged Pauli readout and Cramer solve for the three core counterfields. -/

namespace QMA1D

open Matrix BinaryRationalExpression

set_option maxHeartbeats 1500000

def binaryCorePauliExpression (A : Matrix (Fin 2) (Fin 2) BinaryGaussianRat) (a : PauliAxis) : BinaryRationalExpression :=
  let e (i j : Fin 2) := (BinaryGaussianExpression.constant (gaussianRatPauli a i j)).mul (BinaryGaussianExpression.word (A j i))
  (BinaryGaussianExpression.sumFin (fun i => BinaryGaussianExpression.sumFin (e i))).re.div (inputConstant 2)

theorem binaryCorePauliExpression_value (A : Matrix (Fin 2) (Fin 2) BinaryGaussianRat) (a : PauliAxis) :
    (binaryCorePauliExpression A a).value=referenceRationalPauli a (A.map BinaryGaussianRat.value) := by
  let e (i j : Fin 2) := (BinaryGaussianExpression.constant (gaussianRatPauli a i j)).mul (BinaryGaussianExpression.word (A j i))
  simp only [binaryCorePauliExpression,div_value,inputConstant_value]
  change ((BinaryGaussianExpression.sumFin (fun i => BinaryGaussianExpression.sumFin (e i))).value).re/2=_
  simp only [BinaryGaussianExpression.sumFin_value,BinaryGaussianExpression.mul_value,BinaryGaussianExpression.word_value,
    BinaryGaussianExpression.constant_value,e,referenceRationalPauli,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.map_apply]

theorem binaryCorePauliExpression_spec : ∃ c : ℕ, ∀ (A : Matrix (Fin 2) (Fin 2) BinaryGaussianRat) (a : PauliAxis) (w : ℕ),
    (∀ i j, (A i j).fits w) →
    let R := (binaryCorePauliExpression A a).run
    R.1.Canonical ∧ R.1.value=referenceRationalPauli a (A.map BinaryGaussianRat.value) ∧
      RatFitsBits (44*(w+c+1)) R.1.value ∧ R.2≤44*stepBudget (44*(w+c+1)) := by
  obtain ⟨c,hC⟩ := finiteGaussianEntryBits (fun ij : PauliAxis × Fin 2 × Fin 2 => gaussianRatPauli ij.1 ij.2.1 ij.2.2)
  refine ⟨c+2,?_⟩
  intro A a w hA R
  let W := w+(c+2)
  let e (i j : Fin 2) := (BinaryGaussianExpression.constant (gaussianRatPauli a i j)).mul (BinaryGaussianExpression.word (A j i))
  have hL (i j : Fin 2) : (e i j).literalsBounded W := BinaryGaussianExpression.mul_literals
    (BinaryGaussianExpression.constant_literals ((hC (a,i,j)).mono (by dsimp only [W]; omega)))
    (BinaryGaussianExpression.word_literals (BinaryGaussianRat.fits_mono (hA j i) (by dsimp only [W]; omega)))
  have hw : 0<W := by dsimp only [W]; omega
  have h₂ : RatFitsBits W (2 : ℚ) := ratFitsBits_mono (by dsimp only [W]; omega) (by norm_num [RatFitsBits] : RatFitsBits 2 (2:ℚ))
  have hE : (binaryCorePauliExpression A a).literalsBounded W :=
    ⟨(BinaryGaussianExpression.sumFin_literals _ hw (fun i => BinaryGaussianExpression.sumFin_literals _ hw (hL i))).1,
      inputConstant_bound 2 W h₂⟩
  have hS (i j : Fin 2) : (e i j).sizeBounded 8 := BinaryGaussianExpression.mul_size (s := 1) (t := 1) ⟨le_rfl,le_rfl⟩ ⟨le_rfl,le_rfl⟩
  have hs : (BinaryGaussianExpression.sumFin (fun i => BinaryGaussianExpression.sumFin (e i))).sizeBounded 41 :=
    BinaryGaussianExpression.sumFin_size _ (fun i => BinaryGaussianExpression.sumFin_size _ (hS i))
  have hSize : (binaryCorePauliExpression A a).size≤44 := Nat.add_le_add_right (Nat.add_le_add_right hs.1 1) 2
  obtain ⟨hCan,he,hB,hCost⟩ := (binaryCorePauliExpression A a).run_spec W 44 hE hSize
  exact ⟨hCan,he.trans (binaryCorePauliExpression_value A a),hB,hCost⟩

def binaryCorePauliDeterminantExpression (M : Matrix PauliAxis PauliAxis BinaryRational) : BinaryRationalExpression :=
  let T (a b c : PauliAxis) := ((word (M .X a)).mul (word (M .Y b))).mul (word (M .Z c))
  (((((T .X .Y .Z).sub (T .X .Z .Y)).sub (T .Y .X .Z)).add (T .Y .Z .X)).add (T .Z .X .Y)).sub (T .Z .Y .X)

theorem binaryCorePauliDeterminantExpression_value (M : Matrix PauliAxis PauliAxis BinaryRational) :
    (binaryCorePauliDeterminantExpression M).value=corePauliDeterminant (M.map BinaryRational.value) := by
  simp [binaryCorePauliDeterminantExpression,corePauliDeterminant]

private theorem binaryCorePauliDeterminantExpression_size (M : Matrix PauliAxis PauliAxis BinaryRational) :
    (binaryCorePauliDeterminantExpression M).size=38 := rfl

private theorem binaryCorePauliDeterminantExpression_literals (M : Matrix PauliAxis PauliAxis BinaryRational) {w : ℕ}
    (hM : ∀ i j, (M i j).Canonical ∧ RatFitsBits w (M i j).value) :
    (binaryCorePauliDeterminantExpression M).literalsBounded w := by
  have h (a b c : PauliAxis) : (((word (M .X a)).mul (word (M .Y b))).mul (word (M .Z c))).literalsBounded w :=
    ⟨⟨hM _ _,hM _ _⟩,hM _ _⟩
  exact ⟨⟨⟨⟨⟨h _ _ _,h _ _ _⟩,h _ _ _⟩,h _ _ _⟩,h _ _ _⟩,h _ _ _⟩

def binaryCoreFieldSolveExpression (M : Matrix PauliAxis PauliAxis BinaryRational) (u : PauliAxis → BinaryRational) (i : PauliAxis) :
    BinaryRationalExpression := (binaryCorePauliDeterminantExpression (M.updateCol i u)).div (binaryCorePauliDeterminantExpression M)

theorem binaryCoreFieldSolveExpression_spec (M : Matrix PauliAxis PauliAxis BinaryRational) (u : PauliAxis → BinaryRational)
    (i : PauliAxis) (w : ℕ) (hM : ∀ a b, (M a b).Canonical ∧ RatFitsBits w (M a b).value)
    (hu : ∀ a, (u a).Canonical ∧ RatFitsBits w (u a).value) :
    let R := (binaryCoreFieldSolveExpression M u i).run
    R.1.Canonical ∧ R.1.value=corePauliDeterminant ((M.map BinaryRational.value).updateCol i (fun a => (u a).value))/
      corePauliDeterminant (M.map BinaryRational.value) ∧ RatFitsBits (78*(w+1)) R.1.value ∧ R.2≤78*stepBudget (78*(w+1)) := by
  intro R
  let E := binaryCoreFieldSolveExpression M u i
  have hU (a b : PauliAxis) : ((M.updateCol i u) a b).Canonical ∧ RatFitsBits w ((M.updateCol i u) a b).value := by
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact hu a
    · exact hM a b
  have hL : E.literalsBounded w := ⟨binaryCorePauliDeterminantExpression_literals _ hU,binaryCorePauliDeterminantExpression_literals _ hM⟩
  have hS : E.size≤78 := by simp [E,binaryCoreFieldSolveExpression,binaryCorePauliDeterminantExpression_size]
  obtain ⟨hc,he,hB,hC⟩ := E.run_spec w 78 hL hS
  refine ⟨hc,he.trans ?_,hB,hC⟩
  have hEq : (M.updateCol i u).map BinaryRational.value=(M.map BinaryRational.value).updateCol i (fun a => (u a).value) := by
    ext a b : 1
    by_cases h : b=i <;> simp [Matrix.updateCol_apply,h]
  simp [E,binaryCoreFieldSolveExpression,binaryCorePauliDeterminantExpression_value,hEq]

def binaryCoreControlCompression (W : Matrix (Fin 8) (Fin 2) BinaryGaussianRat) (a : PauliAxis) :
    Matrix (Fin 2) (Fin 2) BinaryGaussianRat × ℕ :=
  binaryGaussianRatPullback W (eagerFiniteMatrix ((referenceRationalCoreControl a).map binaryEncodeGaussianRat))

theorem binaryCoreControlCompression_spec : ∃ c : ℕ, ∀ (W : Matrix (Fin 8) (Fin 2) BinaryGaussianRat) (a : PauliAxis) (w : ℕ),
    (∀ i j, (W i j).fits w) →
    let R := binaryCoreControlCompression W a
    R.1.map BinaryGaussianRat.value=referenceRationalControlCompression (W.map BinaryGaussianRat.value) a ∧
      (∀ i j, (R.1 i j).fits (binaryGaussianRatPullbackWidth 8 (w+c))) ∧ R.2≤binaryGaussianRatPullbackBudget 8 2 (w+c) := by
  obtain ⟨c,hC⟩ := finiteGaussianEntryBits (fun ij : PauliAxis × Fin 8 × Fin 8 => referenceRationalCoreControl ij.1 ij.2.1 ij.2.2)
  refine ⟨c+1,?_⟩
  intro W a w hW R
  let A := eagerFiniteMatrix ((referenceRationalCoreControl a).map binaryEncodeGaussianRat)
  have hAV : A.map BinaryGaussianRat.value=referenceRationalCoreControl a := by
    ext i j : 1
    simp only [A,Matrix.map_apply,eagerFiniteMatrix_apply,binaryEncodeGaussianRat_value]
  have hA (i j : Fin 8) : (A i j).fits (w+(c+1)) := by
    simp only [A,eagerFiniteMatrix_apply,Matrix.map_apply]
    exact binaryEncodeGaussianRat_fits ((hC (a,i,j)).mono (by omega))
  obtain ⟨hExact,hFit,hCost⟩ := binaryGaussianRatPullback_spec W A (w+(c+1)) (by omega)
    (fun i j => BinaryGaussianRat.fits_mono (hW i j) (Nat.le_add_right ..)) hA
  rw [hAV] at hExact
  exact ⟨hExact,hFit,hCost⟩

def binaryCoreFieldMatrix (W : Matrix (Fin 8) (Fin 2) BinaryGaussianRat) : Matrix PauliAxis PauliAxis BinaryRational × ℕ :=
  let P := eagerFiniteVector fun j : Fin 3 => binaryCoreControlCompression W (responseAxisEquiv.symm j)
  let R := eagerFiniteMatrix (Matrix.of fun (i j : Fin 3) => (binaryCorePauliExpression (P j).1 (responseAxisEquiv.symm i)).run)
  (Matrix.of fun i j => (R (responseAxisEquiv i) (responseAxisEquiv j)).1,
    (∑ j, (P j).2)+(∑ i, ∑ j, (R i j).2)+64*3+12)

def binaryCoreFieldMatrixWidth (c d w : ℕ) : ℕ := 44*(binaryGaussianRatPullbackWidth 8 (w+c)+d+1)

def binaryCoreFieldMatrixBudget (c d w : ℕ) : ℕ :=
  3*binaryGaussianRatPullbackBudget 8 2 (w+c)+9*(44*stepBudget (binaryCoreFieldMatrixWidth c d w))+64*3+12

attribute [local irreducible] binaryCoreControlCompression binaryCorePauliExpression

theorem binaryCoreFieldMatrix_spec : ∃ c d : ℕ, ∀ (W : Matrix (Fin 8) (Fin 2) BinaryGaussianRat) (w : ℕ),
    (∀ i j, (W i j).fits w) →
    let R := binaryCoreFieldMatrix W
    R.1.map BinaryRational.value=referenceRationalFieldMatrix (W.map BinaryGaussianRat.value) ∧
      (∀ a b, (R.1 a b).Canonical ∧ RatFitsBits (binaryCoreFieldMatrixWidth c d w) (R.1 a b).value) ∧
      R.2≤binaryCoreFieldMatrixBudget c d w := by
  obtain ⟨c,hC⟩ := binaryCoreControlCompression_spec
  obtain ⟨d,hP⟩ := binaryCorePauliExpression_spec
  refine ⟨c,d,?_⟩
  intro W w hW Out
  let P := eagerFiniteVector fun j : Fin 3 => binaryCoreControlCompression W (responseAxisEquiv.symm j)
  let R := eagerFiniteMatrix (Matrix.of fun (i j : Fin 3) => (binaryCorePauliExpression (P j).1 (responseAxisEquiv.symm i)).run)
  let V := binaryGaussianRatPullbackWidth 8 (w+c)
  let C := binaryCoreFieldMatrixWidth c d w
  have hP' (j : Fin 3) : (P j).1.map BinaryGaussianRat.value=referenceRationalControlCompression (W.map BinaryGaussianRat.value) (responseAxisEquiv.symm j) ∧
      (∀ i k, ((P j).1 i k).fits V) ∧ (P j).2≤binaryGaussianRatPullbackBudget 8 2 (w+c) := by
    simpa only [P,eagerFiniteVector_eq,V] using hC W (responseAxisEquiv.symm j) w hW
  have hR (i j : Fin 3) := hP (P j).1 (responseAxisEquiv.symm i) V (hP' j).2.1
  refine ⟨?_,fun a b => ?_,?_⟩
  · ext a b : 1
    simp only [Out,binaryCoreFieldMatrix,Matrix.map_apply,Matrix.of_apply,eagerFiniteMatrix_apply,Equiv.symm_apply_apply,
      referenceRationalFieldMatrix]
    have he := (hR (responseAxisEquiv a) (responseAxisEquiv b)).2.1
    rw [(hP' (responseAxisEquiv b)).1] at he
    simpa only [Equiv.symm_apply_apply,referenceRationalPauli] using he
  · simp only [Out,binaryCoreFieldMatrix,Matrix.of_apply,eagerFiniteMatrix_apply]
    exact ⟨(hR (responseAxisEquiv a) (responseAxisEquiv b)).1,(hR (responseAxisEquiv a) (responseAxisEquiv b)).2.2.1⟩
  · have hPC : (∑ j : Fin 3, (P j).2)≤3*binaryGaussianRatPullbackBudget 8 2 (w+c) := by
      calc
        _ ≤ ∑ _ : Fin 3, binaryGaussianRatPullbackBudget 8 2 (w+c) := Finset.sum_le_sum (fun j _ => (hP' j).2.2)
        _ = _ := by simp
    have hRC : (∑ i : Fin 3, ∑ j : Fin 3, (R i j).2)≤9*(44*stepBudget C) := by
      calc
        _ ≤ ∑ _ : Fin 3, ∑ _ : Fin 3, (44*stepBudget C) := Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => by
          simpa only [R,eagerFiniteMatrix_apply,Matrix.of_apply,C,binaryCoreFieldMatrixWidth,V] using (hR i j).2.2.2))
        _ = _ := by
          simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Nat.mul_assoc]
          rfl
    change (∑ j : Fin 3, (P j).2)+(∑ i : Fin 3, ∑ j : Fin 3, (R i j).2)+64*3+12≤_
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hPC hRC) _) _

def binaryCoreFields (M : Matrix PauliAxis PauliAxis BinaryRational) (u : PauliAxis → BinaryRational) :
    (PauliAxis → BinaryRational) × ℕ :=
  let R := eagerFiniteVector fun i : Fin 3 => (binaryCoreFieldSolveExpression M u (responseAxisEquiv.symm i)).run
  ((fun a => (R (responseAxisEquiv a)).1),(∑ i, (R i).2)+3)

theorem binaryCoreFields_spec (M : Matrix PauliAxis PauliAxis BinaryRational) (u : PauliAxis → BinaryRational) (w : ℕ)
    (hM : ∀ a b, (M a b).Canonical ∧ RatFitsBits w (M a b).value) (hu : ∀ a, (u a).Canonical ∧ RatFitsBits w (u a).value) :
    let R := binaryCoreFields M u
    (∀ a, (R.1 a).Canonical ∧ (R.1 a).value=corePauliDeterminant ((M.map BinaryRational.value).updateCol a (fun i => (u i).value))/
      corePauliDeterminant (M.map BinaryRational.value) ∧ RatFitsBits (78*(w+1)) (R.1 a).value) ∧
      R.2≤3*(78*stepBudget (78*(w+1)))+3 := by
  intro R
  have h (i : PauliAxis) := binaryCoreFieldSolveExpression_spec M u i w hM hu
  refine ⟨fun a => ?_,?_⟩
  · simp only [R,binaryCoreFields,eagerFiniteVector_eq,Equiv.symm_apply_apply]
    exact ⟨(h a).1,(h a).2.1,(h a).2.2.1⟩
  · simp only [R,binaryCoreFields,eagerFiniteVector_eq]
    apply Nat.add_le_add_right
    calc
      _ ≤ ∑ _ : Fin 3, (78*stepBudget (78*(w+1))) := Finset.sum_le_sum (fun i _ => (h (responseAxisEquiv.symm i)).2.2.2)
      _ = _ := by simp

end QMA1D

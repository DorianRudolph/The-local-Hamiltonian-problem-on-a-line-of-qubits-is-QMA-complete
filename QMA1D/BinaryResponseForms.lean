import QMA1D.BinaryResponseGram
import QMA1D.BinaryCalibrationLoop
import QMA1D.ResponseRationalForms

/-! Charged calculation of the Pauli response forms supplied to the calibration iteration. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000

def binaryResponsePauliForm (G : Matrix (Fin 24) (Fin 24) BinaryGaussianRat)
    (a : Fin 9) (j k : Fin 6) : BinaryGaussianRat × ℕ :=
  let A : Matrix (Fin 1) (Fin 4) BinaryGaussianRat := Matrix.of fun _ u =>
    binaryEncodeGaussianRat (gaussianIntRat (responsePauliTraceCoefficient a u))
  let B : Matrix (Fin 4) (Fin 1) BinaryGaussianRat := Matrix.of fun u _ =>
    G (responseGramIndex j (responsePauliTraceColumn a u)) (responseGramIndex k u)
  let P := binaryGaussianRatMatrixEntry A B 0 0
  let R := P.1.scale (binaryEncodeRational (1/4))
  (R.1,P.2+R.2+12)

def binaryResponsePauliFormWidth (w : ℕ) : ℕ := 3+37*(w+1)

def binaryResponsePauliFormBudget (w : ℕ) : ℕ :=
  binaryGaussianRatMatrixEntryBudget 4 w+2*rationalInstructionBudget 0 (37*(w+1))+14

theorem binaryResponsePauliForm_spec : ∃ c : ℕ, ∀ (G : Matrix (Fin 24) (Fin 24) BinaryGaussianRat) (w : ℕ)
    (a : Fin 9) (j k : Fin 6), (∀ i l, (G i l).fits w) →
    let R := binaryResponsePauliForm G a j k
    R.1.value=responseRationalPauliForm (G.map BinaryGaussianRat.value) a j k ∧
      R.1.fits (binaryResponsePauliFormWidth (w+c)) ∧ R.2≤binaryResponsePauliFormBudget (w+c) := by
  obtain ⟨r,hr⟩ := finiteRatEntryBits (fun u : Fin 9 × Fin 4 => (gaussianIntRat (responsePauliTraceCoefficient u.1 u.2)).re)
  obtain ⟨s,hs⟩ := finiteRatEntryBits (fun u : Fin 9 × Fin 4 => (gaussianIntRat (responsePauliTraceCoefficient u.1 u.2)).im)
  refine ⟨r+s+3,?_⟩
  intro G w a j k hG R
  let W := w+(r+s+3)
  let A : Matrix (Fin 1) (Fin 4) BinaryGaussianRat := Matrix.of fun _ u =>
    binaryEncodeGaussianRat (gaussianIntRat (responsePauliTraceCoefficient a u))
  let B : Matrix (Fin 4) (Fin 1) BinaryGaussianRat := Matrix.of fun u _ =>
    G (responseGramIndex j (responsePauliTraceColumn a u)) (responseGramIndex k u)
  let P := binaryGaussianRatMatrixEntry A B 0 0
  let q := binaryEncodeRational (1/4)
  let V := 37*(W+1)
  have hA (i : Fin 1) (u : Fin 4) : (A i u).fits W := binaryEncodeGaussianRat_fits
    ⟨ratFitsBits_mono (by dsimp only [W]; omega) (hr (a,u)),ratFitsBits_mono (by dsimp only [W]; omega) (hs (a,u))⟩
  have hB (i : Fin 4) (u : Fin 1) : (B i u).fits W := BinaryGaussianRat.fits_mono (hG _ _) (by dsimp only [W]; omega)
  obtain ⟨hP,hPV,hPC⟩ := binaryGaussianRatMatrixEntry_spec A B 0 0 W (by dsimp only [W]; omega) hA hB
  have hq : q.Canonical ∧ RatFitsBits 3 q.value := by
    exact ⟨binaryEncodeRational_canonical _,by rw [show q.value=_ from binaryEncodeRational_exact _]; norm_num [RatFitsBits]⟩
  obtain ⟨hR,hRf⟩ := BinaryGaussianRat.scale_spec q P.1 3 V hq hP
  have hRC := BinaryGaussianRat.scale_cost q P.1 V ⟨hq.1,ratFitsBits_mono (by dsimp only [V]; omega) hq.2⟩ hP
  refine ⟨?_,hRf,?_⟩
  · change (P.1.scale q).1.value=_
    rw [hR,show P.1.value=_ from hPV,responseRationalPauliForm]
    simp only [q,binaryEncodeRational_exact,Matrix.mul_apply,Matrix.map_apply,A,B,Matrix.of_apply,binaryEncodeGaussianRat_value]
  · change P.2≤_ at hPC
    change (P.1.scale q).2≤_ at hRC
    change P.2+(P.1.scale q).2+12≤_
    change _≤binaryGaussianRatMatrixEntryBudget 4 W+2*rationalInstructionBudget 0 V+14
    omega

def binaryResponseFormEntry (G : Matrix (Fin 24) (Fin 24) BinaryGaussianRat)
    (a : Fin 9) (j k : Fin 12) : BinaryRational × ℕ :=
  let z := binaryResponsePauliForm G a ⟨j.val%6,Nat.mod_lt _ (by decide)⟩ ⟨k.val%6,Nat.mod_lt _ (by decide)⟩
  let q := if j.val<6 then if k.val<6 then z.1.re else z.1.im.negate else if k.val<6 then z.1.im else z.1.re
  (q,z.2+4)

attribute [local irreducible] binaryResponsePauliForm responseRationalPauliForm

theorem binaryResponseFormEntry_spec : ∃ c : ℕ, ∀ (G : Matrix (Fin 24) (Fin 24) BinaryGaussianRat) (w : ℕ)
    (a : Fin 9) (j k : Fin 12), (∀ i l, (G i l).fits w) →
    let R := binaryResponseFormEntry G a j k
    R.1.Canonical ∧ R.1.value=responseRationalForms (G.map BinaryGaussianRat.value) a j k ∧
      RatFitsBits (binaryResponsePauliFormWidth (w+c)) R.1.value ∧ R.2≤binaryResponsePauliFormBudget (w+c)+4 := by
  obtain ⟨c,hForm⟩ := binaryResponsePauliForm_spec
  refine ⟨c,?_⟩
  intro G w a j k hG R
  let z := binaryResponsePauliForm G a ⟨j.val%6,Nat.mod_lt _ (by decide)⟩ ⟨k.val%6,Nat.mod_lt _ (by decide)⟩
  obtain ⟨hZ,hF,hC⟩ := hForm G w a _ _ hG
  change z.1.value=_ at hZ
  have hRe := congrArg QuadraticAlgebra.re hZ
  have hIm := congrArg QuadraticAlgebra.im hZ
  have hNeg : z.1.im.negate.Canonical ∧ RatFitsBits (binaryResponsePauliFormWidth (w+c)) z.1.im.negate.value :=
    ⟨BinaryRational.negate_canonical hF.2.1,z.1.im.negate_exact.symm ▸ ratFitsBits_neg hF.2.2⟩
  simp only [R,binaryResponseFormEntry,responseRationalForms]
  refine ⟨?_,?_,?_,Nat.add_le_add_right hC _⟩
  · split_ifs <;> first | exact hF.1.1 | exact hF.2.1 | exact hNeg.1
  · split_ifs <;> first | exact hRe | exact hIm | exact z.1.im.negate_exact.trans (congrArg Neg.neg hIm)
  · split_ifs <;> first | exact hF.1.2 | exact hF.2.2 | exact hNeg.2

def binaryResponseFormTable (G : Matrix (Fin 24) (Fin 24) BinaryGaussianRat) :
    (Fin 9 → Fin 12 → Fin 12 → BinaryRational) × ℕ :=
  let R := eagerFiniteVector fun a => eagerFiniteMatrix (Matrix.of (binaryResponseFormEntry G a))
  ((fun a i j => (R a i j).1),(∑ a, ∑ i, ∑ j, (R a i j).2)+1)

theorem binaryResponseFormTable_spec : ∃ c : ℕ, ∀ (G : Matrix (Fin 24) (Fin 24) BinaryGaussianRat) (w : ℕ),
    (∀ i j, (G i j).fits w) →
    let R := binaryResponseFormTable G
    (∀ a i j, (R.1 a i j).Canonical ∧ RatFitsBits (binaryResponsePauliFormWidth (w+c)) (R.1 a i j).value ∧
      (R.1 a i j).value=responseRationalForms (G.map BinaryGaussianRat.value) a i j) ∧
      R.2≤1296*(binaryResponsePauliFormBudget (w+c)+4)+1 := by
  obtain ⟨c,hE⟩ := binaryResponseFormEntry_spec
  refine ⟨c,?_⟩
  intro G w hG R
  have h (a : Fin 9) (i j : Fin 12) := hE G w a i j hG
  refine ⟨fun a i j => ?_,?_⟩
  · simp only [R,binaryResponseFormTable,eagerFiniteVector_eq,eagerFiniteMatrix_apply,Matrix.of_apply]
    exact ⟨(h a i j).1,(h a i j).2.2.1,(h a i j).2.1⟩
  · simp only [R,binaryResponseFormTable,eagerFiniteVector_eq,eagerFiniteMatrix_apply,Matrix.of_apply]
    apply Nat.add_le_add_right
    calc
      _ ≤ ∑ _ : Fin 9, ∑ _ : Fin 12, ∑ _ : Fin 12, (binaryResponsePauliFormBudget (w+c)+4) :=
        Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => (h a i j).2.2.2)))
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Nat.mul_assoc]
        rfl

end QMA1D

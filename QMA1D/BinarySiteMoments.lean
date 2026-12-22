import QMA1D.BinaryGaussianRatPower
import QMA1D.BinarySiteInputs

/-! Charged occupation moments of the Part I contact matrix. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000

def binarySiteOneMoment (A : Matrix (Fin 8) (Fin 8) BinaryGaussianRat) (k : ℕ) :
    Matrix (Fin 8) (Fin 8) BinaryGaussianRat × ℕ :=
  let P := binaryGaussianRatPower A k
  let M := binaryGaussianRatMatrixMultiply (binaryGaussianRatMatrixStar P.1) P.1
  (M.1,P.2+M.2+65)

def binarySiteOneMomentWidth (w : ℕ) : ℕ := 73*(binaryGaussianRatPowerWidth 8 w 126+1)

def binarySiteOneMomentBudget (w : ℕ) : ℕ :=
  let W := binaryGaussianRatPowerWidth 8 w 126
  binaryGaussianRatPowerBudget 8 126 W+64*(binaryGaussianRatMatrixEntryBudget 8 W+1)+66

theorem binarySiteOneMoment_spec (A : Matrix (Fin 8) (Fin 8) BinaryGaussianRat) (k w : ℕ)
    (hk : k≤126) (hA : ∀ i j, (A i j).fits w) :
    let M := binarySiteOneMoment A k
    M.1.map BinaryGaussianRat.value=siteRationalOneMoment (A.map BinaryGaussianRat.value) k ∧
      (∀ i j, (M.1 i j).fits (binarySiteOneMomentWidth w)) ∧ M.2≤binarySiteOneMomentBudget w := by
  intro M
  let W := binaryGaussianRatPowerWidth 8 w 126
  let P := binaryGaussianRatPower A k
  have hW : binaryGaussianRatPowerWidth 8 w k≤W := by
    unfold W binaryGaussianRatPowerWidth
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hk)
  obtain ⟨hP,hFits,hCost⟩ := binaryGaussianRatPower_spec A w k W hA hW
  have hFit (i j : Fin 8) : (P.1 i j).fits W := BinaryGaussianRat.fits_mono (hFits i j) hW
  have hw : 0<W := by
    unfold W binaryGaussianRatPowerWidth
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos w)
  obtain ⟨hM,hME,hMC⟩ := binaryGaussianRatMatrixMultiply_spec (binaryGaussianRatMatrixStar P.1) P.1 W hw
    (binaryGaussianRatMatrixStar_bits P.1 hFit) hFit
  refine ⟨?_,fun i j => hM i j,?_⟩
  · change (binaryGaussianRatMatrixMultiply (binaryGaussianRatMatrixStar P.1) P.1).1.map BinaryGaussianRat.value=_
    rw [hME,binaryGaussianRatMatrixStar_exact,show P.1.map BinaryGaussianRat.value=_ from hP,
      siteRationalOneMoment,eagerMatrixPowerAction_exact,Matrix.mul_one]
  · have hC := hCost.trans (show binaryGaussianRatPowerBudget 8 k W≤binaryGaussianRatPowerBudget 8 126 W from
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)
    change P.2≤_ at hC
    change P.2+(binaryGaussianRatMatrixMultiply (binaryGaussianRatMatrixStar P.1) P.1).2+65≤_
    change _≤binaryGaussianRatPowerBudget 8 126 W+64*(binaryGaussianRatMatrixEntryBudget 8 W+1)+66
    omega

def binaryWeightedMatrixSum {r n m : ℕ} (q : Fin r → BinaryRational)
    (M : Fin r → Matrix (Fin n) (Fin m) BinaryGaussianRat) : Matrix (Fin n) (Fin m) BinaryGaussianRat × ℕ :=
  let S := eagerFiniteVector (fun k => binaryGaussianRatMatrixScale (q k) (M k))
  let R := binaryGaussianRatMatrixSum (fun k => (S k).1)
  (R.1,R.2+∑ k, (S k).2)

def binaryWeightedMatrixSumBudget (r n m w : ℕ) : ℕ :=
  binaryGaussianRatMatrixSumBudget r n m (2*w)+r*(n*m*(2*rationalInstructionBudget 0 w+3)+1)

private theorem gaussianRatScale_one_smul (q : ℚ) (z : GaussianRat) :
    gaussianRatScale q z=(gaussianRatScale q 1) • z := by
  rw [smul_eq_mul]
  apply QuadraticAlgebra.ext <;> simp [gaussianRatScale,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]

theorem binaryWeightedMatrixSum_spec {r n m : ℕ} (q : Fin r → BinaryRational)
    (M : Fin r → Matrix (Fin n) (Fin m) BinaryGaussianRat) (w : ℕ)
    (hq : ∀ k, (q k).Canonical ∧ RatFitsBits w (q k).value) (hM : ∀ k i j, (M k i j).fits w) :
    let R := binaryWeightedMatrixSum q M
    R.1.map BinaryGaussianRat.value=∑ k, (gaussianRatScale (q k).value 1) • (M k).map BinaryGaussianRat.value ∧
      (∀ i j, (R.1 i j).fits (1+r*(2*w+1))) ∧ R.2≤binaryWeightedMatrixSumBudget r n m w := by
  intro R
  let S := eagerFiniteVector (fun k => binaryGaussianRatMatrixScale (q k) (M k))
  let T := binaryGaussianRatMatrixSum (fun k => (S k).1)
  have hS (k : Fin r) := binaryGaussianRatMatrixScale_spec (q k) (M k) w (hq k) (hM k)
  have hF (k : Fin r) (i : Fin n) (j : Fin m) : ((S k).1 i j).fits (2*w) := by
    simpa only [S,eagerFiniteVector_eq] using (hS k).2.1 i j
  obtain ⟨hV,hW,hC⟩ := binaryGaussianRatMatrixSum_spec (fun k => (S k).1) hF
  change T.1.map BinaryGaussianRat.value=_ ∧ (∀ i j, (T.1 i j).fits _ ) ∧ T.2+(∑ k, (S k).2)≤_
  refine ⟨?_,hW,?_⟩
  · change T.1.map BinaryGaussianRat.value=_ at hV
    rw [hV]
    apply Finset.sum_congr rfl
    intro k _
    rw [show (S k).1.map BinaryGaussianRat.value=_ from by simpa only [S,eagerFiniteVector_eq] using (hS k).1]
    ext i j : 1
    simpa only [Matrix.map_apply,Matrix.smul_apply] using gaussianRatScale_one_smul (q k).value (M k i j).value
  · have hSum : (∑ k : Fin r, (S k).2)≤r*(n*m*(2*rationalInstructionBudget 0 w+3)+1) := by
      calc
        _ ≤ ∑ _ : Fin r, (n*m*(2*rationalInstructionBudget 0 w+3)+1) := Finset.sum_le_sum (fun k _ => by
          simpa only [S,eagerFiniteVector_eq] using (hS k).2.2)
        _ = _ := by simp
    change T.2≤binaryGaussianRatMatrixSumBudget r n m (2*w) at hC
    unfold binaryWeightedMatrixSumBudget
    exact Nat.add_le_add hC hSum

def binarySiteWeightedMoment := @binaryWeightedMatrixSum 64 8 8

def binarySiteWeightedMomentWidth (w : ℕ) : ℕ := 1+64*(2*w+1)

def binarySiteWeightedMomentBudget := binaryWeightedMatrixSumBudget 64 8 8

theorem binarySiteWeightedMoment_spec (q : Fin 64 → BinaryRational)
    (M : Fin 64 → Matrix (Fin 8) (Fin 8) BinaryGaussianRat) (w : ℕ)
    (hq : ∀ k, (q k).Canonical ∧ RatFitsBits w (q k).value) (hM : ∀ k i j, (M k i j).fits w) :
    let R := binarySiteWeightedMoment q M
    R.1.map BinaryGaussianRat.value=∑ k, (gaussianRatScale (q k).value 1) • (M k).map BinaryGaussianRat.value ∧
      (∀ i j, (R.1 i j).fits (binarySiteWeightedMomentWidth w)) ∧ R.2≤binarySiteWeightedMomentBudget w :=
  binaryWeightedMatrixSum_spec q M w hq hM

end QMA1D

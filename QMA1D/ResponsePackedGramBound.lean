import QMA1D.ResponsePackedGram

/-! No coefficient of the total Gram estimate can carry into the next digit. -/

namespace QMA1D

open Matrix

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem response_rounded_basis_product_bound :
    ∀ (i j : Fin 8) (l r : Fin 2),
      responseComponentBound
        (responseRoundSourceNumerator (responseCalibrationBasisNum i l * responseCalibrationBasisNum j r))
        (2^257) := by
  unfold responseComponentBound
  decide +kernel

theorem responseNumericalSource_component_bound (i : Fin 65472) (j : Fin 24) :
    responseComponentBound (responseNumericalSourceNumerator i j) (2^257) := by
  dsimp only [responseNumericalSourceNumerator]
  split
  · exact response_rounded_basis_product_bound _ _ _ _
  · simp [responseComponentBound]

private theorem responseComputedAction_component_bound (W : Matrix (Fin 65472) (Fin 24) GaussianInt)
    (hW : ∀ i j, responseComponentBound (W i j) (2^63)) (i : Fin 65472) (j : Fin 24) :
    responseComponentBound (responseComputedAction W i j) (2^330) := by
  simp only [responseComputedAction, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hScale : |((2 : GaussianInt)^256).re| + |((2 : GaussianInt)^256).im| ≤ (2 : ℤ)^256 := by
    decide +kernel
  have hShift : |(responseCertificateShiftNum : GaussianInt).re| +
      |(responseCertificateShiftNum : GaussianInt).im| ≤ (2 : ℤ)^261 := by
    decide +kernel
  have hStencil := responseFastStencilMultiply_component_bound W (2^63)
    (by positivity) hW i j
  have h := responseComponentBound.add
    (responseComponentBound.weightedMul (by positivity) hScale hStencil)
    (responseComponentBound.weightedMul (by positivity) hShift (hW i j))
  exact h.mono (by norm_num)

private theorem responseComputedResidual_component_bound (W : Matrix (Fin 65472) (Fin 24) GaussianInt)
    (hW : ∀ i j, responseComponentBound (W i j) (2^63)) (i : Fin 65472) (j : Fin 24) :
    responseComponentBound (responseComputedResidual W i j) (2^331) := by
  simp only [responseComputedResidual, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hScale : |((2 : GaussianInt)^62).re| + |((2 : GaussianInt)^62).im| ≤ (2 : ℤ)^62 := by
    decide +kernel
  have h := responseComponentBound.sub
    (responseComponentBound.weightedMul (by positivity) hScale (responseNumericalSource_component_bound i j))
    (responseComputedAction_component_bound W hW i j)
  exact h.mono (by norm_num)

private theorem responseGramRow_component_bound (W : Matrix (Fin 65472) (Fin 24) GaussianInt)
    (hW : ∀ i j, responseComponentBound (W i j) (2^63)) (r : Fin 65472) (i j : Fin 24) :
    responseComponentBound
      (responseGramRowContribution W
        (responseComputedAction W) r i j) (2^396) := by
  let B := responseNumericalSourceNumerator r
  let X := W r
  let E := responseComputedResidual W r
  let c : GaussianInt := (2 : GaussianInt)^62
  have hCoeff :
      responseGramRowContribution W
        (responseComputedAction W) r i j =
      c * star (B i) * X j + star (X i) * E j := by
    simp only [responseGramRowContribution, responseComputedResidual, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, B, X, E, c]
    ring
  rw [hCoeff]
  have hScale : |c.re| + |c.im| ≤ (2 : ℤ)^62 := by
    dsimp only [c]
    decide +kernel
  have hB := (responseNumericalSource_component_bound r i).star
  have hX : responseComponentBound (X i) (2^63) := hW r i
  have h₁ := (responseComponentBound.weightedMul (by positivity) hScale hB).mul
    (hW r j)
  have h₂ := hX.star.mul (responseComputedResidual_component_bound W hW r j)
  exact (h₁.add h₂).mono (by norm_num)

private theorem responseGramBlock_component_bound (W : Matrix (Fin 65472) (Fin 24) GaussianInt)
    (hW : ∀ i j, responseComponentBound (W i j) (2^63)) (b : Fin 1023) (i j : Fin 24) :
    responseComponentBound
      (responseGramBlock W
        (responseComputedAction W) b i j) ((64 : ℤ) * 2^396) := by
  simp only [responseGramBlock, Matrix.sum_apply]
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using
    responseComponentBound.sum _ (2^396) (fun k : Fin 64 =>
      responseGramRow_component_bound W hW (finProdFinEquiv (b, k)) i j)

theorem responseGramBlock_digit_range_of_bound (W : Matrix (Fin 65472) (Fin 24) GaussianInt)
    (hW : ∀ i j, responseComponentBound (W i j) (2^63)) (b : Fin 1023) (i j : Fin 24) :
    let z := responseGramBlock W
      (responseComputedAction W) b i j
    (-(responseGramPackingRadius : ℤ) ≤ z.re ∧ z.re < responseGramPackingRadius) ∧
    (-(responseGramPackingRadius : ℤ) ≤ z.im ∧ z.im < responseGramPackingRadius) := by
  have hh := responseGramBlock_component_bound W hW b i j
  have hRe := abs_le.mp hh.1
  have hIm := abs_le.mp hh.2
  simp only [responseGramPackingRadius, Nat.cast_pow, Nat.cast_ofNat]
  omega

theorem responseComputedGram_digit_range_of_bound (W : Matrix (Fin 65472) (Fin 24) GaussianInt)
    (hW : ∀ i j, responseComponentBound (W i j) (2^63)) (i j : Fin 24) :
    (-(responseGramPackingRadius : ℤ) ≤ (responseComputedGram W i j).re ∧
      (responseComputedGram W i j).re < responseGramPackingRadius) ∧
    (-(responseGramPackingRadius : ℤ) ≤ (responseComputedGram W i j).im ∧
      (responseComputedGram W i j).im < responseGramPackingRadius) := by
  rw [responseComputedGram_blocks]
  simp only [Matrix.sum_apply]
  have hBound := responseComponentBound.sum _ ((64 : ℤ) * 2^396)
    (fun b => responseGramBlock_component_bound W hW b i j)
  rw [Fintype.card_fin, Nat.cast_ofNat] at hBound
  have hRe := abs_le.mp hBound.1
  have hIm := abs_le.mp hBound.2
  simp only [responseGramPackingRadius, Nat.cast_pow, Nat.cast_ofNat]
  omega

theorem responseGramBlock_digit_range (b : Fin 1023) (i j : Fin 24) :
    let z := responseGramBlock responseStoredWitnessNumerator
      (responseComputedAction responseStoredWitnessNumerator) b i j
    (-(responseGramPackingRadius : ℤ) ≤ z.re ∧ z.re < responseGramPackingRadius) ∧
    (-(responseGramPackingRadius : ℤ) ≤ z.im ∧ z.im < responseGramPackingRadius) :=
  responseGramBlock_digit_range_of_bound responseStoredWitnessNumerator
    responseStoredWitness_component_bound b i j

theorem responseComputedGram_digit_range (i j : Fin 24) :
    let z := responseComputedGram responseStoredWitnessNumerator i j
    (-(responseGramPackingRadius : ℤ) ≤ z.re ∧ z.re < responseGramPackingRadius) ∧
    (-(responseGramPackingRadius : ℤ) ≤ z.im ∧ z.im < responseGramPackingRadius) :=
  responseComputedGram_digit_range_of_bound responseStoredWitnessNumerator
    responseStoredWitness_component_bound i j

private theorem responseGramNumerator_digit_range :
    ∀ i j : Fin 24,
      (-(responseGramPackingRadius : ℤ) ≤ (responseGramNumerator i j).re ∧
        (responseGramNumerator i j).re < responseGramPackingRadius) ∧
      (-(responseGramPackingRadius : ℤ) ≤ (responseGramNumerator i j).im ∧
        (responseGramNumerator i j).im < responseGramPackingRadius) := by
  decide +kernel

/-- Equality of the two packed totals verifies all 576 entries of the Gram estimator. -/
theorem responseComputedGram_of_packed_total_of_bound (W : Matrix (Fin 65472) (Fin 24) GaussianInt)
    (hW : ∀ i j, responseComponentBound (W i j) (2^63))
    (h : responsePackMatrix responseGramPackingRadius
      (responseComputedGram W) =
      responsePackMatrix responseGramPackingRadius responseGramNumerator) :
    responseComputedGram W = responseGramNumerator := by
  apply Matrix.ext
  intro i j
  rw [← responsePackMatrix_digit responseGramPackingRadius _
    (fun p q => (responseComputedGram_digit_range_of_bound W hW p q).1)
    (fun p q => (responseComputedGram_digit_range_of_bound W hW p q).2) i j]
  rw [h]
  exact responsePackMatrix_digit responseGramPackingRadius _
    (fun p q => (responseGramNumerator_digit_range p q).1)
    (fun p q => (responseGramNumerator_digit_range p q).2) i j

theorem responseComputedGram_of_packed_total
    (h : responsePackMatrix responseGramPackingRadius
      (responseComputedGram responseStoredWitnessNumerator) =
      responsePackMatrix responseGramPackingRadius responseGramNumerator) :
    responseComputedGram responseStoredWitnessNumerator = responseGramNumerator :=
  responseComputedGram_of_packed_total_of_bound responseStoredWitnessNumerator
    responseStoredWitness_component_bound h

end QMA1D

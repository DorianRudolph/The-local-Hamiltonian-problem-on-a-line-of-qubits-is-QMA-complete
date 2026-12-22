import QMA1D.ResponseRationalGram
import QMA1D.ResponseSparseSource
import QMA1D.ResponseSparseInverseAction

/-! Evaluate the complete response Gram matrix using only its 24 source columns. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def responseSparseRationalGram (b p : ℕ) : Matrix (Fin 24) (Fin 24) GaussianRat :=
  let bits := p+13
  let W := eagerFiniteMatrix (responseRationalCoreBasis bits)
  let D := responseSourceBasisDenominator W
  let B := responseIntegerSourceFromBasis (responseSourceBasisNumerator W)
  let V := eagerFiniteMatrix (responseRationalSourceFromBasis W)
  let X := responseSparseRationalInverseAction bits b B (responseInverseSteps b bits) (1/((b : ℚ)*(D : ℚ)^2))
  eagerFiniteMatrix (Vᴴ*X)

private theorem response_sparse_action_map (bits b steps : ℕ) (hb : 0 < b)
    (W : Matrix (Fin 8) (Fin 2) GaussianRat) :
    let D := responseSourceBasisDenominator W
    let B := responseIntegerSourceFromBasis (responseSourceBasisNumerator W)
    let V := responseRationalSourceFromBasis W
    (responseSparseRationalInverseAction bits b B steps (1/((b : ℚ)*(D : ℚ)^2))).map gaussianRatComplex =
      (responseRationalInverse bits b steps).map gaussianRatComplex * V.map gaussianRatComplex := by
  let D := responseSourceBasisDenominator W
  let V := (responseRationalSourceFromBasis W).map gaussianRatComplex
  let B := responseIntegerSourceFromBasis (responseSourceBasisNumerator W)
  let Q := 1 - ((b : ℂ)⁻¹) • responseDyadicStencil bits
  dsimp only
  rw [responseSparseRationalInverseAction_exact, gaussianNeumannRational_exact _ _ _ _ (by positivity),
    responseNeumannNumerator_exact bits b hb, responseIntegerSourceFromBasis_exact,
    responseRationalInverse_exact bits b steps hb]
  change (((1/((b : ℚ)*(D : ℚ)^2) : ℚ) : ℂ) • ∑ j ∈ Finset.range steps, Q^j*((D : ℂ)^2 • V)) =
    (((b : ℂ)⁻¹) • ∑ j ∈ Finset.range steps, Q^j)*V
  simp only [Matrix.mul_smul,← Finset.smul_sum,smul_smul,Matrix.smul_mul,Matrix.sum_mul]
  have hB : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hD : (D : ℂ) ≠ 0 := by exact_mod_cast (responseSourceBasisDenominator_pos W).ne'
  have hScale : (((1/((b : ℚ)*(D : ℚ)^2) : ℚ) : ℂ))*(D : ℂ)^2 = (b : ℂ)⁻¹ := by
    push_cast
    field_simp
  rw [hScale]

theorem responseSparseRationalGram_eq (b p : ℕ) (hb : 0 < b) :
    responseSparseRationalGram b p = responseRationalGram b p := by
  let bits := p+13
  let W := eagerFiniteMatrix (responseRationalCoreBasis bits)
  apply Matrix.map_injective gaussianRatComplex.injective
  change (responseSparseRationalGram b p).map gaussianRatComplex =
    (responseRationalGram b p).map gaussianRatComplex
  rw [responseSparseRationalGram,eagerFiniteMatrix_eq,Matrix.map_mul,
    response_sparse_action_map bits b _ hb W]
  simp only [responseRationalGram,Matrix.map_mul,Matrix.mul_assoc,responseRationalSource,W,bits,eagerFiniteMatrix_eq]

end QMA1D

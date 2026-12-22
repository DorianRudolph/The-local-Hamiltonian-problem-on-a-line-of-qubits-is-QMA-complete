import QMA1D.ResponsePhysicalChart
import QMA1D.ResponseCanonicalBasis

/-! The integer witness certifies the chart for the canonical polar basis. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

noncomputable section

def responseCanonicalSource : Matrix ResponseExcitedState (Fin 24) ℂ :=
  responseSource (responseSourceBasisReindex responseCanonicalCoreBasis)

def responseCanonicalGram : Matrix (Fin 24) (Fin 24) ℂ :=
  responseCanonicalSourceᴴ * responseExcitedHamiltonian⁻¹ * responseCanonicalSource

private theorem response_canonical_iso :
    responseCanonicalSourceᴴ*responseCanonicalSource = 1 := by
  apply responseSource_isometry
  rw [responseSourceBasisReindex, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    responseCanonicalCoreBasis_spec.1, Matrix.submatrix_one_equiv]

private theorem response_canonical_source_norm : ‖responseCanonicalSource‖ = 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self responseCanonicalSource
  rw [response_canonical_iso, norm_one] at h
  nlinarith [norm_nonneg responseCanonicalSource]

private theorem response_canonical_reindex_norm (W : Matrix (Fin 8) (Fin 2) ℂ) :
    ‖responseSourceBasisReindex W‖ = ‖W‖ := by
  change ‖Matrix.reindex responseCoreBasis (Equiv.refl (Fin 2)) W‖ = ‖W‖
  rw [← operatorNorm_eq_l2, operatorNorm_reindex, operatorNorm_eq_l2]

private theorem response_canonical_source_difference :
    ‖responseCanonicalSource-responseDyadicSource‖ ≤ 1/(2 : ℝ)^219 := by
  let W := responseSourceBasisReindex responseCanonicalCoreBasis
  let V := responseSourceBasisReindex responseCalibratedCoreBasis
  have hW : ‖W‖ = 1 := by
    rw [response_canonical_reindex_norm]
    have h := Matrix.l2_opNorm_conjTranspose_mul_self responseCanonicalCoreBasis
    rw [responseCanonicalCoreBasis_spec.1, norm_one] at h
    nlinarith [norm_nonneg responseCanonicalCoreBasis]
  have hV : ‖V‖ = 1 := by
    rw [response_canonical_reindex_norm]
    have h := Matrix.l2_opNorm_conjTranspose_mul_self responseCalibratedCoreBasis
    rw [responseCalibratedCoreBasis_spec.1, norm_one] at h
    nlinarith [norm_nonneg responseCalibratedCoreBasis]
  have hNear : ‖W-V‖ ≤ 2/(2 : ℝ)^230 := by
    change ‖responseSourceBasisReindex (responseCanonicalCoreBasis-responseCalibratedCoreBasis)‖ ≤ _
    rw [response_canonical_reindex_norm]
    have h : responseCanonicalCoreBasis-responseCalibratedCoreBasis =
        (responseCanonicalCoreBasis-responseCalibrationBasis) -
        (responseCalibratedCoreBasis-responseCalibrationBasis) := by abel
    rw [h]
    refine (norm_sub_le _ _).trans ((add_le_add responseCanonicalCoreBasis_spec.2.2.le
      responseCalibratedCoreBasis_spec.2.2.le).trans_eq ?_)
    ring
  have hMid : ‖responseCanonicalSource-responseCalibratedSource‖ ≤ 4/(2 : ℝ)^230 := by
    change ‖responseSource W - responseSource V‖ ≤ _
    refine (responseSource_difference W V).trans ?_
    rw [hW, hV]
    exact (mul_le_mul_of_nonneg_left hNear (by norm_num)).trans_eq (by ring)
  have h : responseCanonicalSource-responseDyadicSource =
      (responseCanonicalSource-responseCalibratedSource) +
      (responseCalibratedSource-responseDyadicSource) := by abel
  rw [h]
  exact (norm_add_le _ _).trans ((add_le_add hMid responseDyadicSource_difference.le).trans (by norm_num))

/-- The residual certificate encloses the Gram matrix in the canonical coordinates. -/
theorem responseCanonicalGram_enclosure_of_witness
    (X : Matrix ResponseExcitedState (Fin 24) ℂ)
    (hEstimator : responseGramEstimator (responseDyadicHamiltonian responseCalibrationEnergy)
      responseDyadicSource X = responseGramApproximation)
    (hResidual : ‖responseDyadicSource - responseDyadicHamiltonian responseCalibrationEnergy * X‖ ≤
      1 / (2 : ℝ)^46) :
    ‖responseCanonicalGram-responseGramApproximation‖ ≤ responseChartError := by
  obtain ⟨hExactUnit, hExactInv⟩ := responseExcitedHamiltonian_inverse
  obtain ⟨hDyadicUnit, hDyadicInv⟩ := responseCalibratedHamiltonian_inverse
  have hExactInv' := hExactInv.trans (show (64 / 5 : ℝ) ≤ 16 by norm_num)
  have hDyadicH : (responseDyadicHamiltonian responseCalibrationEnergy).IsHermitian :=
    responseExcitedHamiltonian_isHermitian.add
      (Matrix.isHermitian_one.smul (Complex.conj_ofReal _))
  have hDyadicNorm : ‖responseDyadicSource‖ ≤ 2 := by
    have h := norm_add_le responseCanonicalSource (responseDyadicSource-responseCanonicalSource)
    rw [add_sub_cancel, response_canonical_source_norm, norm_sub_rev] at h
    exact h.trans ((add_le_add (le_refl 1) response_canonical_source_difference).trans (by norm_num))
  let D := responseExcitedHamiltonian
  let D₀ := responseDyadicHamiltonian responseCalibrationEnergy
  let S := responseCanonicalSource
  let B := responseDyadicSource
  have hGram : responseCanonicalGram - responseGramEstimator D₀ B X =
      (Sᴴ*D⁻¹*S - Bᴴ*D₀⁻¹*B) + (Bᴴ*D₀⁻¹*B - responseGramEstimator D₀ B X) := by
    change (Sᴴ*D⁻¹*S) - _ = _
    abel
  rw [← hEstimator,hGram]
  have hInput := responseGram_input_error D D₀ ((Matrix.isUnit_iff_isUnit_det _).mp hExactUnit)
    ((Matrix.isUnit_iff_isUnit_det _).mp hDyadicUnit) S B
  have hEstimate := responseGram_residual_norm D₀ hDyadicH
    ((Matrix.isUnit_iff_isUnit_det _).mp hDyadicUnit) B X
  refine (norm_add_le _ _).trans ((add_le_add hInput hEstimate).trans ?_)
  dsimp only [D,D₀,S,B]
  rw [response_canonical_source_norm]
  have hDrift := responseCalibratedHamiltonian_difference.le
  have hSource := response_canonical_source_difference
  calc
    _ ≤ ((1+2)*16*(1/(2 : ℝ)^219) + (2 : ℝ)^2*16*16*(1/(2 : ℝ)^249)) +
          16*(1/(2 : ℝ)^46)^2 := by gcongr
    _ ≤ _ := by norm_num [responseChartError]

theorem responseCanonicalGram_hermitian : responseCanonicalGram.IsHermitian :=
  Matrix.isHermitian_conjTranspose_mul_mul responseCanonicalSource responseExcitedHamiltonian_isHermitian.inv

theorem certifiedCanonicalResponseChart_of_witness
    (X : Matrix ResponseExcitedState (Fin 24) ℂ)
    (hEstimator : responseGramEstimator (responseDyadicHamiltonian responseCalibrationEnergy)
      responseDyadicSource X = responseGramApproximation)
    (hResidual : ‖responseDyadicSource - responseDyadicHamiltonian responseCalibrationEnergy * X‖ ≤
      1 / (2 : ℝ)^46)
    (t : Fin 9 → ℝ) (ht : ‖t‖ ≤ responseChartTargetScale) :
    (∃! x, responseChartBox x ∧ responseQuadratic (responseGramForms responseCanonicalGram) x = t) ∧
      ∀ x, responseChartBox x → IsUnit (responseJacobian responseFree
        (responseGramForms responseCanonicalGram) x) :=
  certifiedResponseGramChart _ responseCanonicalGram_hermitian
    (responseCanonicalGram_enclosure_of_witness X hEstimator hResidual) t ht

end
end QMA1D

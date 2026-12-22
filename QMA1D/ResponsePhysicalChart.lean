import QMA1D.ResponseDyadicSource
import QMA1D.ResponsePhysicalCalibration

/-! Transfer from the exact-integer inverse-action witness to the physical chart. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private theorem responseDyadicSource_norm_le_two : ‖responseDyadicSource‖ ≤ 2 := by
  have hh := norm_add_le responseCalibratedSource (responseDyadicSource - responseCalibratedSource)
  rw [add_sub_cancel, responseCalibratedSource_norm, norm_sub_rev] at hh
  exact hh.trans ((add_le_add (le_refl 1) responseDyadicSource_difference.le).trans (by norm_num))

private theorem response_calibrated_dyadic_hermitian :
    (responseDyadicHamiltonian responseCalibrationEnergy).IsHermitian :=
  responseExcitedHamiltonian_isHermitian.add
    (Matrix.isHermitian_one.smul (Complex.conj_ofReal _))

private theorem response_physical_error_arithmetic {b β inv inv₀ drift residual : ℝ}
    (hb : b ≤ 2) (hb₀ : 0 ≤ b) (hβ : β ≤ 1 / 2 ^ 220) (hβ₀ : 0 ≤ β)
    (hi : inv ≤ 16) (hi₀ : 0 ≤ inv) (hi' : inv₀ ≤ 16) (hi'₀ : 0 ≤ inv₀)
    (hδ : drift ≤ 1 / 2 ^ 249) (hδ₀ : 0 ≤ drift)
    (hρ : residual ≤ 1 / 2 ^ 46) (hρ₀ : 0 ≤ residual) :
    ((1 + b) * inv * β + b ^ 2 * inv * inv₀ * drift) + inv₀ * residual ^ 2 ≤ responseChartError := by
  calc
    _ ≤ ((1 + 2) * 16 * (1 / 2 ^ 220) + (2 : ℝ)^2 * 16 * 16 * (1 / 2 ^ 249)) +
          16 * (1 / 2 ^ 46)^2 := by gcongr
    _ ≤ _ := by norm_num [responseChartError]

/-- The two remaining certificate checks, exact estimator equality and inverse-action residual,
suffice for the local inverse of the physical response. -/
theorem certifiedPhysicalResponseChart_of_witness
    (X : Matrix ResponseExcitedState (Fin 24) ℂ)
    (hEstimator : responseGramEstimator (responseDyadicHamiltonian responseCalibrationEnergy)
      responseDyadicSource X = responseGramApproximation)
    (hResidual : ‖responseDyadicSource - responseDyadicHamiltonian responseCalibrationEnergy * X‖ ≤
      1 / (2 : ℝ)^46)
    (t : Fin 9 → ℝ) (ht : ‖t‖ ≤ responseChartTargetScale) :
    (∃! x, responseChartBox x ∧ responseQuadratic (responseGramForms responsePhysicalGram) x = t) ∧
      ∀ x, responseChartBox x → IsUnit (responseJacobian responseFree
        (responseGramForms responsePhysicalGram) x) := by
  obtain ⟨hExactUnit, hExactInv⟩ := responseExcitedHamiltonian_inverse
  obtain ⟨hDyadicUnit, hDyadicInv⟩ := responseCalibratedHamiltonian_inverse
  have hExactInv' := hExactInv.trans (show (64 / 5 : ℝ) ≤ 16 by norm_num)
  refine certifiedResponseInverseActionChart _ _ _ _ X responseExcitedHamiltonian_isHermitian
    response_calibrated_dyadic_hermitian (Matrix.isUnit_iff_isUnit_det _ |>.1 hExactUnit)
    (Matrix.isUnit_iff_isUnit_det _ |>.1 hDyadicUnit) hEstimator ?_ t ht
  rw [responseCalibratedSource_norm]
  exact response_physical_error_arithmetic responseDyadicSource_norm_le_two (norm_nonneg _)
    responseDyadicSource_difference.le (norm_nonneg _) hExactInv' (norm_nonneg _)
    hDyadicInv (norm_nonneg _) responseCalibratedHamiltonian_difference.le (norm_nonneg _)
    hResidual (norm_nonneg _)

end
end QMA1D

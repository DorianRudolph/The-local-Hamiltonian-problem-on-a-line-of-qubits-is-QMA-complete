import QMA1D.ResponseCalibratedBasis
import QMA1D.ResponseSourceStability
import QMA1D.ResponseGramForms

/-! The exact physical response Gram matrix and its rounded-basis source estimate. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def responseSourceBasisReindex (W : Matrix (Fin 8) (Fin 2) ℂ) :
    Matrix (SpinConfig 2 3) (Fin 2) ℂ :=
  W.submatrix responseCoreBasis.symm (Equiv.refl (Fin 2))

private theorem responseSourceBasisReindex_norm (W : Matrix (Fin 8) (Fin 2) ℂ) :
    ‖responseSourceBasisReindex W‖ = ‖W‖ := by
  change ‖Matrix.reindex responseCoreBasis (Equiv.refl (Fin 2)) W‖ = ‖W‖
  rw [← operatorNorm_eq_l2, operatorNorm_reindex, operatorNorm_eq_l2]

/-- The physical source with the normalized core basis and one excited mediator spin. -/
def responseCalibratedSource : Matrix ResponseExcitedState (Fin 24) ℂ :=
  responseSource (responseSourceBasisReindex responseCalibratedCoreBasis)

/-- The unrounded products of the dyadic core basis columns in the response source. -/
def responseDyadicSourceProduct : Matrix ResponseExcitedState (Fin 24) ℂ :=
  responseSource (responseSourceBasisReindex responseCalibrationBasis)

theorem responseCalibratedSource_isometry :
    responseCalibratedSourceᴴ * responseCalibratedSource = 1 := by
  apply responseSource_isometry
  rw [responseSourceBasisReindex, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    responseCalibratedCoreBasis_spec.1, Matrix.submatrix_one_equiv]

private theorem response_isometry_norm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n]
    (W : Matrix m n ℂ) (hW : Wᴴ * W = 1) : ‖W‖ = 1 := by
  have hh := Matrix.l2_opNorm_conjTranspose_mul_self W
  rw [hW, norm_one] at hh
  nlinarith [norm_nonneg W]

theorem responseCalibratedSource_norm : ‖responseCalibratedSource‖ = 1 :=
  response_isometry_norm _ responseCalibratedSource_isometry

/-- The exact source is close to the dyadic basis products, before rounding individual
product entries to the certificate denominator. -/
theorem responseDyadicSourceProduct_difference :
    ‖responseCalibratedSource - responseDyadicSourceProduct‖ < 1 / (2 : ℝ)^228 := by
  have hW : ‖responseCalibratedCoreBasis‖ = 1 :=
    response_isometry_norm _ responseCalibratedCoreBasis_spec.1
  have hW₀ : ‖responseCalibrationBasis‖ ≤ 2 := by
    have hh := norm_add_le responseCalibratedCoreBasis
      (responseCalibrationBasis - responseCalibratedCoreBasis)
    rw [add_sub_cancel, hW, norm_sub_rev] at hh
    have ht : 1 + (1 / (2 : ℝ)^230) ≤ 2 := by norm_num
    exact hh.trans ((add_le_add (le_refl 1) responseCalibratedCoreBasis_spec.2.2.le).trans ht)
  let W := responseSourceBasisReindex responseCalibratedCoreBasis
  let W₀ := responseSourceBasisReindex responseCalibrationBasis
  have hDiff : ‖W - W₀‖ < 1 / (2 : ℝ)^230 := by
    change ‖responseSourceBasisReindex (responseCalibratedCoreBasis - responseCalibrationBasis)‖ < _
    rw [responseSourceBasisReindex_norm]
    exact responseCalibratedCoreBasis_spec.2.2
  have hSum : ‖W‖ + ‖W₀‖ ≤ 3 := by
    dsimp only [W, W₀]
    rw [responseSourceBasisReindex_norm, responseSourceBasisReindex_norm, hW]
    linarith
  calc
    _ ≤ (‖W‖ + ‖W₀‖) * ‖W - W₀‖ := responseSource_difference W W₀
    _ ≤ 3 * ‖W - W₀‖ := mul_le_mul_of_nonneg_right hSum (norm_nonneg _)
    _ < 3 * (1 / (2 : ℝ)^230) := mul_lt_mul_of_pos_left hDiff (by norm_num)
    _ < _ := by norm_num

/-- The Hermitian matrix of all pairs of physical inverse-action source columns. -/
def responsePhysicalGram : Matrix (Fin 24) (Fin 24) ℂ :=
  responseCalibratedSourceᴴ * responseExcitedHamiltonian⁻¹ * responseCalibratedSource

theorem responsePhysicalGram_isHermitian : responsePhysicalGram.IsHermitian :=
  Matrix.isHermitian_conjTranspose_mul_mul _ responseExcitedHamiltonian_isHermitian.inv

end
end QMA1D

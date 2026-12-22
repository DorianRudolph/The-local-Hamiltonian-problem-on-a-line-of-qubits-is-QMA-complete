import QMA1D.ResponsePhysicalOperator
import QMA1D.ResponseCalibration

/-! Quantitative identification of the dyadic energy shift in the response inverse. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem responseCalibrationEnergy_within_inverse_range :
    |coreGroundLevel - responseCalibrationEnergy| ≤ 1 / 128 :=
  responseCalibrationEnergy_close.le.trans (by norm_num)

theorem responseCalibratedHamiltonian_inverse :
    IsUnit (responseDyadicHamiltonian responseCalibrationEnergy) ∧
      ‖(responseDyadicHamiltonian responseCalibrationEnergy)⁻¹‖ ≤ (16 : ℝ) :=
  responseDyadicHamiltonian_inverse _ responseCalibrationEnergy_within_inverse_range

theorem responseCalibratedHamiltonian_difference :
    ‖responseExcitedHamiltonian - responseDyadicHamiltonian responseCalibrationEnergy‖ <
      1 / (2 : ℝ)^249 := by
  rw [responseDyadicHamiltonian, sub_add_cancel_left, norm_neg, norm_smul,
    norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ < 2 * (1 / (2 : ℝ)^250) := mul_lt_mul_of_pos_left responseCalibrationEnergy_close (by norm_num)
    _ = _ := by norm_num

end QMA1D

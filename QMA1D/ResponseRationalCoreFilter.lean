import QMA1D.ResponseCoreFilter
import QMA1D.GaussianRational
import QMA1D.EagerFiniteTable

/-! The projected calibration seed is approximated by executable rational matrix arithmetic. -/

namespace QMA1D

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def responseRationalSeed : Matrix (Fin 8) (Fin 2) GaussianRat :=
  responseCalibrationBasisNum.map (gaussianRatScale (1/2^256) ∘ gaussianIntRat)

def responseRationalCoreFilter (e : ℚ) : Matrix (Fin 8) (Fin 8) GaussianRat :=
  1 - (gaussianRatScale (1/512) 1) •
    (responseCoreMatrixNum.map gaussianIntRat - gaussianRatScale e 1 • 1)

def responseProjectedCalibrationDyadic (bits k : ℕ) : Matrix (Fin 8) (Fin 2) GaussianRat :=
  eagerMatrixPowerAction (eagerFiniteMatrix (responseRationalCoreFilter (coreGroundDyadic bits)))
    responseRationalSeed k

theorem responseRationalSeed_exact :
    responseRationalSeed.map gaussianRatComplex = responseCalibrationBasis := by
  apply Matrix.ext
  intro i j
  simp only [responseRationalSeed, Matrix.map_apply, Function.comp_apply,
    gaussianRatComplex_scale, gaussianRatComplex_of_gaussianInt, responseCalibrationBasis,
    Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
  ring

theorem responseRationalCoreFilter_exact (e : ℚ) :
    (responseRationalCoreFilter e).map gaussianRatComplex = responseCoreFilter e := by
  rw [responseRationalCoreFilter, responseCoreFilter, Matrix.map_sub _ (map_sub _),
    Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_sub _ (map_sub _), Matrix.map_smul' _ _ _ (map_mul _),
    Matrix.map_one _ (map_zero _) (map_one _), responseCoreMatrix_eq_numerator]
  simp only [gaussianRatComplex_scale, map_one, mul_one]
  have h : (responseCoreMatrixNum.map gaussianIntRat).map gaussianRatComplex =
      responseCoreMatrixNum.map GaussianInt.toComplex := by
    ext i j : 1
    exact gaussianRatComplex_of_gaussianInt _
  rw [h]
  norm_num

theorem responseProjectedCalibrationDyadic_exact (bits k : ℕ) :
    (responseProjectedCalibrationDyadic bits k).map gaussianRatComplex =
      (responseCoreFilter (coreGroundDyadic bits : ℝ))^k * responseCalibrationBasis := by
  rw [responseProjectedCalibrationDyadic,eagerMatrixPowerAction_exact,eagerFiniteMatrix_eq,
    Matrix.map_mul, Matrix.map_pow, responseRationalCoreFilter_exact,
    responseRationalSeed_exact]

/-- The ground-projected calibration seed computed to `p` binary digits. -/
def responseProjectedCalibrationApprox (p : ℕ) : Matrix (Fin 8) (Fin 2) GaussianRat :=
  let k := 256*(p+1)
  responseProjectedCalibrationDyadic (p+k+2) k

theorem responseProjectedCalibrationApprox_error (p : ℕ) :
    ‖(responseProjectedCalibrationApprox p).map gaussianRatComplex - responseProjectedCalibrationBasis‖ ≤
      1/(2 : ℝ)^p := by
  let k := 256*(p+1)
  change ‖(responseProjectedCalibrationDyadic (p+k+2) k).map gaussianRatComplex - _‖ ≤ _
  rw [responseProjectedCalibrationDyadic_exact]
  refine (responseCoreFilter_dyadic_error (p+k+2) k).trans ?_
  have hK : (k : ℝ) ≤ 2^k := by
    exact_mod_cast (show k ≤ (2 : ℕ)^k from (Nat.lt_two_pow_self (n := k)).le)
  have hDrift : ((k : ℝ)/256)*(1/(2 : ℝ)^(p+k+2)) ≤ 1/(2 : ℝ)^(p+1) := by
    calc
      _ ≤ ((2 : ℝ)^k/256)*(1/(2 : ℝ)^(p+k+2)) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hK (by norm_num)) (by positivity)
      _ = 1/(512*(2 : ℝ)^(p+1)) := by
        rw [pow_add, pow_add, pow_succ (2 : ℝ) p]
        norm_num
        field_simp <;> norm_num
      _ ≤ _ := one_div_le_one_div_of_le (by positivity) (by nlinarith [show 0 < (2 : ℝ)^(p+1) by positivity])
  have hDecay : (255/256 : ℝ)^k*(1/(2 : ℝ)^240) ≤ 1/(2 : ℝ)^(p+1) := by
    refine (mul_le_of_le_one_right (by positivity) (by norm_num)).trans ?_
    dsimp only [k]
    rw [pow_mul, ← _root_.one_div_pow]
    exact pow_le_pow_left₀ (by positivity) (by norm_num : (255/256 : ℝ)^256 ≤ 1/2) _
  calc
    _ ≤ 1/(2 : ℝ)^(p+1) + 1/(2 : ℝ)^(p+1) := add_le_add hDrift hDecay
    _ = _ := by rw [pow_succ]; ring

end QMA1D

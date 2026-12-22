import QMA1D.CoreBisection
import QMA1D.ResponseStencil
import QMA1D.ResponseResidual

/-! A rational approximation of the physical response operator at every precision. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- In the numerical basis the non-scalar part is fixed, and the scalar is computed
by the core bisection. The result gives both rational components of an entry. -/
def responseDyadicStencilEntry (p : ℕ) (i j : Fin 65472) : ℚ × ℚ :=
  let z := responseIntegerStencil i j
  ((z.re : ℚ) + if i = j then 15 - 2*coreGroundDyadic p else 0, (z.im : ℚ))

noncomputable def responseDyadicStencil (p : ℕ) : Matrix (Fin 65472) (Fin 65472) ℂ :=
  fun i j => ⟨(responseDyadicStencilEntry p i j).1, (responseDyadicStencilEntry p i j).2⟩

private theorem responseDyadicHamiltonian_shift (e e₀ : ℝ) :
    responseDyadicHamiltonian e = responseDyadicHamiltonian e₀ + ((2*(e₀-e) : ℝ) : ℂ) • 1 := by
  simp only [responseDyadicHamiltonian, add_assoc, ← add_smul]
  congr 2
  push_cast
  ring

/-- The executable rational stencil evaluates the exact shifted operator. -/
theorem responseDyadicStencil_exact (p : ℕ) :
    responseDyadicStencil p =
      (responseDyadicHamiltonian (coreGroundDyadic p : ℝ)).submatrix
        responseCertificateRowEquiv.symm responseCertificateRowEquiv.symm := by
  rw [responseDyadicHamiltonian_shift _ responseCalibrationEnergy]
  change responseDyadicStencil p =
    (responseDyadicHamiltonian responseCalibrationEnergy).submatrix
      responseCertificateRowEquiv.symm responseCertificateRowEquiv.symm +
    ((2 * (responseCalibrationEnergy - (coreGroundDyadic p : ℝ)) : ℝ) : ℂ) •
      (1 : Matrix ResponseExcitedState ResponseExcitedState ℂ).submatrix
        responseCertificateRowEquiv.symm responseCertificateRowEquiv.symm
  rw [responseDyadicHamiltonian_reindex_stencil,
    Matrix.submatrix_one_equiv, add_assoc, ← add_smul, responseCertificateShift_exact]
  have hShift : ((15 - 2 * responseCalibrationEnergy : ℝ) : ℂ) +
      ((2 * (responseCalibrationEnergy - (coreGroundDyadic p : ℝ)) : ℝ) : ℂ) =
      ((15 - 2 * (coreGroundDyadic p : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hShift]
  apply Matrix.ext
  intro i j
  have hCast := GaussianInt.toComplex_def₂ (responseIntegerStencil i j)
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.one_apply]
  change _ = (responseIntegerStencil i j : ℂ) +
    ((15 - 2 * (coreGroundDyadic p : ℝ) : ℝ) : ℂ) * (if i = j then 1 else 0)
  rw [hCast]
  by_cases h : i = j <;> apply Complex.ext <;>
    simp only [responseDyadicStencil, responseDyadicStencilEntry, h, ite_true, ite_false,
      mul_one, mul_zero, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero,
      Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_zero, Complex.zero_re, Complex.zero_im]

private theorem responseDyadicHamiltonian_norm_sub (e : ℝ) :
    ‖responseExcitedHamiltonian - responseDyadicHamiltonian e‖ = 2*|coreGroundLevel - e| := by
  rw [responseDyadicHamiltonian, sub_add_cancel_left, norm_neg, norm_smul, norm_one, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

/-- The response inverse computed at a dyadic core level converges with a fixed
error amplification independent of the requested precision. -/
theorem responseDyadicInverse_error (p : ℕ) (hp : 7 ≤ p) :
    IsUnit (responseDyadicHamiltonian (coreGroundDyadic p : ℝ)) ∧
      ‖responseExcitedHamiltonian⁻¹ - (responseDyadicHamiltonian (coreGroundDyadic p : ℝ))⁻¹‖ ≤
        (2048 / 5 : ℝ) * (1 / (2 : ℝ)^p) := by
  let e : ℝ := coreGroundDyadic p
  have hCore : |coreGroundLevel - e| ≤ 1 / (2 : ℝ)^p := by
    rw [abs_sub_comm]
    exact coreGroundDyadic_error p
  have hRange : |coreGroundLevel - e| ≤ 1/128 := by
    refine hCore.trans ?_
    exact (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 128)
      ((by norm_num : (128 : ℝ) ≤ 2^7).trans
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hp)))
  obtain ⟨hD, hNorm⟩ := responseExcitedHamiltonian_inverse
  obtain ⟨hDe, hNorme⟩ := responseDyadicHamiltonian_inverse e hRange
  refine ⟨hDe, ?_⟩
  rw [responseInverse_sub _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hD)
    ((Matrix.isUnit_iff_isUnit_det _).mp hDe)]
  calc
    _ ≤ ‖responseExcitedHamiltonian⁻¹‖ *
        ‖responseDyadicHamiltonian e - responseExcitedHamiltonian‖ *
        ‖(responseDyadicHamiltonian e)⁻¹‖ :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ (64 / 5 : ℝ) * (2 * (1 / (2 : ℝ)^p)) * 16 := by
      rw [norm_sub_rev (responseDyadicHamiltonian e), responseDyadicHamiltonian_norm_sub]
      gcongr
    _ = _ := by ring

end QMA1D

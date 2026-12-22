import QMA1D.ResponseCanonicalBasis
import QMA1D.CoreBisection
import QMA1D.ContractiveMatrixPower
import QMA1D.BondTensorBasis

/-! Computing the projected seed for the canonical core basis. -/

namespace QMA1D

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

noncomputable section

private theorem response_core_norm_bound : ‖responseCoreMatrix‖ ≤ 256 := by
  rw [← operatorNorm_eq_l2]
  refine (operatorNorm_le_card_mul_entry_bound _ (B := 4) fun i j => ?_).trans (by norm_num)
  rw [responseCoreMatrix_eq_numerator, Matrix.map_apply]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  fin_cases i <;> fin_cases j <;> norm_num [responseCoreMatrixNum, GaussianInt.toComplex_def₂]

private theorem response_core_shift_gap :
    (responseShiftedCoreMatrix - (2 : ℂ) • (1-responseCoreGroundProjector)).PosSemidef := by
  let e : Fin 8 ≃ Fin (2^3) := responseCoreBasis.trans (spinBasis 2 3)
  have hC : responseCoreMatrix = physicalCoreXYZ.toMatrix.submatrix e e := by
    rw [responseCoreMatrix, referenceSpinMatrix_eq_submatrix, Matrix.submatrix_submatrix]
    rfl
  have hP : responseCoreGroundProjector = coreGroundCode.proj.submatrix e e := rfl
  have h := physicalCore_groundGap.submatrix e
  change (((physicalCoreXYZ.toMatrix.submatrix e e) -
        (coreGroundLevel : ℂ) • (1 : Matrix (Fin (2^3)) (Fin (2^3)) ℂ).submatrix e e) -
    (2 : ℂ) • ((1 : Matrix (Fin (2^3)) (Fin (2^3)) ℂ).submatrix e e -
      coreGroundCode.proj.submatrix e e)).PosSemidef at h
  rw [responseShiftedCoreMatrix, hC, hP]
  rwa [Matrix.submatrix_one_equiv] at h

private theorem response_core_projector_norm : ‖responseCoreGroundProjector‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self responseCoreGroundProjector
  rw [responseCoreGroundProjector_hermitian.eq, responseCoreGroundProjector_sq] at h
  nlinarith [norm_nonneg responseCoreGroundProjector]

def responseCoreFilter (e : ℝ) : Matrix (Fin 8) (Fin 8) ℂ :=
  1 - ((1/512 : ℝ) : ℂ) • (responseCoreMatrix-(e : ℂ) • 1)

/-- The filter at the exact isolated level converges to the ground-projected calibration seed. -/
theorem responseCoreFilter_projected_error (k : ℕ) :
    ‖responseCoreFilter coreGroundLevel^k * responseCalibrationBasis - responseProjectedCalibrationBasis‖ ≤
      (255/256 : ℝ)^k * (1/(2 : ℝ)^240) := by
  let D : Matrix (Fin 8) (Fin 8) ℂ := responseShiftedCoreMatrix
  let P : Matrix (Fin 8) (Fin 8) ℂ := responseCoreGroundProjector
  have hD : D.IsHermitian := by
    have hC : responseCoreMatrix.IsHermitian := by
      rw [responseCoreMatrix, referenceSpinMatrix_eq_submatrix, Matrix.submatrix_submatrix]
      exact physicalCoreXYZ.toMatrix_isHermitian.submatrix _
    exact hC.sub (Matrix.isHermitian_one.smul (Complex.conj_ofReal _))
  have hDnorm : ‖D‖ ≤ 261 := by
    have he : |coreGroundLevel| ≤ 5 := by
      have h := coreGroundLevel_spec.1
      exact abs_le.mpr ⟨h.1.le, by linarith [h.2]⟩
    change ‖responseCoreMatrix - (coreGroundLevel : ℂ) • 1‖ ≤ 261
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact (add_le_add response_core_norm_bound he).trans_eq (by norm_num)
  have hBound : ‖D + ((2 : ℝ) : ℂ) • P‖ ≤ 512 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real]
    have hPn : ‖P‖ ≤ 1 := response_core_projector_norm
    have h := add_le_add hDnorm (mul_le_mul_of_nonneg_left hPn (abs_nonneg (2 : ℝ)))
    exact h.trans (by norm_num)
  have hFilter := projector_filter_gap_error D P responseCalibrationBasis hD
    responseCoreGroundProjector_hermitian responseCoreGroundProjector_sq
    responseShiftedCoreMatrix_mul_projector (g := 2) (b := 512) (by norm_num) (by norm_num)
    (by simpa only [Complex.ofReal_ofNat] using response_core_shift_gap) hBound k
  have hDecay : (1-2/512 : ℝ)^k = (255/256 : ℝ)^k := by norm_num
  rw [hDecay] at hFilter
  have hSeed : ‖((1 : Matrix (Fin 8) (Fin 8) ℂ)-P)*responseCalibrationBasis‖ ≤
      1/(2 : ℝ)^240 := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    exact responseCalibrationProjection_bound.le
  have hOp : 1-(((512 : ℝ)⁻¹ : ℝ) : ℂ) • D = responseCoreFilter coreGroundLevel := by
    rw [← one_div]
    rfl
  rw [hOp] at hFilter
  exact hFilter.trans (mul_le_mul_of_nonneg_left hSeed (by positivity))

private theorem response_core_shift_nonneg :
    responseShiftedCoreMatrix.PosSemidef := by
  let P := responseCoreGroundProjector
  let Q : Matrix (Fin 8) (Fin 8) ℂ := 1-P
  have hQh : Q.IsHermitian := Matrix.isHermitian_one.sub responseCoreGroundProjector_hermitian
  have hQQ : Q*Q = Q := by
    change (1-P)*(1-P) = 1-P
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      show P*P = P from responseCoreGroundProjector_sq, sub_self, sub_zero]
  have hQ := Matrix.posSemidef_conjTranspose_mul_self Q
  rw [hQh.eq, hQQ] at hQ
  have hQ₂ := hQ.add hQ
  have he : Q+Q = (2 : ℂ) • Q := by
    rw [← one_add_one_eq_two, add_smul, one_smul]
  rw [he] at hQ₂
  have h := response_core_shift_gap.add hQ₂
  exact (sub_add_cancel responseShiftedCoreMatrix ((2 : ℂ) • Q)) ▸ h

theorem responseCoreFilter_contraction (e : ℝ) (he₅ : -5 ≤ e) (heUpper : e ≤ coreGroundLevel) :
    ‖responseCoreFilter e‖ ≤ 1 := by
  let D : Matrix (Fin 8) (Fin 8) ℂ := responseCoreMatrix-(e : ℂ) • 1
  have he₀ : 0 ≤ coreGroundLevel-e := sub_nonneg.mpr heUpper
  have hE : (coreGroundLevel-e) • (1 : Matrix (Fin 8) (Fin 8) ℂ) =
      ((coreGroundLevel-e : ℝ) : ℂ) • 1 := Matrix.ext fun _ _ => Complex.real_smul
  have hDyadicShift : D =
      responseShiftedCoreMatrix + ((coreGroundLevel-e : ℝ) : ℂ) • 1 := by
    simp only [D, responseShiftedCoreMatrix, Complex.ofReal_sub, sub_smul]
    abel
  have hPos : D.PosSemidef := by
    rw [hDyadicShift, ← hE]
    exact response_core_shift_nonneg.add (Matrix.PosSemidef.one.smul he₀)
  have hDnorm : ‖D‖ ≤ 261 := by
    have he : |e| ≤ 5 := abs_le.mpr ⟨he₅, heUpper.trans (by linarith [coreGroundLevel_spec.1.2])⟩
    change ‖responseCoreMatrix - (e : ℂ) • 1‖ ≤ 261
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact (add_le_add response_core_norm_bound he).trans_eq (by norm_num)
  have hLower : (D - ((0 : ℝ) : ℂ) • 1).PosSemidef := by simpa using hPos
  have hUpper := hermitian_norm_upper_posSemidef D hPos.isHermitian (hDnorm.trans (by norm_num : (261 : ℝ) ≤ 512))
  have h := shiftedMatrix_norm_le D (g := 0) (b := 512) (by norm_num) (by norm_num) hLower hUpper
  change ‖1-((1/512 : ℝ) : ℂ) • D‖ ≤ 1
  simpa only [zero_div, sub_zero, ← one_div] using h

private theorem responseCoreFilter_norm_difference (e e' : ℝ) :
    ‖responseCoreFilter e-responseCoreFilter e'‖ = (1/512 : ℝ)*|e-e'| := by
  have h : responseCoreFilter e-responseCoreFilter e' =
      (((1/512 : ℝ)*(e-e') : ℝ) : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
    simp only [responseCoreFilter, smul_sub, smul_smul, Complex.ofReal_mul, Complex.ofReal_sub, mul_sub, sub_smul]
    abel
  rw [h, norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/512)]

/-- Evaluating the filter at a bisection output incurs a linear-in-steps drift,
in addition to the geometric decay of the excited sector. -/
theorem responseCoreFilter_dyadic_error (p k : ℕ) :
    ‖(responseCoreFilter (coreGroundDyadic p : ℝ))^k * responseCalibrationBasis -
        responseProjectedCalibrationBasis‖ ≤
      ((k : ℝ)/256)*(1/(2 : ℝ)^p) + (255/256 : ℝ)^k*(1/(2 : ℝ)^240) := by
  let e : ℝ := coreGroundDyadic p
  let T := responseCoreFilter e
  let U := responseCoreFilter coreGroundLevel
  let W := responseCalibrationBasis
  have he : -5 ≤ e ∧ e ≤ coreGroundLevel := by
    have h := coreBisectionIndex_bracket p
    simpa only [e, coreGroundDyadic, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat] using ⟨h.1,h.2.1⟩
  have hT : ‖T‖ ≤ 1 := responseCoreFilter_contraction e he.1 he.2
  have hU : ‖U‖ ≤ 1 := responseCoreFilter_contraction coreGroundLevel coreGroundLevel_spec.1.1.le le_rfl
  have hW : ‖W‖ ≤ 2 := by
    have hOne : ‖responseCanonicalCoreBasis‖ = 1 := by
      have h := Matrix.l2_opNorm_conjTranspose_mul_self responseCanonicalCoreBasis
      rw [responseCanonicalCoreBasis_spec.1, norm_one] at h
      nlinarith [norm_nonneg responseCanonicalCoreBasis]
    have h := norm_add_le responseCanonicalCoreBasis (W-responseCanonicalCoreBasis)
    rw [add_sub_cancel, hOne, norm_sub_rev] at h
    exact h.trans ((add_le_add (le_refl 1) responseCanonicalCoreBasis_spec.2.2.le).trans (by norm_num))
  have hD : ‖T-U‖ ≤ (1/512 : ℝ)*(1/(2 : ℝ)^p) := by
    change ‖responseCoreFilter e-responseCoreFilter coreGroundLevel‖ ≤ _
    rw [responseCoreFilter_norm_difference]
    exact mul_le_mul_of_nonneg_left (coreGroundDyadic_error p) (by norm_num)
  have hErr : ‖T^k*W-U^k*W‖ ≤ ((k : ℝ)/256)*(1/(2 : ℝ)^p) := by
    rw [← Matrix.sub_mul]
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    have hK := (contractiveMatrix_power_error T U hT hU k).trans (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _))
    exact (mul_le_mul hK hW (norm_nonneg _) (by positivity)).trans_eq (by ring)
  change ‖T^k*W-responseProjectedCalibrationBasis‖ ≤ _
  rw [show T^k*W-responseProjectedCalibrationBasis =
    (T^k*W-U^k*W) + (U^k*W-responseProjectedCalibrationBasis) by abel]
  exact (norm_add_le _ _).trans (add_le_add hErr (responseCoreFilter_projected_error k))

end
end QMA1D

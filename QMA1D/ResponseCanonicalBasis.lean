import QMA1D.ResponseCalibratedBasis
import QMA1D.ResponseInverseBound
import QMA1D.GramInverseSquareRoot
import QMA1D.LinearSolveStability

/-! The canonical polar choice for the three-qubit calibration, suitable for approximation
through the verified inverse-square-root iteration. -/

namespace QMA1D

open Matrix
open scoped Ring MatrixOrder ComplexOrder Matrix.Norms.L2Operator

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

noncomputable section

theorem gramPolarFactor_spec {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty κ] (V : Matrix ι κ ℂ)
    (hNear : ‖Vᴴ * V - 1‖ ≤ (1/2 : ℝ)) :
    let G := Vᴴ * V
    let R := (CFC.sqrt G)⁻¹
    (V*R)ᴴ * (V*R) = 1 ∧ ‖V*R-V‖ ≤ 4*‖G-1‖ := by
  intro G R
  let Q := CFC.sqrt G
  have hGpos : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self V
  have hQpos : Q.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)
  have hQQ : Q*Q = G := CFC.sqrt_mul_sqrt_self G hGpos.nonneg
  have hStability : ‖(1 : Matrix κ κ ℂ)⁻¹ʳ‖ * ‖(1 : Matrix κ κ ℂ)-G‖ ≤ (1/2 : ℝ) := by
    rw [Ring.inverse_one, norm_one, one_mul, norm_sub_rev]
    exact hNear
  obtain ⟨hG, hGn, _⟩ := ringInverse_stability (isUnit_one : IsUnit (1 : Matrix κ κ ℂ)) hStability
  have hQ : IsUnit Q := (IsUnit.mul_iff.mp (hQQ ▸ hG : IsUnit (Q*Q))).1
  have hR₁ : R*Q = 1 := Matrix.nonsing_inv_mul Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ)
  have hR₂ : Q*R = 1 := Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ)
  have hRh : R.IsHermitian := hQpos.isHermitian.inv
  have hRGram : R*G*R = 1 := by rw [← hQQ, ← Matrix.mul_assoc, hR₁, Matrix.one_mul, hR₂]
  refine ⟨by rw [Matrix.conjTranspose_mul, hRh.eq, Matrix.mul_assoc R, ← Matrix.mul_assoc Vᴴ,
    ← Matrix.mul_assoc R]; exact hRGram, ?_⟩
  have hRn : ‖R‖ ≤ 2 := by
    have hInv : R*R = G⁻¹ := by
      apply Eq.symm
      apply Matrix.inv_eq_left_inv
      rw [← hQQ, Matrix.mul_assoc R R, ← Matrix.mul_assoc R Q, hR₁, Matrix.one_mul, hR₁]
    have hGinv : G⁻¹ʳ = G⁻¹ := (Matrix.inv_eq_left_inv (Ring.inverse_mul_cancel _ hG)).symm
    have hSquare := Matrix.l2_opNorm_conjTranspose_mul_self R
    rw [hRh.eq, hInv] at hSquare
    rw [hGinv, Ring.inverse_one, norm_one] at hGn
    nlinarith [norm_nonneg R]
  let A := Q+1
  have hApos : (A-((1 : ℝ) : ℂ) • 1).PosSemidef := by
    simpa only [A, Complex.ofReal_one, one_smul, add_sub_cancel_right] using hQpos
  obtain ⟨hA, hANorm⟩ := response_inverse_bound_of_gap A (by norm_num : (0 : ℝ) < 1) hApos
  have hQdiff : Q-1 = (G-1)*A⁻¹ := by
    have hFact : (Q-1)*A = G-1 := by
      change (Q-1)*(Q+1) = G-1
      rw [Matrix.mul_add, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hQQ]
      abel
    rw [← hFact, Matrix.mul_assoc, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.mul_one]
  have hQnorm : ‖Q-1‖ ≤ ‖G-1‖ := by
    rw [hQdiff]
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (by simpa using hANorm))
  have hRdiff : R-1 = R*(1-Q) := by rw [Matrix.mul_sub, Matrix.mul_one, hR₁]
  have hRnorm : ‖R-1‖ ≤ 2*‖G-1‖ := by
    have hQnorm' : ‖(1 : Matrix κ κ ℂ)-Q‖ ≤ ‖G-1‖ := by rwa [norm_sub_rev]
    rw [hRdiff]
    exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul hRn hQnorm' (norm_nonneg ((1 : Matrix κ κ ℂ)-Q)) (by norm_num))
  have hVnorm : ‖V‖ ≤ 2 := by
    have hSquare := Matrix.l2_opNorm_conjTranspose_mul_self V
    change ‖G‖ = ‖V‖ * ‖V‖ at hSquare
    have hV := norm_add_le (G-1) (1 : Matrix κ κ ℂ)
    rw [sub_add_cancel, norm_one] at hV
    change ‖G-1‖ ≤ (1/2 : ℝ) at hNear
    nlinarith [norm_nonneg V]
  have hDiff : V*R-V = V*(R-1) := by rw [Matrix.mul_sub, Matrix.mul_one]
  rw [hDiff]
  exact (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_mul hVnorm hRnorm (norm_nonneg _) (by norm_num)).trans_eq (by ring))

def responseProjectedCalibrationBasis : Matrix (Fin 8) (Fin 2) ℂ :=
  responseCoreGroundProjector * responseCalibrationBasis

def responseCanonicalCoreBasis : Matrix (Fin 8) (Fin 2) ℂ :=
  let V := responseProjectedCalibrationBasis
  V * (CFC.sqrt (Vᴴ * V))⁻¹

theorem responseCanonicalCoreBasis_spec :
    responseCanonicalCoreBasisᴴ * responseCanonicalCoreBasis = 1 ∧
      responseCoreMatrix * responseCanonicalCoreBasis = (coreGroundLevel : ℂ) • responseCanonicalCoreBasis ∧
      ‖responseCanonicalCoreBasis - responseCalibrationBasis‖ < 1/(2 : ℝ)^230 := by
  let V := responseProjectedCalibrationBasis
  let P := responseCoreGroundProjector
  let r : ℝ := 1/(2 : ℝ)^240
  let Z := responseCalibrationBasis-V
  have hZ : ‖Z‖ < r := responseCalibrationProjection_bound
  have hP : P*V = V := by
    change P*(P*responseCalibrationBasis) = _
    rw [← Matrix.mul_assoc, responseCoreGroundProjector_sq]
    rfl
  have hPZ : P*Z = 0 := by
    rw [Matrix.mul_sub, hP]
    exact sub_self V
  have hVGram : Vᴴ*V = responseCalibrationBasisᴴ*V := by
    change (P*responseCalibrationBasis)ᴴ*V = _
    rw [Matrix.conjTranspose_mul, responseCoreGroundProjector_hermitian.eq, Matrix.mul_assoc, hP]
  have hZGram : Zᴴ*Z = responseCalibrationBasisᴴ*Z := by
    have hZStar : Zᴴ = responseCalibrationBasisᴴ - responseCalibrationBasisᴴ*P := by
      simp only [Z, V, responseProjectedCalibrationBasis, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_mul, responseCoreGroundProjector_hermitian.eq, P]
    rw [hZStar, Matrix.sub_mul, Matrix.mul_assoc, hPZ, Matrix.mul_zero, sub_zero]
  have hSum : Vᴴ*V + Zᴴ*Z = responseCalibrationBasisᴴ * responseCalibrationBasis := by
    rw [hVGram, hZGram, ← Matrix.mul_add, add_sub_cancel]
  have hD : ‖Vᴴ*V-1‖ < r+r^2 := by
    have h : Vᴴ*V-1 = (responseCalibrationBasisᴴ*responseCalibrationBasis-1) - Zᴴ*Z := by
      rw [← hSum]
      abel
    rw [h]
    refine (norm_sub_le _ _).trans_lt (add_lt_add responseCalibrationMetric_bound ?_)
    rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← pow_two]
    exact (sq_lt_sq₀ (norm_nonneg _) (by dsimp only [r]; positivity)).mpr hZ
  have hNear : ‖Vᴴ*V-1‖ ≤ (1/2 : ℝ) := hD.le.trans (by norm_num [r])
  have hPolar := gramPolarFactor_spec V hNear
  have hIso : responseCanonicalCoreBasisᴴ*responseCanonicalCoreBasis = 1 := hPolar.1
  have hDist : ‖responseCanonicalCoreBasis-V‖ ≤ 4*‖Vᴴ*V-1‖ := hPolar.2
  refine ⟨hIso, ?_, ?_⟩
  · have hCP : responseCoreMatrix*P = (coreGroundLevel : ℂ) • P := by
      have h := responseShiftedCoreMatrix_mul_projector
      rw [responseShiftedCoreMatrix, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at h
      exact sub_eq_zero.mp h
    have hCV : responseCoreMatrix*V = (coreGroundLevel : ℂ) • V := by
      change responseCoreMatrix * (P*responseCalibrationBasis) = _
      rw [← Matrix.mul_assoc, hCP, Matrix.smul_mul]
      rfl
    change responseCoreMatrix*(V * _) = (coreGroundLevel : ℂ) • (V * _)
    rw [← Matrix.mul_assoc, hCV, Matrix.smul_mul]
  · have h : responseCanonicalCoreBasis-responseCalibrationBasis = (responseCanonicalCoreBasis-V)-Z := by
      dsimp only [Z]; abel
    rw [h]
    exact ((norm_sub_le _ _).trans_lt
      (add_lt_add (hDist.trans_lt (mul_lt_mul_of_pos_left hD (by norm_num))) hZ)).trans
      (by norm_num [r])

end
end QMA1D

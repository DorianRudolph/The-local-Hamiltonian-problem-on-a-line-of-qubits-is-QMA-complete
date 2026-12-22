import QMA1D.ResponseCoreProjection
import QMA1D.ResponsePolar

/-! The exact normalized core encoding close to the dyadic response data. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private theorem response_ground_basis_of_projection {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n]
    (P : Matrix m m ℂ) (W₀ : Matrix m n ℂ) (hP : Pᴴ = P) (hPP : P * P = P) (r : ℝ)
    (hr : 0 ≤ r) (hSmall : r + r ^ 2 ≤ 1 / 2)
    (hProj : ‖W₀ - P * W₀‖ < r) (hMetric : ‖W₀ᴴ * W₀ - 1‖ < r) :
    ∃ W : Matrix m n ℂ, Wᴴ * W = 1 ∧ P * W = W ∧ ‖W - W₀‖ < 4 * (r + r ^ 2) + r := by
  let V := P * W₀
  let Z := W₀ - V
  have hZ : ‖Z‖ < r := hProj
  have hVGram : Vᴴ * V = W₀ᴴ * V := by
    dsimp only [V]
    rw [Matrix.conjTranspose_mul, hP, Matrix.mul_assoc, ← Matrix.mul_assoc P, hPP]
  have hPZ : P * Z = 0 := by
    dsimp only [Z, V]
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hPP, sub_self]
  have hZGram : Zᴴ * Z = W₀ᴴ * Z := by
    have hZStar : Zᴴ = W₀ᴴ - Vᴴ := Matrix.conjTranspose_sub _ _
    rw [hZStar, Matrix.sub_mul, show Vᴴ = W₀ᴴ * P by simp only [V, Matrix.conjTranspose_mul, hP],
      Matrix.mul_assoc, hPZ, Matrix.mul_zero, sub_zero]
  have hSum : V + Z = W₀ := by
    dsimp only [Z]
    abel
  have hGram : Vᴴ * V + Zᴴ * Z = W₀ᴴ * W₀ := by
    rw [hVGram, hZGram, ← Matrix.mul_add, hSum]
  have hGramBound : ‖Vᴴ * V - 1‖ < r + r ^ 2 := by
    have hh : Vᴴ * V - 1 = (W₀ᴴ * W₀ - 1) - Zᴴ * Z := by
      rw [← hGram]
      abel
    rw [hh]
    refine (norm_sub_le _ _).trans_lt (add_lt_add hMetric ?_)
    rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← pow_two]
    exact (sq_lt_sq₀ (norm_nonneg _) hr).mpr hZ
  obtain ⟨S, hIsometry, hNorm⟩ := response_polar_normalize V (hGramBound.le.trans hSmall)
  refine ⟨V * S, hIsometry, ?_, ?_⟩
  · dsimp only [V]
    rw [← Matrix.mul_assoc P, ← Matrix.mul_assoc P, hPP]
  · have hDiff : V * S - W₀ = (V * S - V) - Z := by
      dsimp only [Z]
      abel
    rw [hDiff]
    exact (norm_sub_le _ _).trans_lt
      (add_lt_add (hNorm.trans_lt (mul_lt_mul_of_pos_left hGramBound (by norm_num))) hZ)

theorem responseCalibrationBasis_exists :
    ∃ W : Matrix (Fin 8) (Fin 2) ℂ, Wᴴ * W = 1 ∧
      responseCoreMatrix * W = (coreGroundLevel : ℂ) • W ∧
      ‖W - responseCalibrationBasis‖ < 1 / (2 : ℝ)^230 := by
  let P := responseCoreGroundProjector
  let r : ℝ := 1 / (2 : ℝ)^240
  have hSmall : r + r ^ 2 ≤ 1 / 2 := by norm_num [r]
  obtain ⟨W, hIso, hPW, hBound⟩ := response_ground_basis_of_projection P responseCalibrationBasis
    responseCoreGroundProjector_hermitian.eq responseCoreGroundProjector_sq r
    (by positivity) hSmall responseCalibrationProjection_bound responseCalibrationMetric_bound
  refine ⟨W, hIso, ?_, hBound.trans (by norm_num [r])⟩
  have hL : (responseCoreMatrix - (coreGroundLevel : ℂ) • 1) * P = 0 :=
    responseShiftedCoreMatrix_mul_projector
  have hCP : responseCoreMatrix * P = (coreGroundLevel : ℂ) • P :=
    sub_eq_zero.mp (by simpa only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] using hL)
  calc
    _ = responseCoreMatrix * (P * W) := congrArg (fun A => responseCoreMatrix * A) hPW.symm
    _ = _ := by rw [← Matrix.mul_assoc, hCP, Matrix.smul_mul, hPW]

/-- An exact normalized ground basis within the certified tolerance of the dyadic basis. -/
def responseCalibratedCoreBasis : Matrix (Fin 8) (Fin 2) ℂ :=
  Classical.choose responseCalibrationBasis_exists

theorem responseCalibratedCoreBasis_spec :
    responseCalibratedCoreBasisᴴ * responseCalibratedCoreBasis = 1 ∧
      responseCoreMatrix * responseCalibratedCoreBasis = (coreGroundLevel : ℂ) • responseCalibratedCoreBasis ∧
      ‖responseCalibratedCoreBasis - responseCalibrationBasis‖ < 1 / (2 : ℝ)^230 :=
  Classical.choose_spec responseCalibrationBasis_exists

end
end QMA1D

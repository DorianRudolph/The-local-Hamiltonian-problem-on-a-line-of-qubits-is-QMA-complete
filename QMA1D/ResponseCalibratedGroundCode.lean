import QMA1D.ResponseCalibratedSource

/-! The exact ground doublet in the basis used by the physical response chart. -/

namespace QMA1D

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

set_option maxHeartbeats 800000

private def responseFinCoreIndex : Fin 8 ≃ Fin (2 ^ 3) := responseCoreBasis.trans (spinBasis 2 3)

private theorem responseShiftedCore_reindexed :
    responseShiftedCoreMatrix = referenceShiftedCore.submatrix responseCoreBasis responseCoreBasis := by
  rw [responseShiftedCoreMatrix, responseCoreMatrix, referenceSpinMatrix_eq_submatrix,
    referenceShiftedCore, Matrix.submatrix_submatrix, Matrix.submatrix_submatrix]
  change physicalCoreXYZ.toMatrix.submatrix responseFinCoreIndex responseFinCoreIndex -
      (coreGroundLevel : ℂ) • 1 =
    physicalCoreXYZ.toMatrix.submatrix responseFinCoreIndex responseFinCoreIndex -
      (coreGroundLevel : ℂ) • (1 : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℂ).submatrix
        responseFinCoreIndex responseFinCoreIndex
  rw [Matrix.submatrix_one_equiv]

private theorem responseShiftedCore_exact_gap :
    (responseShiftedCoreMatrix - (2 : ℂ) • (1 - responseCoreGroundProjector)).PosSemidef := by
  have h := physicalCore_groundGap.submatrix responseFinCoreIndex
  rw [responseShiftedCore_reindexed, referenceShiftedCore, Matrix.submatrix_submatrix]
  change (((physicalCoreXYZ.toMatrix - (coreGroundLevel : ℂ) • 1).submatrix
    responseFinCoreIndex responseFinCoreIndex) - (2 : ℂ) •
    ((1 : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℂ).submatrix responseFinCoreIndex responseFinCoreIndex -
      responseCoreGroundProjector)).PosSemidef at h
  rwa [Matrix.submatrix_one_equiv] at h

private theorem responseCalibratedCoreBasis_annihilated :
    responseShiftedCoreMatrix * responseCalibratedCoreBasis = 0 := by
  rw [responseShiftedCoreMatrix, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    responseCalibratedCoreBasis_spec.2.1, sub_self]

private theorem responseCalibratedCoreBasis_proj :
    responseCalibratedCoreBasis * responseCalibratedCoreBasisᴴ = responseCoreGroundProjector := by
  let W := responseCalibratedCoreBasis
  let P := responseCoreGroundProjector
  let U : Matrix (Fin 8) (Fin 2) ℂ := coreGroundCode.mat.submatrix responseFinCoreIndex (Equiv.refl (Fin 2))
  have hUP : U * Uᴴ = P := by
    dsimp only [U]
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
    rfl
  have hL : responseShiftedCoreMatrix.IsHermitian := by
    have h := responseShiftedCore_exact_gap.isHermitian.add
      ((Matrix.isHermitian_one.sub responseCoreGroundProjector_hermitian).smul (by simp : star (2 : ℂ) = 2))
    simpa only [sub_add_cancel] using h
  have hNorm : ‖W - P * W‖ ≤ 0 := by
    have h := response_projection_error responseShiftedCoreMatrix P W hL responseCoreGroundProjector_hermitian
      responseCoreGroundProjector_sq responseShiftedCoreMatrix_mul_projector responseShiftedCore_exact_gap 0 (by norm_num)
    simpa only [show responseShiftedCoreMatrix * W = 0 from responseCalibratedCoreBasis_annihilated,
      Complex.ofReal_zero, zero_smul, add_zero, norm_zero] using h
  have hPW : P * W = W := (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hNorm (norm_nonneg _)))).symm
  let S := Uᴴ * W
  have hUS : U * S = W := by
    dsimp only [S]
    rw [← Matrix.mul_assoc, hUP, hPW]
  have hS : Sᴴ * S = 1 := by
    rw [show Sᴴ = Wᴴ * U by simp only [S, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose],
      Matrix.mul_assoc, hUS]
    exact responseCalibratedCoreBasis_spec.1
  have hS' : S * Sᴴ = 1 := mul_eq_one_comm.mp hS
  calc
    _ = (U * S) * (U * S)ᴴ := by rw [hUS]
    _ = P := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc U, ← Matrix.mul_assoc S, hS', Matrix.one_mul, hUP]

/-- The response chart's exact core isometry in the physical spin coordinates. -/
def referenceCalibratedCore : Matrix (SpinConfig 2 3) (Fin 2) ℂ :=
  responseSourceBasisReindex responseCalibratedCoreBasis

theorem referenceCalibratedCore_isometry : referenceCalibratedCoreᴴ * referenceCalibratedCore = 1 := by
  rw [referenceCalibratedCore, responseSourceBasisReindex, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, responseCalibratedCoreBasis_spec.1, Matrix.submatrix_one_equiv]

theorem referenceCalibratedCore_projector : referenceCalibratedCore * referenceCalibratedCoreᴴ = referenceCoreProjector := by
  rw [referenceCalibratedCore, responseSourceBasisReindex, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, responseCalibratedCoreBasis_proj]
  change (coreGroundCode.proj.submatrix responseFinCoreIndex responseFinCoreIndex).submatrix
    responseCoreBasis.symm responseCoreBasis.symm = referenceCoreProjector
  rw [Matrix.submatrix_submatrix]
  have he : (responseFinCoreIndex : Fin 8 → Fin (2 ^ 3)) ∘ responseCoreBasis.symm = spinBasis 2 3 := by
    funext x
    simp [responseFinCoreIndex]
  rw [he]
  rfl

theorem referenceCalibratedCore_annihilated : referenceShiftedCore * referenceCalibratedCore = 0 := by
  have hHP : referenceShiftedCore * referenceCoreProjector = 0 := by
    rw [referenceShiftedCore, referenceCoreProjector, Matrix.submatrix_mul_equiv, Isometry.proj,
      ← Matrix.mul_assoc, coreGroundCode_annihilated, Matrix.zero_mul]
    rfl
  have hPW : referenceCoreProjector * referenceCalibratedCore = referenceCalibratedCore := by
    rw [← referenceCalibratedCore_projector, Matrix.mul_assoc, referenceCalibratedCore_isometry, Matrix.mul_one]
  conv_lhs => rw [← hPW]
  rw [← Matrix.mul_assoc, hHP, Matrix.zero_mul]

end

end QMA1D

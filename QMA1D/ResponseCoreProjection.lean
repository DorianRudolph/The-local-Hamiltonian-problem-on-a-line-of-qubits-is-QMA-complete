import QMA1D.ResponseCalibration
import QMA1D.ResponseProjection

/-! Projection of the supplied dyadic columns onto the physical core ground doublet. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private def responseCoreNumbering : Fin 8 ≃ Fin (2 ^ 3) :=
  responseCoreBasis.trans (spinBasis 2 3)

private theorem responseCoreMatrix_numbering :
    responseCoreMatrix = physicalCoreXYZ.toMatrix.submatrix responseCoreNumbering responseCoreNumbering := by
  rw [responseCoreMatrix, referenceSpinMatrix_eq_submatrix, Matrix.submatrix_submatrix]
  rfl

/-- The exact orthogonal projector onto the ground doublet in the certificate basis. -/
def responseCoreGroundProjector : Matrix (Fin 8) (Fin 8) ℂ :=
  coreGroundCode.proj.submatrix responseCoreNumbering responseCoreNumbering

theorem responseCoreGroundProjector_hermitian : responseCoreGroundProjector.IsHermitian :=
  (Matrix.isHermitian_mul_conjTranspose_self coreGroundCode.mat).submatrix responseCoreNumbering

theorem responseCoreGroundProjector_sq :
    responseCoreGroundProjector * responseCoreGroundProjector = responseCoreGroundProjector := by
  rw [responseCoreGroundProjector, Matrix.submatrix_mul_equiv, Isometry.proj]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc coreGroundCode.matᴴ, coreGroundCode.is_iso, Matrix.one_mul]

def responseShiftedCoreMatrix : Matrix (Fin 8) (Fin 8) ℂ :=
  responseCoreMatrix - (coreGroundLevel : ℂ) • 1

private theorem responseShiftedCoreMatrix_numbering :
    responseShiftedCoreMatrix = (physicalCoreXYZ.toMatrix - (coreGroundLevel : ℂ) • 1).submatrix
      responseCoreNumbering responseCoreNumbering := by
  rw [responseShiftedCoreMatrix, responseCoreMatrix_numbering]
  change physicalCoreXYZ.toMatrix.submatrix responseCoreNumbering responseCoreNumbering -
    (coreGroundLevel : ℂ) • 1 = physicalCoreXYZ.toMatrix.submatrix responseCoreNumbering responseCoreNumbering -
      (coreGroundLevel : ℂ) • (1 : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℂ).submatrix
        responseCoreNumbering responseCoreNumbering
  rw [Matrix.submatrix_one_equiv]

private theorem responseShiftedCoreMatrix_hermitian : responseShiftedCoreMatrix.IsHermitian := by
  rw [responseShiftedCoreMatrix_numbering]
  exact (physicalCoreXYZ.toMatrix_isHermitian.sub
    (Matrix.isHermitian_one.smul (Complex.conj_ofReal _))).submatrix responseCoreNumbering

theorem responseShiftedCoreMatrix_mul_projector :
    responseShiftedCoreMatrix * responseCoreGroundProjector = 0 := by
  rw [responseShiftedCoreMatrix_numbering, responseCoreGroundProjector, Matrix.submatrix_mul_equiv,
    Isometry.proj, ← Matrix.mul_assoc, coreGroundCode_annihilated, Matrix.zero_mul]
  rfl

private theorem responseShiftedCoreMatrix_gap :
    (responseShiftedCoreMatrix - (2 : ℂ) • (1 - responseCoreGroundProjector)).PosSemidef := by
  have hh := physicalCore_groundGap.submatrix responseCoreNumbering
  rw [responseShiftedCoreMatrix_numbering]
  change (((physicalCoreXYZ.toMatrix - (coreGroundLevel : ℂ) • 1).submatrix
    responseCoreNumbering responseCoreNumbering) - (2 : ℂ) •
    ((1 : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℂ).submatrix responseCoreNumbering responseCoreNumbering -
      responseCoreGroundProjector)).PosSemidef at hh
  rwa [Matrix.submatrix_one_equiv] at hh

/-- The dyadic columns are within (2^{-240}) of their projection onto the physical ground
space. -/
theorem responseCalibrationProjection_bound :
    ‖responseCalibrationBasis - responseCoreGroundProjector * responseCalibrationBasis‖ <
      1 / (2 : ℝ)^240 := by
  have hEnergy : -1 ≤ coreGroundLevel - responseCalibrationEnergy := by
    have hh := (abs_lt.mp responseCalibrationEnergy_close).1
    have hOne : (1 / (2 : ℝ)^250) ≤ 1 := by norm_num
    linarith
  refine (response_projection_error responseShiftedCoreMatrix responseCoreGroundProjector
    responseCalibrationBasis responseShiftedCoreMatrix_hermitian responseCoreGroundProjector_hermitian
    responseCoreGroundProjector_sq responseShiftedCoreMatrix_mul_projector
    responseShiftedCoreMatrix_gap _ hEnergy).trans_lt ?_
  have hResidual : responseShiftedCoreMatrix * responseCalibrationBasis +
      ((coreGroundLevel - responseCalibrationEnergy : ℝ) : ℂ) • responseCalibrationBasis =
      responseCoreMatrix * responseCalibrationBasis -
      (responseCalibrationEnergy : ℂ) • responseCalibrationBasis := by
    rw [responseShiftedCoreMatrix, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Complex.ofReal_sub]
    module
  simpa only [hResidual] using responseCalibrationResidual_bound

end
end QMA1D

import QMA1D.ResponseCalibratedGroundCode
import QMA1D.CoreCounterterms

/-! Synthesis of the compensating core fields in the calibrated chart basis. -/

namespace QMA1D

open Matrix

noncomputable section

private theorem responseCoreEncoding_projector : responseCoreEncoding * responseCoreEncodingᴴ = referenceCoreProjector := by
  rw [responseCoreEncoding, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, referenceCoreProjector,
    Isometry.proj]

/-- The change from the original core code to the calibrated chart basis. -/
def referenceCoreCalibrationChange : Matrix (Fin 2) (Fin 2) ℂ :=
  responseCoreEncodingᴴ * referenceCalibratedCore

theorem referenceCoreCalibrationChange_encoding :
    responseCoreEncoding * referenceCoreCalibrationChange = referenceCalibratedCore := by
  rw [referenceCoreCalibrationChange, ← Matrix.mul_assoc, responseCoreEncoding_projector,
    ← referenceCalibratedCore_projector, Matrix.mul_assoc, referenceCalibratedCore_isometry, Matrix.mul_one]

theorem referenceCoreCalibrationChange_isometry :
    referenceCoreCalibrationChangeᴴ * referenceCoreCalibrationChange = 1 := by
  have h : referenceCoreCalibrationChangeᴴ = referenceCalibratedCoreᴴ * responseCoreEncoding := by
    simp only [referenceCoreCalibrationChange, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [h, Matrix.mul_assoc, referenceCoreCalibrationChange_encoding, referenceCalibratedCore_isometry]

/-- Embed one of the clean field controls into physical core spin coordinates. -/
def referenceCoreControl (a : PauliAxis) : Matrix (SpinConfig 2 3) (SpinConfig 2 3) ℂ :=
  (physicalCoreEndpoint (coreControlRight a) (pauliMat a)).submatrix (spinBasis 2 3) (spinBasis 2 3)

theorem referenceCoreControl_pullback (a : PauliAxis) :
    matrixPullback responseCoreEncoding (referenceCoreControl a) =
      matrixPullback coreGroundCode.mat (physicalCoreEndpoint (coreControlRight a) (pauliMat a)) := by
  simp only [matrixPullback_eq_mul, responseCoreEncoding, referenceCoreControl, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv]
  rfl

theorem response_core_pauli_decomposition (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (M.trace / 2) • 1 + ∑ a, corePauliCoordinate a M • pauliMat a = M := by
  rw [coreSumPauliAxes]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [corePauliCoordinate, Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, pauliMat,
      pauliX, pauliY, pauliZ, smul_eq_mul] <;> (try ring_nf) <;> (try rw [Complex.I_sq]) <;> ring

theorem response_real_coordinate {z : ℂ} (h : star z = z) : (z.re : ℂ) = z := by
  apply Complex.ext
  · simp
  · simpa only [Complex.ofReal_im] using (Complex.conj_eq_iff_im.mp h).symm

theorem response_trace_coordinate_real {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) : star M.trace = M.trace := by
  rw [← Matrix.trace_conjTranspose, hM.eq]

theorem response_core_pauli_real {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) (a : PauliAxis) :
    ((corePauliCoordinate a M).re : ℂ) = corePauliCoordinate a M := by
  apply response_real_coordinate
  change star ((pauliMat a * M).trace / 2) = _
  rw [star_div₀, star_ofNat, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hM.eq,
    (pauliMat_isHermitian a).eq, Matrix.trace_mul_comm]
  rfl

private theorem referenceCore_original_synthesize {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) :
    ∃ (f : PauliAxis → ℝ) (ν : ℝ),
      matrixPullback responseCoreEncoding (∑ a, (f a : ℂ) • referenceCoreControl a) = M + (ν : ℂ) • 1 := by
  obtain ⟨f, ν, hf⟩ := coreGround_synthesizeField (fun a => (corePauliCoordinate a M).re)
  let t := (M.trace / 2).re
  have hTrace : (t : ℂ) = M.trace / 2 := by
    apply response_real_coordinate
    rw [star_div₀, response_trace_coordinate_real hM, star_ofNat]
  have hExpand := response_core_pauli_decomposition M
  rw [← hTrace] at hExpand
  refine ⟨f, ν - t, ?_⟩
  calc
    _ = ∑ a, (f a : ℂ) • matrixPullback coreGroundCode.mat
          (physicalCoreEndpoint (coreControlRight a) (pauliMat a)) := by
      simp only [map_sum, map_smul, referenceCoreControl_pullback]
    _ = (ν : ℂ) • 1 + ∑ a, corePauliCoordinate a M • pauliMat a := by
      simp only [← map_smul, ← map_sum, hf, response_core_pauli_real hM]
    _ = ((t : ℂ) • 1 + ∑ a, corePauliCoordinate a M • pauliMat a) + ((ν - t : ℝ) : ℂ) • 1 := by
      rw [Complex.ofReal_sub]
      module
    _ = _ := by rw [hExpand]

set_option maxHeartbeats 800000 in
/-- The three physical fields span the calibrated logical fields modulo scalar shifts. -/
theorem referenceCalibratedCore_synthesize {K : Matrix (Fin 2) (Fin 2) ℂ} (hK : K.IsHermitian) :
    ∃ (f : PauliAxis → ℝ) (ν : ℝ),
      matrixPullback referenceCalibratedCore (∑ a, (f a : ℂ) • referenceCoreControl a) = K + (ν : ℂ) • 1 := by
  let U := referenceCoreCalibrationChange
  let M := U * K * Uᴴ
  have hM : M.IsHermitian := by
    change (U * K * Uᴴ)ᴴ = U * K * Uᴴ
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hK.eq, Matrix.mul_assoc]
  obtain ⟨f, ν, hf⟩ := referenceCore_original_synthesize hM
  let F : Matrix (SpinConfig 2 3) (SpinConfig 2 3) ℂ := ∑ a, (f a : ℂ) • referenceCoreControl a
  have hU : Uᴴ * U = 1 := referenceCoreCalibrationChange_isometry
  have hWU : responseCoreEncoding * U = referenceCalibratedCore := referenceCoreCalibrationChange_encoding
  have hRotate := matrixPullback_comp responseCoreEncoding U F
  rw [hWU] at hRotate
  have hPullM : matrixPullback U M = K := by
    calc
      _ = (Uᴴ * U) * K * (Uᴴ * U) := by simp only [matrixPullback_eq_mul, M, Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  have hPullOne : matrixPullback U (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    rw [matrixPullback_eq_mul, Matrix.mul_one, hU]
  refine ⟨f, ν, ?_⟩
  change matrixPullback referenceCalibratedCore F = _
  calc
    _ = matrixPullback U (matrixPullback responseCoreEncoding F) := hRotate.symm
    _ = matrixPullback U (M + (ν : ℂ) • 1) := congrArg (matrixPullback U) hf
    _ = _ := by rw [map_add, map_smul, hPullM, hPullOne]

end

end QMA1D

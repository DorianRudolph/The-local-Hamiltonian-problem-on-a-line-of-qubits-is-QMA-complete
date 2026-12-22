import QMA1D.ResponseCanonicalBasis
import QMA1D.ReferenceBoundedCounterfields
import QMA1D.ReferenceGroundEncoding

/-! Transport the physical reduction to the explicit polar basis used by the rational program. -/

namespace QMA1D

open Matrix
open scoped Ring MatrixOrder ComplexOrder Matrix.Norms.L2Operator

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

noncomputable section

def referenceCanonicalCore : Matrix (SpinConfig 2 3) (Fin 2) ℂ :=
  responseSourceBasisReindex responseCanonicalCoreBasis

theorem referenceCanonicalCore_isometry : referenceCanonicalCoreᴴ*referenceCanonicalCore=1 := by
  rw [referenceCanonicalCore,responseSourceBasisReindex,Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv,responseCanonicalCoreBasis_spec.1,Matrix.submatrix_one_equiv]

private theorem canonicalBasis_in_projector : responseCoreGroundProjector*responseCanonicalCoreBasis =
    responseCanonicalCoreBasis := by
  change responseCoreGroundProjector *
      (responseProjectedCalibrationBasis * (CFC.sqrt (responseProjectedCalibrationBasisᴴ*responseProjectedCalibrationBasis))⁻¹) = _
  rw [← Matrix.mul_assoc]
  have h : responseCoreGroundProjector*responseProjectedCalibrationBasis=responseProjectedCalibrationBasis := by
    rw [responseProjectedCalibrationBasis,← Matrix.mul_assoc,responseCoreGroundProjector_sq]
  rw [h]
  rfl

theorem referenceCanonicalCore_in_projector : referenceCoreProjector*referenceCanonicalCore=referenceCanonicalCore := by
  have hReindex :
      responseCoreGroundProjector.submatrix responseCoreBasis.symm responseCoreBasis.symm = referenceCoreProjector := by
    rw [responseCoreGroundProjector,Matrix.submatrix_submatrix]
    have h : (fun x => spinBasis 2 3 (responseCoreBasis (responseCoreBasis.symm x))) = spinBasis 2 3 := by
      funext x
      rw [Equiv.apply_symm_apply]
    change (coreGroundCode.proj.submatrix
      (fun x => spinBasis 2 3 (responseCoreBasis (responseCoreBasis.symm x)))
      (fun x => spinBasis 2 3 (responseCoreBasis (responseCoreBasis.symm x)))) = _
    rw [h]
    rfl
  rw [referenceCanonicalCore,responseSourceBasisReindex,← hReindex,
    Matrix.submatrix_mul_equiv,canonicalBasis_in_projector]

def referenceCanonicalBasisChange : Matrix (Fin 2) (Fin 2) ℂ :=
  referenceCalibratedCoreᴴ*referenceCanonicalCore

theorem referenceCanonicalBasisChange_encoding :
    referenceCalibratedCore*referenceCanonicalBasisChange=referenceCanonicalCore := by
  rw [referenceCanonicalBasisChange,← Matrix.mul_assoc,referenceCalibratedCore_projector,
    referenceCanonicalCore_in_projector]

theorem referenceCanonicalBasisChange_isometry :
    referenceCanonicalBasisChangeᴴ*referenceCanonicalBasisChange=1 := by
  calc
    _ = referenceCanonicalCoreᴴ * (referenceCalibratedCore*referenceCanonicalBasisChange) := by
      simp only [referenceCanonicalBasisChange,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    _ = 1 := by rw [referenceCanonicalBasisChange_encoding,referenceCanonicalCore_isometry]

theorem referenceCanonicalCore_projector : referenceCanonicalCore*referenceCanonicalCoreᴴ=referenceCoreProjector := by
  let U := referenceCanonicalBasisChange
  rw [← referenceCanonicalBasisChange_encoding,Matrix.conjTranspose_mul,
    Matrix.mul_assoc,← Matrix.mul_assoc U,mul_eq_one_comm.mp referenceCanonicalBasisChange_isometry,
    Matrix.one_mul,referenceCalibratedCore_projector]

def referenceCanonicalGroundBlock {m : ℕ} (b : ReferenceBlock m) :
    Matrix (ReferenceBlockState b) (ReferenceLogicalBlock b) ℂ :=
  match b with
  | .inl _ => referenceCanonicalCore
  | .inr _ => referenceMediatorVacuumCode

def referenceCanonicalGroundEncoding (m : ℕ) : Matrix (ReferenceChainState m) (ReferenceLogicalState m) ℂ :=
  siteTensor (referenceCanonicalGroundBlock (m := m))

def referenceCanonicalLogicalBlock {m : ℕ} (b : ReferenceBlock m) :
    Matrix (ReferenceLogicalBlock b) (ReferenceLogicalBlock b) ℂ :=
  match b with
  | .inl _ => referenceCanonicalBasisChange
  | .inr _ => 1

def referenceCanonicalLogicalChange (m : ℕ) : Matrix (ReferenceLogicalState m) (ReferenceLogicalState m) ℂ :=
  siteTensor (referenceCanonicalLogicalBlock (m := m))

theorem referenceCanonicalGround_change (m : ℕ) :
    referenceGroundEncoding m * referenceCanonicalLogicalChange m=referenceCanonicalGroundEncoding m := by
  unfold referenceGroundEncoding referenceCanonicalLogicalChange referenceCanonicalGroundEncoding
  rw [siteTensor_mul]
  apply congrArg siteTensor
  funext b
  cases b
  · exact referenceCanonicalBasisChange_encoding
  · exact Matrix.mul_one _

theorem referenceCanonicalLogicalChange_isometry (m : ℕ) :
    (referenceCanonicalLogicalChange m)ᴴ*referenceCanonicalLogicalChange m=1 := by
  apply siteTensor_isometry
  intro b
  cases b
  · exact referenceCanonicalBasisChange_isometry
  · simp [referenceCanonicalLogicalBlock]

theorem referenceCanonicalGroundEncoding_isometry (m : ℕ) :
    (referenceCanonicalGroundEncoding m)ᴴ*referenceCanonicalGroundEncoding m=1 := by
  rw [← referenceCanonicalGround_change,Matrix.conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc (referenceGroundEncoding m)ᴴ,referenceGroundEncoding_isometry,
    Matrix.one_mul,referenceCanonicalLogicalChange_isometry]

theorem referenceCanonicalGroundEncoding_projector (m : ℕ) :
    referenceCanonicalGroundEncoding m*(referenceCanonicalGroundEncoding m)ᴴ=referenceChainProjector m := by
  let W := referenceGroundEncoding m
  let U := referenceCanonicalLogicalChange m
  rw [← referenceCanonicalGround_change,Matrix.conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc U,mul_eq_one_comm.mp (referenceCanonicalLogicalChange_isometry m),
    Matrix.one_mul,referenceGroundEncoding_projector]

theorem referenceCanonicalCore_synthesize {K : Matrix (Fin 2) (Fin 2) ℂ} (hK : K.IsHermitian) :
    ∃ (f : PauliAxis → ℝ) (ν : ℝ),
      matrixPullback referenceCanonicalCore (∑ a, (f a : ℂ) • referenceCoreControl a) = K + (ν : ℂ) • 1 := by
  let U := referenceCanonicalBasisChange
  let M := U*K*Uᴴ
  have hM : M.IsHermitian := by
    simp only [Matrix.IsHermitian,M,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hK.eq,
      Matrix.mul_assoc]
  obtain ⟨f,ν,hF⟩ := referenceCalibratedCore_synthesize hM
  refine ⟨f,ν,?_⟩
  rw [← referenceCanonicalBasisChange_encoding,← matrixPullback_comp,hF,map_add,map_smul]
  have hI : matrixPullback U (1 : Matrix (Fin 2) (Fin 2) ℂ)=1 := by
    rw [matrixPullback_eq_mul,Matrix.mul_one]
    exact referenceCanonicalBasisChange_isometry
  have hBack : matrixPullback U M=K := by
    rw [matrixPullback_eq_mul]
    change Uᴴ*(U*K*Uᴴ)*U=K
    calc
      _ = (Uᴴ*U)*K*(Uᴴ*U) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [show Uᴴ*U=1 from referenceCanonicalBasisChange_isometry,Matrix.one_mul,Matrix.mul_one]
  rw [hBack,hI]

end
end QMA1D

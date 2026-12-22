import QMA1D.ResponseCalibratedGroundCode

/-! The reference-chain ground encoding in the calibrated core coordinates. -/

namespace QMA1D

open Matrix

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def referenceVacuumCoordinate : Matrix (SpinConfig 2 10) Unit ℂ :=
  Matrix.of fun x _ => if x = 0 then 1 else 0

private theorem referenceVacuumCoordinate_isometry : referenceVacuumCoordinateᴴ * referenceVacuumCoordinate = 1 := by
  ext i j : 1
  cases i
  cases j
  simp [referenceVacuumCoordinate, Matrix.mul_apply]

private theorem referenceVacuumCoordinate_proj :
    referenceVacuumCoordinate * referenceVacuumCoordinateᴴ =
      (Matrix.single 0 0 1 : Matrix (SpinConfig 2 10) (SpinConfig 2 10) ℂ) := by
  ext i j : 1
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp [referenceVacuumCoordinate, Matrix.mul_apply, Matrix.single_apply, hi, hj, eq_comm]

/-- The physical mediator vacuum as a normalized one-column matrix. -/
def referenceMediatorVacuumCode : Matrix (SpinConfig 2 10) Unit ℂ :=
  responseMediatorFrame * referenceVacuumCoordinate

theorem referenceMediatorVacuumCode_isometry : referenceMediatorVacuumCodeᴴ * referenceMediatorVacuumCode = 1 := by
  rw [referenceMediatorVacuumCode, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc responseMediatorFrameᴴ, responseMediatorFrame_isometry, Matrix.one_mul,
    referenceVacuumCoordinate_isometry]

theorem referenceMediatorVacuumCode_projector :
    referenceMediatorVacuumCode * referenceMediatorVacuumCodeᴴ = referenceMediatorVacuum := by
  let U := responseMediatorFrame
  have hU : U * Uᴴ = 1 := mul_eq_one_comm.mp responseMediatorFrame_isometry
  have h := responseMediatorFrame_vacuum
  change Uᴴ * referenceMediatorVacuum * U = _ at h
  calc
    _ = U * (referenceVacuumCoordinate * referenceVacuumCoordinateᴴ) * Uᴴ := by
      simp only [referenceMediatorVacuumCode, Matrix.conjTranspose_mul, Matrix.mul_assoc, U]
    _ = U * (Uᴴ * referenceMediatorVacuum * U) * Uᴴ := by rw [referenceVacuumCoordinate_proj, h]
    _ = (U * Uᴴ) * referenceMediatorVacuum * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.one_mul, Matrix.mul_one]

private theorem referenceMediatorVacuum_mul_code : referenceMediatorVacuum * referenceMediatorVacuumCode =
    referenceMediatorVacuumCode := by
  rw [← referenceMediatorVacuumCode_projector, Matrix.mul_assoc,
    referenceMediatorVacuumCode_isometry, Matrix.mul_one]

theorem referenceMediatorVacuumCode_annihilated : referenceMediatorE * referenceMediatorVacuumCode = 0 := by
  calc
    _ = referenceMediatorE * (referenceMediatorVacuum * referenceMediatorVacuumCode) :=
      congrArg (referenceMediatorE * ·) referenceMediatorVacuum_mul_code.symm
    _ = _ := by rw [← Matrix.mul_assoc, referenceMediatorE_annihilates_vacuum, Matrix.zero_mul]

theorem referenceContactMediator_mul_vacuumCode (right : Bool) :
    embedSite (referenceContactMediatorSite right) (referenceMinus (referenceContactAxis right)) *
      referenceMediatorVacuumCode = 0 := by
  let A := embedSite (referenceContactMediatorSite right) (referenceMinus (referenceContactAxis right))
  have hAxis : referenceSiteAxis (referenceContactMediatorSite right) = referenceContactAxis right := by
    cases right <;> decide
  have hZero : A * referenceMediatorVacuum = 0 := by
    dsimp only [A]
    rw [← liftSite_eq_embedSite, liftSite, referenceMediatorVacuum, siteTensor_mul]
    ext x y : 1
    rw [siteTensor_apply, Matrix.zero_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ (referenceContactMediatorSite right))
    rw [Function.update_self, hAxis, referenceMinus_mul_plus, Matrix.zero_apply]
  calc
    _ = A * (referenceMediatorVacuum * referenceMediatorVacuumCode) :=
      congrArg (A * ·) referenceMediatorVacuum_mul_code.symm
    _ = _ := by rw [← Matrix.mul_assoc, hZero, Matrix.zero_mul]

/-- A core carries one logical qubit and a mediator carries a vacuum label. -/
abbrev ReferenceLogicalBlock {m : ℕ} (b : ReferenceBlock m) : Type :=
  match b with
  | .inl _ => Fin 2
  | .inr _ => Unit

instance {m : ℕ} (b : ReferenceBlock m) : Fintype (ReferenceLogicalBlock b) := by cases b <;> infer_instance
instance {m : ℕ} (b : ReferenceBlock m) : DecidableEq (ReferenceLogicalBlock b) := by cases b <;> infer_instance

abbrev ReferenceLogicalState (m : ℕ) := ∀ b : ReferenceBlock m, ReferenceLogicalBlock b

def referenceGroundBlockCode {m : ℕ} (b : ReferenceBlock m) :
    Matrix (ReferenceBlockState b) (ReferenceLogicalBlock b) ℂ :=
  match b with
  | .inl _ => referenceCalibratedCore
  | .inr _ => referenceMediatorVacuumCode

theorem referenceGroundBlockCode_isometry {m : ℕ} (b : ReferenceBlock m) :
    (referenceGroundBlockCode b)ᴴ * referenceGroundBlockCode b = 1 := by
  cases b
  · exact referenceCalibratedCore_isometry
  · exact referenceMediatorVacuumCode_isometry

theorem referenceGroundBlockCode_annihilated {m : ℕ} (b : ReferenceBlock m) :
    referenceBlockHamiltonian b * referenceGroundBlockCode b = 0 := by
  cases b
  · exact referenceCalibratedCore_annihilated
  · exact referenceMediatorVacuumCode_annihilated

/-- Tensor the chart's exact core doublets and the mediator vacua. -/
def referenceGroundEncoding (m : ℕ) : Matrix (ReferenceChainState m) (ReferenceLogicalState m) ℂ :=
  siteTensor referenceGroundBlockCode

theorem referenceGroundEncoding_isometry (m : ℕ) :
    (referenceGroundEncoding m)ᴴ * referenceGroundEncoding m = 1 :=
  siteTensor_isometry _ referenceGroundBlockCode_isometry

theorem referenceGroundEncoding_projector (m : ℕ) :
    referenceGroundEncoding m * (referenceGroundEncoding m)ᴴ = referenceChainProjector m := by
  rw [referenceGroundEncoding, siteTensor_conjTranspose, siteTensor_mul, referenceChainProjector_tensor]
  apply congrArg siteTensor
  funext b
  cases b
  · exact referenceCalibratedCore_projector
  · exact referenceMediatorVacuumCode_projector

theorem referenceGroundEncoding_annihilated (m : ℕ) : referenceChainH0 m * referenceGroundEncoding m = 0 := by
  let W := referenceGroundEncoding m
  have hPW : referenceChainProjector m * W = W := by
    rw [← referenceGroundEncoding_projector]
    change (W * Wᴴ) * W = W
    rw [Matrix.mul_assoc, show Wᴴ * W = 1 from referenceGroundEncoding_isometry m, Matrix.mul_one]
  calc
    _ = referenceChainH0 m * (referenceChainProjector m * W) := congrArg (referenceChainH0 m * ·) hPW.symm
    _ = _ := by rw [← Matrix.mul_assoc, referenceChainH0_mul_projector, Matrix.zero_mul]

end

end QMA1D

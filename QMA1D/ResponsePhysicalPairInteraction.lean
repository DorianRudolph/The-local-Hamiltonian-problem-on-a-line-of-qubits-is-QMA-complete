import QMA1D.ResponseExcitedResolvent
import QMA1D.ResponsePairFieldSource
import QMA1D.ResponseFieldBounds
import QMA1D.ReferenceGroundEncoding

/-! The second-order physical interaction of the two encoded cores is the certified response. -/

namespace QMA1D

open Matrix

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

/-- Identify the two logical qubit labels with the four columns of the response matrix. -/
def referencePairLogicalCoordinates : Fin 4 ≃ ReferenceLogicalState 1 where
  toFun := responsePairLogicalLabel
  invFun y := finProdFinEquiv (y (Sum.inl 0), y (Sum.inl 1))
  left_inv u := by
    obtain ⟨⟨a, b⟩, rfl⟩ := (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).surjective u
    have h : (1 : Fin 2) ≠ 0 := by decide
    simp [responsePairLogicalLabel, h]
  right_inv y := by
    funext j
    rcases j with c | f
    · have h : (1 : Fin 2) ≠ 0 := by decide
      fin_cases c <;> simp [responsePairLogicalLabel, h]
    · exact Subsingleton.elim _ _

/-- The physical two-core ground encoding in the chart's four logical columns. -/
def referencePairGroundCode : Matrix ResponsePairState (Fin 4) ℂ :=
  (referenceGroundEncoding 1).submatrix id referencePairLogicalCoordinates

theorem referencePairGroundCode_projector :
    referencePairGroundCode * referencePairGroundCodeᴴ = referenceChainProjector 1 := by
  rw [referencePairGroundCode, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id, referenceGroundEncoding_projector]

theorem referencePairGroundCode_isometry :
    referencePairGroundCodeᴴ * referencePairGroundCode = 1 := by
  rw [referencePairGroundCode, Matrix.conjTranspose_submatrix]
  change ((referenceGroundEncoding 1)ᴴ).submatrix referencePairLogicalCoordinates
      (Equiv.refl ResponsePairState) * (referenceGroundEncoding 1).submatrix
      (Equiv.refl ResponsePairState) referencePairLogicalCoordinates = _
  rw [Matrix.submatrix_mul_equiv, referenceGroundEncoding_isometry, Matrix.submatrix_one_equiv]

private theorem referencePairGroundCode_rotate :
    referencePairGroundCode = responsePairFrame * responsePairVacuumCode referenceCalibratedCore := by
  let L := siteTensor (responsePairLocalGroundBasis referenceCalibratedCore)
  have hVac : responsePairVacuumCode referenceCalibratedCore =
      L.submatrix id referencePairLogicalCoordinates := rfl
  rw [hVac]
  change (referenceGroundEncoding 1).submatrix id referencePairLogicalCoordinates =
    responsePairFrame * L.submatrix id referencePairLogicalCoordinates
  have hTensor : responsePairFrame * L = referenceGroundEncoding 1 := by
    dsimp only [L]
    rw [responsePairFrame, siteTensor_mul, referenceGroundEncoding]
    apply congrArg siteTensor
    funext j
    cases j
    · exact Matrix.one_mul _
    · rfl
  calc
    _ = (responsePairFrame * L).submatrix id referencePairLogicalCoordinates := by rw [hTensor]
    _ = _ := by
      simpa only [Matrix.submatrix_id_id] using Matrix.submatrix_mul responsePairFrame
        L id id referencePairLogicalCoordinates Function.bijective_id

theorem referencePairField_source (x : Fin 6 → ℂ) :
    responsePairExcitedCodeᴴ * (referenceMediatorFieldLift (0 : Fin 1) x * referencePairGroundCode) =
      responseMixedSource responseCalibratedSource x := by
  rw [responsePairExcitedCode_adjoint_mul, referencePairGroundCode_rotate]
  have h := responsePair_rotatedFields_source referenceCalibratedCore x
  simp only [matrixPullback_eq_mul, Matrix.mul_assoc] at h
  simpa only [referenceMediatorFieldLift, Matrix.mul_assoc, responseCalibratedSource, referenceCalibratedCore] using h

/-- The field sends a pair ground-state column into the chart's excited coordinates. -/
theorem referencePairField_action (x : Fin 6 → ℂ) :
    referenceMediatorFieldLift (0 : Fin 1) x * referencePairGroundCode =
      responsePairExcitedCode * responseMixedSource responseCalibratedSource x := by
  let W := referencePairGroundCode
  let V := referenceMediatorFieldLift (0 : Fin 1) x
  let Q := referenceMediatorVacuumAt (0 : Fin 1)
  let J := responsePairExcitedCode
  let S := responseMixedSource responseCalibratedSource x
  let A := V * W
  have hW : referenceChainProjector 1 * W = W := by
    rw [← referencePairGroundCode_projector, Matrix.mul_assoc, referencePairGroundCode_isometry, Matrix.mul_one]
  have hQ : Q * A = 0 := by
    have h := referenceMediatorVacuumAt_mul_local_mul_projector (0 : Fin 1)
      (responseMediatorFields x) (responseMediatorFields_vacuum_sandwich x)
    change Q * V * referenceChainProjector 1 = 0 at h
    calc
      Q * A = (Q * V) * W := (Matrix.mul_assoc Q V W).symm
      _ = ((Q * V) * referenceChainProjector 1) * W := by
        rw [Matrix.mul_assoc (Q * V), hW]
      _ = 0 := by rw [h, Matrix.zero_mul]
  change A = J * S
  symm
  have hS : Jᴴ * A = S := referencePairField_source x
  rw [← hS, ← Matrix.mul_assoc, responsePairExcitedCode_range, Matrix.sub_mul,
    Matrix.one_mul, show Q * A = 0 from hQ, sub_zero]

theorem isometric_quadratic_intertwines {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (R : Matrix α α ℂ) (T : Matrix β β ℂ) (J : Matrix α β ℂ) (B : Matrix β γ ℂ)
    (hR : R * J = J * T) (hJ : Jᴴ * J = 1) :
    (J * B)ᴴ * R * (J * B) = Bᴴ * T * B := by
  calc
    _ = (Bᴴ * Jᴴ) * (R * J) * B := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = Bᴴ * (Jᴴ * J) * T * B := by rw [hR]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hJ, Matrix.mul_one]

/-- Compress the physical second-order perturbation of a single mediator into
its two logical qubits. The result is the response matrix used to program the edge. -/
theorem referencePairField_secondOrder (x : Fin 6 → ℂ) :
    -(referencePairGroundCodeᴴ * referenceMediatorFieldLift (0 : Fin 1) x * referenceChainReducedResolvent 1 *
      referenceMediatorFieldLift (0 : Fin 1) x * referencePairGroundCode) = responseLocalSecondOrder x := by
  let W := referencePairGroundCode
  let V := referenceMediatorFieldLift (0 : Fin 1) x
  let R := referenceChainReducedResolvent 1
  let J := responsePairExcitedCode
  let S := responseMixedSource responseCalibratedSource x
  let D := responseExcitedHamiltonian
  let A := V * W
  have hJ : J * S = A := (referencePairField_action x).symm
  have hV : V.IsHermitian := by
    exact liftSite_isHermitian _ (responseMediatorFields_isHermitian x)
  have hR : R * J = J * D⁻¹ := responsePairExcitedCode_resolvent
  have hIso : Jᴴ * J = 1 := responsePairExcitedCode_isometry
  have hF : Aᴴ * R * A = Sᴴ * D⁻¹ * S := by
    rw [← hJ]
    exact isometric_quadratic_intertwines R D⁻¹ J S hR hIso
  change -(Wᴴ * V * R * V * W) = -(Sᴴ * D⁻¹ * S)
  have hL : Wᴴ * V * R * V * W = Aᴴ * R * A := by
    simp only [A, Matrix.conjTranspose_mul, hV.eq, Matrix.mul_assoc]
  rw [hL, hF]

end

end QMA1D

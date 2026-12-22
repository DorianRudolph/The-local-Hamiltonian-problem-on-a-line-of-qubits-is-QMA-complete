import QMA1D.ReferenceEdgeExcitedResolvent
import QMA1D.ReferenceEdgeGroundFactor

/-! A same-edge second-order term in the full chain is the local response on its two qubits. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

private theorem referenceEdgeField_action {m : ℕ} (e : Fin m) (x : Fin 6 → ℂ) :
    referenceMediatorFieldLift e x *
      ((referenceGroundEncoding m).submatrix id (referenceEdgeLogicalCoordinates e).symm) =
      referenceEdgeExcitedEncoding e * (responseMixedSource responseCalibratedSource x ⊗ₖ 1) := by
  let J := referenceEdgeProductEncoding e
  let X := responsePairExcitedCode
  let Z := referencePairGroundCode
  let I : Matrix (ReferenceEdgeSpectatorState e) (ReferenceEdgeSpectatorState e) ℂ := 1
  let V := referenceMediatorFieldLift e x
  let F := referenceMediatorFieldLift (0 : Fin 1) x
  let S := responseMixedSource responseCalibratedSource x
  rw [← referenceEdgeProductEncoding_mul_pairGround]
  change V * (J * (Z ⊗ₖ I)) = (J * (X ⊗ₖ I)) * (S ⊗ₖ I)
  have hV : V * J = J * (F ⊗ₖ I) :=
    referenceEdgeProductEncoding_liftMediator e (responseMediatorFields x)
  have hF : F * Z = X * S := referencePairField_action x
  rw [← Matrix.mul_assoc V, hV, Matrix.mul_assoc J, Matrix.mul_assoc J,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hF]

/-- In logical chain coordinates, each diagonal second-order term is the response
matrix on the corresponding pair with identity on every spectator. -/
theorem referenceEdgeField_secondOrder {m : ℕ} (e : Fin m) (x : Fin 6 → ℂ) :
    Matrix.reindex (referenceEdgeLogicalCoordinates e) (referenceEdgeLogicalCoordinates e)
      (-(matrixPullback (referenceGroundEncoding m)
        (referenceMediatorFieldLift e x * referenceChainReducedResolvent m * referenceMediatorFieldLift e x))) =
      responseLocalSecondOrder x ⊗ₖ
        (1 : Matrix (ReferenceEdgeSpectatorState e) (ReferenceEdgeSpectatorState e) ℂ) := by
  let c := referenceEdgeLogicalCoordinates e
  let W := referenceGroundEncoding m
  let V := referenceMediatorFieldLift e x
  let R := referenceChainReducedResolvent m
  let E := W.submatrix id c.symm
  let I : Matrix (ReferenceEdgeSpectatorState e) (ReferenceEdgeSpectatorState e) ℂ := 1
  let J := referenceEdgeExcitedEncoding e
  let S := responseMixedSource responseCalibratedSource x
  let D := responseExcitedHamiltonian
  let A := V * E
  let B := S ⊗ₖ I
  let T := D⁻¹ ⊗ₖ I
  have hTransport : Matrix.reindex c c (matrixPullback W (V * R * V)) =
      matrixPullback E (V * R * V) := by
    symm
    exact matrixPullback_reindex (Equiv.refl _) c W (V * R * V)
  have hV : V.IsHermitian := liftSite_isHermitian _ (responseMediatorFields_isHermitian x)
  have hA : A = J * B := referenceEdgeField_action e x
  have hR : R * J = J * T := referenceEdgeExcitedEncoding_resolvent e
  have hJ : Jᴴ * J = 1 := referenceEdgeExcitedEncoding_isometry e
  have hPull : matrixPullback E (V * R * V) = Aᴴ * R * A := by
    simp only [matrixPullback_eq_mul, A, Matrix.conjTranspose_mul, hV.eq, Matrix.mul_assoc]
  have hComp : Aᴴ * R * A = Bᴴ * T * B := by
    rw [hA]
    exact isometric_quadratic_intertwines R T J B hR hJ
  have hKron : Bᴴ * T * B = (Sᴴ * D⁻¹ * S) ⊗ₖ I := by
    change (S ⊗ₖ I)ᴴ * (D⁻¹ ⊗ₖ I) * (S ⊗ₖ I) = _
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      show Iᴴ = 1 from Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_mul]
  change Matrix.reindexLinearEquiv ℂ ℂ c c (-(matrixPullback W (V * R * V))) =
    (- (Sᴴ * D⁻¹ * S)) ⊗ₖ I
  rw [map_neg]
  change -Matrix.reindex c c (matrixPullback W (V * R * V)) = _
  rw [hTransport, hPull, hComp, hKron]
  ext i j : 1
  simp only [Matrix.neg_apply, Matrix.kroneckerMap_apply, neg_mul]

end

end QMA1D

import QMA1D.ReferenceCanonicalGround
import QMA1D.ResponseRationalByproducts
import QMA1D.ResponseEffectiveHamiltonian

/-! The canonical numerical response is the exact compression of the physical fields. -/

namespace QMA1D

open Matrix
open scoped Kronecker

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

noncomputable section

def referenceCanonicalPairGroundCode : Matrix ResponsePairState (Fin 4) ℂ :=
  (referenceCanonicalGroundEncoding 1).submatrix id referencePairLogicalCoordinates

private theorem referenceCanonicalPairGround_rotate :
    referenceCanonicalPairGroundCode=responsePairFrame*responsePairVacuumCode referenceCanonicalCore := by
  let L := siteTensor (responsePairLocalGroundBasis referenceCanonicalCore)
  have hVac : responsePairVacuumCode referenceCanonicalCore=L.submatrix id referencePairLogicalCoordinates := rfl
  have hTensor : responsePairFrame*L=referenceCanonicalGroundEncoding 1 := by
    dsimp only [L]
    rw [responsePairFrame,siteTensor_mul,referenceCanonicalGroundEncoding]
    apply congrArg siteTensor
    funext j
    cases j
    · exact Matrix.one_mul _
    · rfl
  rw [referenceCanonicalPairGroundCode,hVac,← hTensor]
  simpa only [Matrix.submatrix_id_id] using Matrix.submatrix_mul responsePairFrame
    L id id referencePairLogicalCoordinates Function.bijective_id

private theorem referenceCanonicalPairGround_projector :
    referenceCanonicalPairGroundCode*referenceCanonicalPairGroundCodeᴴ=referenceChainProjector 1 := by
  rw [referenceCanonicalPairGroundCode,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id,referenceCanonicalGroundEncoding_projector]

private theorem referenceCanonicalPairGround_isometry :
    referenceCanonicalPairGroundCodeᴴ*referenceCanonicalPairGroundCode=1 := by
  rw [referenceCanonicalPairGroundCode,Matrix.conjTranspose_submatrix]
  change ((referenceCanonicalGroundEncoding 1)ᴴ).submatrix referencePairLogicalCoordinates
    (Equiv.refl ResponsePairState) * (referenceCanonicalGroundEncoding 1).submatrix
    (Equiv.refl ResponsePairState) referencePairLogicalCoordinates = _
  rw [Matrix.submatrix_mul_equiv,referenceCanonicalGroundEncoding_isometry,Matrix.submatrix_one_equiv]

theorem referenceCanonicalPairField_source (x : Fin 6 → ℂ) :
    responsePairExcitedCodeᴴ*(referenceMediatorFieldLift (0 : Fin 1) x*referenceCanonicalPairGroundCode) =
      responseMixedSource responseCanonicalSource x := by
  rw [responsePairExcitedCode_adjoint_mul,referenceCanonicalPairGround_rotate]
  have h := responsePair_rotatedFields_source referenceCanonicalCore x
  simp only [matrixPullback_eq_mul,Matrix.mul_assoc] at h
  simpa only [referenceMediatorFieldLift,Matrix.mul_assoc,responseCanonicalSource,referenceCanonicalCore] using h

theorem referenceCanonicalPairField_action (x : Fin 6 → ℂ) :
    referenceMediatorFieldLift (0 : Fin 1) x*referenceCanonicalPairGroundCode =
      responsePairExcitedCode*responseMixedSource responseCanonicalSource x := by
  let W := referenceCanonicalPairGroundCode
  let V := referenceMediatorFieldLift (0 : Fin 1) x
  let Q := referenceMediatorVacuumAt (0 : Fin 1)
  let J := responsePairExcitedCode
  let S := responseMixedSource responseCanonicalSource x
  let A := V*W
  have hW : referenceChainProjector 1*W=W := by
    rw [← referenceCanonicalPairGround_projector,Matrix.mul_assoc,referenceCanonicalPairGround_isometry,Matrix.mul_one]
  have hQ : Q*A=0 := by
    have h := referenceMediatorVacuumAt_mul_local_mul_projector (0 : Fin 1)
      (responseMediatorFields x) (responseMediatorFields_vacuum_sandwich x)
    change Q*V*referenceChainProjector 1=0 at h
    calc
      Q*A = (Q*V)*W := (Matrix.mul_assoc Q V W).symm
      _ = ((Q*V)*referenceChainProjector 1)*W := by rw [Matrix.mul_assoc (Q*V),hW]
      _ = 0 := by rw [h,Matrix.zero_mul]
  change A=J*S
  symm
  have hS : Jᴴ*A=S := referenceCanonicalPairField_source x
  rw [← hS,← Matrix.mul_assoc,responsePairExcitedCode_range,Matrix.sub_mul,Matrix.one_mul,
    show Q*A=0 from hQ,sub_zero]

theorem referenceCanonicalPairField_secondOrder (x : Fin 6 → ℂ) :
    -(referenceCanonicalPairGroundCodeᴴ*referenceMediatorFieldLift (0 : Fin 1) x*
      referenceChainReducedResolvent 1*referenceMediatorFieldLift (0 : Fin 1) x*referenceCanonicalPairGroundCode) =
      responseCanonicalSecondOrder x := by
  let W := referenceCanonicalPairGroundCode
  let V := referenceMediatorFieldLift (0 : Fin 1) x
  let R := referenceChainReducedResolvent 1
  let J := responsePairExcitedCode
  let S := responseMixedSource responseCanonicalSource x
  let D := responseExcitedHamiltonian
  let A := V*W
  have hJ : J*S=A := (referenceCanonicalPairField_action x).symm
  have hV : V.IsHermitian := liftSite_isHermitian _ (responseMediatorFields_isHermitian x)
  have hF : Aᴴ*R*A=Sᴴ*D⁻¹*S := by
    rw [← hJ]
    exact isometric_quadratic_intertwines R D⁻¹ J S responsePairExcitedCode_resolvent responsePairExcitedCode_isometry
  change -(Wᴴ*V*R*V*W)=-(Sᴴ*D⁻¹*S)
  have hL : Wᴴ*V*R*V*W=Aᴴ*R*A := by
    simp only [A,Matrix.conjTranspose_mul,hV.eq,Matrix.mul_assoc]
  rw [hL,hF]

def referenceCanonicalPairLogicalChange : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (referenceCanonicalBasisChange ⊗ₖ referenceCanonicalBasisChange)

private theorem referenceCanonicalPairLogicalChange_coordinates :
    (referenceCanonicalLogicalChange 1).submatrix referencePairLogicalCoordinates referencePairLogicalCoordinates =
      referenceCanonicalPairLogicalChange := by
  ext i j : 1
  obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).surjective i
  obtain ⟨⟨c,d⟩,rfl⟩ := (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).surjective j
  have hOne : (1 : Fin 2)≠0 := by decide
  simp only [referenceCanonicalLogicalChange,referenceCanonicalPairLogicalChange,Matrix.submatrix_apply,
    Matrix.reindex_apply,Equiv.symm_apply_apply,Matrix.kroneckerMap_apply,siteTensor_apply,
    Fintype.prod_sum_type,Fin.prod_univ_two,Fin.prod_univ_one,referenceCanonicalLogicalBlock,
    referencePairLogicalCoordinates,Equiv.coe_fn_mk,responsePairLogicalLabel,if_pos rfl,if_neg hOne,
    Matrix.one_apply_eq,mul_one]
  change (∏ x : Fin 2, referenceCanonicalBasisChange (if x=0 then a else b) (if x=0 then c else d)) = _
  rw [Fin.prod_univ_two]
  simp [hOne]

theorem referenceCanonicalPairGround_change :
    referencePairGroundCode*referenceCanonicalPairLogicalChange=referenceCanonicalPairGroundCode := by
  rw [← referenceCanonicalPairLogicalChange_coordinates,referenceCanonicalPairGroundCode,referencePairGroundCode]
  change (referenceGroundEncoding 1).submatrix id (Equiv.refl (ReferenceLogicalState 1)) *
    (referenceCanonicalLogicalChange 1).submatrix (Equiv.refl (ReferenceLogicalState 1)) referencePairLogicalCoordinates = _
  rw [Matrix.submatrix_mul_equiv,referenceCanonicalGround_change]

theorem referenceCanonicalSecondOrder_basis_change (x : Fin 6 → ℂ) :
    matrixPullback referenceCanonicalPairLogicalChange (responseLocalSecondOrder x) = responseCanonicalSecondOrder x := by
  rw [← referencePairField_secondOrder x,← referenceCanonicalPairField_secondOrder x,map_neg,matrixPullback_eq_mul,
    ← referenceCanonicalPairGround_change]
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem referenceCanonicalEdge_compression {m : ℕ} (e : Fin m) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    matrixPullback (referenceCanonicalLogicalChange m) (referenceEdgeLogicalLift e A) =
      referenceEdgeLogicalLift e (matrixPullback referenceCanonicalPairLogicalChange A) := by
  let c : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
  let B := Matrix.reindex c.symm c.symm A
  have hA : Matrix.reindex c c B = A := (Matrix.reindex c c).apply_symm_apply A
  conv_lhs => rw [← hA,referenceEdgeLogicalLift_pair,referenceCanonicalLogicalChange]
  have hL (i : ReferenceBlock m) : (referenceCanonicalLogicalBlock i)ᴴ*referenceCanonicalLogicalBlock i=1 := by
    cases i
    · exact referenceCanonicalBasisChange_isometry
    · simp [referenceCanonicalLogicalBlock]
  rw [matrixPullback_liftSitePair _ _ (referenceEdgeCore_ne e) _ hL]
  have hP := matrixPullback_reindex c c (referenceCanonicalBasisChange ⊗ₖ referenceCanonicalBasisChange) B
  rw [hA] at hP
  change _ = referenceEdgeLogicalLift e (matrixPullback
    (Matrix.reindex c c (referenceCanonicalBasisChange ⊗ₖ referenceCanonicalBasisChange)) A)
  rw [hP,referenceEdgeLogicalLift_pair]
  rfl

theorem referenceCanonicalMediatorPerturbation_compression {m : ℕ} (x : Fin m → Fin 6 → ℂ) :
    -(matrixPullback (referenceCanonicalGroundEncoding m)
      (referenceMediatorPerturbation x*referenceChainReducedResolvent m*referenceMediatorPerturbation x)) =
      ∑ e : Fin m, referenceEdgeLogicalLift e (responseCanonicalSecondOrder (x e)) := by
  rw [← referenceCanonicalGround_change,← matrixPullback_comp,← map_neg,
    referenceMediatorPerturbation_compression,map_sum]
  exact Finset.sum_congr rfl fun e _ => by
    rw [referenceCanonicalEdge_compression,referenceCanonicalSecondOrder_basis_change]

end
end QMA1D

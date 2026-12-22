import QMA1D.ResponsePhysicalOperator
import QMA1D.ReferenceVacuumSectors
import QMA1D.MediatorPathSupport

/-! The inverse in the response chart is the physical reduced resolvent on the
two-core window's excited mediator sector. -/

namespace QMA1D

open Matrix

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

section Sector

variable {α : Type*} [Fintype α] [DecidableEq α] (p : α → Prop) [DecidablePred p]

private def sectorInclusion : Matrix α {x // p x} ℂ :=
  (1 : Matrix α α ℂ).submatrix id Subtype.val

private theorem sectorInclusion_isometry :
    (sectorInclusion p)ᴴ * sectorInclusion p = 1 := by
  let I : Matrix α α ℂ := 1
  have h (x : {x // p x}) (i : α) : (sectorInclusion p)ᴴ x i = I x.val i := by
    simp [sectorInclusion, conjTranspose_apply, Matrix.one_apply, eq_comm, I]
  ext x y : 1
  calc
    _ = (I * I) x.val y.val := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h]
      rfl
    _ = _ := by simp [I, Matrix.one_apply, Subtype.ext_iff]

private theorem sectorInclusion_range :
    sectorInclusion p * (sectorInclusion p)ᴴ = Matrix.diagonal (fun x => if p x then 1 else 0) := by
  ext x y : 1
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hx : p x
  · let z : {i // p i} := ⟨x, hx⟩
    rw [Finset.sum_eq_single z]
    · simp [sectorInclusion, z, Matrix.one_apply, hx, eq_comm]
    · intro k _ h
      have hn : x ≠ k.val := fun he => h (Subtype.ext he.symm)
      simp [sectorInclusion, Matrix.one_apply, hn]
    · simp
  · have h (k : {i // p i}) : x ≠ k.val := fun he => hx (he.symm ▸ k.property)
    simp [sectorInclusion, Matrix.one_apply, h, hx]

private theorem sectorInclusion_adjoint_mul {β : Type*} (A : Matrix α β ℂ) :
    (sectorInclusion p)ᴴ * A = A.submatrix Subtype.val id := by
  have h : (sectorInclusion p)ᴴ = (1 : Matrix α α ℂ).submatrix Subtype.val id := by
    ext x y : 1
    simp [sectorInclusion, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
  rw [h]
  simpa only [Matrix.submatrix_id_id, Matrix.one_mul] using
    (Matrix.submatrix_mul (1 : Matrix α α ℂ) A (Subtype.val : {x // p x} → α)
      id id Function.bijective_id).symm

private theorem sectorInclusion_compress (A : Matrix α α ℂ) :
    (sectorInclusion p)ᴴ * A * sectorInclusion p = A.submatrix Subtype.val Subtype.val := by
  rw [sectorInclusion_adjoint_mul, sectorInclusion, ← Matrix.submatrix_mul A (1 : Matrix α α ℂ)
    Subtype.val id Subtype.val Function.bijective_id, Matrix.mul_one]

private theorem sectorFrame_compress (U A : Matrix α α ℂ) :
    (U * sectorInclusion p)ᴴ * A * (U * sectorInclusion p) =
      (matrixPullback U A).submatrix Subtype.val Subtype.val := by
  calc
    _ = (sectorInclusion p)ᴴ * matrixPullback U A * sectorInclusion p := by
      simp only [Matrix.conjTranspose_mul, matrixPullback_eq_mul, Matrix.mul_assoc]
    _ = _ := sectorInclusion_compress p _

private theorem sectorFrame_range (U V : Matrix α α ℂ) (hU : U * Uᴴ = 1)
    (hV : matrixPullback U V = Matrix.diagonal (fun x => if p x then 0 else 1)) :
    (U * sectorInclusion p) * (U * sectorInclusion p)ᴴ = 1 - V := by
  let E := sectorInclusion p
  have h : E * Eᴴ = 1 - matrixPullback U V := by
    rw [sectorInclusion_range, hV]
    ext x y : 1
    by_cases hxy : x = y
    · subst y
      by_cases hx : p x <;> simp [Matrix.sub_apply, Matrix.one_apply, hx]
    · simp [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.one_apply, hxy]
  calc
    _ = U * (E * Eᴴ) * Uᴴ := by simp only [E, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = U * Uᴴ - (U * Uᴴ) * V * (U * Uᴴ) := by
      rw [h, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, matrixPullback_eq_mul]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.one_mul, Matrix.mul_one]


end Sector

private abbrev responsePairExcitedPredicate (x : ResponsePairState) : Prop :=
  x (Sum.inr (0 : Fin 1)) ≠ 0

private theorem responsePairFrame_unitary_right : responsePairFrame * responsePairFrameᴴ = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl ResponsePairState)).mp responsePairFrame_isometry

private theorem liftSite_single_diagonal {σ : Type*} [Fintype σ] [DecidableEq σ]
    {ι : σ → Type*} [∀ j, DecidableEq (ι j)] (j : σ) (v : ι j) :
    liftSite j (Matrix.single v v (1 : ℂ)) =
      Matrix.diagonal (fun x => if x j ≠ v then 0 else 1) := by
  ext x y : 1
  rw [liftSite_apply_spectators, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst y
    by_cases hv : x j = v <;> simp [Matrix.single_apply, hv, Ne.symm, eq_comm]
  · rw [if_neg hxy]
    split_ifs with hs
    · have hnot : ¬(v = x j ∧ v = y j) := by
        intro h
        apply hxy
        funext k
        by_cases hk : k = j
        · subst k
          exact h.1.symm.trans h.2
        · exact hs ⟨k, hk⟩
      simp [Matrix.single_apply, hnot]
    · rfl

private theorem responsePairFrame_pullback_vacuum :
    matrixPullback responsePairFrame (referenceMediatorVacuumAt (0 : Fin 1)) =
      Matrix.diagonal (fun x => if responsePairExcitedPredicate x then 0 else 1) := by
  have hFrame (b : ReferenceBlock 1) : (responseBlockFrame b)ᴴ * responseBlockFrame b = 1 := by
    cases b
    · simp [responseBlockFrame]
    · exact responseMediatorFrame_isometry
  rw [referenceMediatorVacuumAt, responsePairFrame, matrixPullback_liftSite _ hFrame]
  change liftSite (ι := ReferenceBlockState (m := 1)) (Sum.inr (0 : Fin 1))
    (matrixPullback responseMediatorFrame referenceMediatorVacuum) = _
  rw [responseMediatorFrame_vacuum]
  exact liftSite_single_diagonal (ι := ReferenceBlockState (m := 1)) (Sum.inr (0 : Fin 1)) 0

/-- Isometric inclusion of the complete excited mediator sector into the physical pair. -/
def responsePairExcitedCode : Matrix ResponsePairState ResponseExcitedState ℂ :=
  responsePairFrame * sectorInclusion responsePairExcitedPredicate

/-- The adjoint gives the non-vacuum coordinates after rotating into the chart's frame. -/
theorem responsePairExcitedCode_adjoint_mul {β : Type*} (A : Matrix ResponsePairState β ℂ) :
    responsePairExcitedCodeᴴ * A = (responsePairFrameᴴ * A).submatrix responseExcitedEmbedding id := by
  rw [responsePairExcitedCode, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    sectorInclusion_adjoint_mul]
  rfl

theorem responsePairExcitedCode_isometry :
    responsePairExcitedCodeᴴ * responsePairExcitedCode = 1 := by
  rw [responsePairExcitedCode, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc responsePairFrameᴴ, responsePairFrame_isometry, Matrix.one_mul,
    sectorInclusion_isometry]

theorem responsePairExcitedCode_range :
    responsePairExcitedCode * responsePairExcitedCodeᴴ =
      1 - referenceMediatorVacuumAt (0 : Fin 1) :=
  sectorFrame_range responsePairExcitedPredicate _ _ responsePairFrame_unitary_right
    responsePairFrame_pullback_vacuum

theorem responsePairExcitedCode_compress :
    responsePairExcitedCodeᴴ * referenceChainH0 1 * responsePairExcitedCode =
      responseExcitedHamiltonian :=
  sectorFrame_compress responsePairExcitedPredicate responsePairFrame (referenceChainH0 1)

theorem responsePairExcitedCode_projector_zero :
    referenceChainProjector 1 * responsePairExcitedCode = 0 := by
  let J := responsePairExcitedCode
  have hJ : (J * Jᴴ) * J = J := by
    rw [Matrix.mul_assoc, responsePairExcitedCode_isometry, Matrix.mul_one]
  have hP : referenceChainProjector 1 * (J * Jᴴ) = 0 := by
    rw [responsePairExcitedCode_range, Matrix.mul_sub, Matrix.mul_one,
      ← (referenceMediatorVacuumAt_commute_projector (0 : Fin 1)).eq,
      referenceMediatorVacuumAt_mul_projector, sub_self]
  change referenceChainProjector 1 * J = 0
  calc
    _ = referenceChainProjector 1 * ((J * Jᴴ) * J) := congrArg (referenceChainProjector 1 * ·) hJ.symm
    _ = _ := by rw [← Matrix.mul_assoc, hP, Matrix.zero_mul]

theorem responsePairExcitedCode_intertwines :
    referenceChainH0 1 * responsePairExcitedCode = responsePairExcitedCode * responseExcitedHamiltonian := by
  let J := responsePairExcitedCode
  let H := referenceChainH0 1
  have hJ : (J * Jᴴ) * J = J := by
    rw [Matrix.mul_assoc, responsePairExcitedCode_isometry, Matrix.mul_one]
  have hC : Commute (J * Jᴴ) H := by
    rw [responsePairExcitedCode_range]
    exact (Commute.one_left _).sub_left (referenceMediatorVacuumAt_commute_hamiltonian (0 : Fin 1))
  calc
    H * J = H * ((J * Jᴴ) * J) := congrArg (H * ·) hJ.symm
    _ = J * (Jᴴ * H * J) := by rw [← Matrix.mul_assoc H, ← hC.eq, Matrix.mul_assoc J, Matrix.mul_assoc J]
    _ = _ := congrArg (J * ·) responsePairExcitedCode_compress

/-- The physical resolvent on this sector is exactly the inverse of the chart matrix. -/
theorem responsePairExcitedCode_resolvent :
    referenceChainReducedResolvent 1 * responsePairExcitedCode =
      responsePairExcitedCode * responseExcitedHamiltonian⁻¹ :=
  referenceChainReducedResolvent_mul_embed _ _ responsePairExcitedCode_intertwines
    responsePairExcitedCode_projector_zero responseExcitedHamiltonian_inverse.1

end

end QMA1D

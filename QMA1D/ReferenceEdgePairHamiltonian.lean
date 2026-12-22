import QMA1D.ReferenceEdgeCoordinates
import QMA1D.ReferenceEdgeSupportFactor
import QMA1D.SiteProductReindex

/-! Identification of the invariant edge Hamiltonian with the local physical pair. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

universe u

private theorem pullback_active_block {α ι κ : Type u} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι κ ℂ) (A : Matrix ι ι ℂ) (s : Bool) (hs : s = false) (h : α = ι)
    (hLocal : α = partialSiteIndex ι κ s) :
    (matrixPullback (partialSiteFirst W s) A).submatrix (Equiv.cast hLocal) (Equiv.cast hLocal) =
      A.submatrix (Equiv.cast h) (Equiv.cast h) := by
  subst s
  change (matrixPullback (1 : Matrix ι ι ℂ) A).submatrix (Equiv.cast h) (Equiv.cast h) = _
  rw [matrixPullback_eq_mul, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

private theorem referenceEdgeMap_distinct_ends {m : ℕ} (e : Fin m) : e.castSucc ≠ e.succ := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castSucc, Fin.val_succ] at hv
  omega

private theorem referenceEdgeBlockType {m : ℕ} (e : Fin m) (b : ReferenceBlock 1) :
    ReferenceBlockState b = ReferenceBlockState (referenceEdgeMap e b) := by
  rcases b with c | f
  · fin_cases c <;> rfl
  · rfl

theorem referenceEdgeActive_pullback {m : ℕ} (e : Fin m) (b : ReferenceBlock 1)
    (A : Matrix (ReferenceBlockState (referenceEdgeMap e b)) (ReferenceBlockState (referenceEdgeMap e b)) ℂ) :
    (matrixPullback (referenceEdgeBlockCode e (referenceEdgeActiveIndex e b).val) A).submatrix
      (referenceEdgeActiveLocalEquiv e b) (referenceEdgeActiveLocalEquiv e b) =
      A.submatrix (Equiv.cast (referenceEdgeBlockType e b)) (Equiv.cast (referenceEdgeBlockType e b)) := by
  change (matrixPullback
    (partialSiteFirst (referenceGroundBlockCode (referenceEdgeMap e b)) (referenceEdgeSpectator e (referenceEdgeMap e b)))
    A).submatrix (referenceEdgeActiveLocalEquiv e b) (referenceEdgeActiveLocalEquiv e b) = _
  unfold referenceEdgeActiveLocalEquiv
  exact pullback_active_block _ A _ (referenceEdgeMap_active e b) (referenceEdgeBlockType e b) _

private theorem referenceEdgeActive_block_eq {m : ℕ} (e : Fin m) (b : ReferenceBlock 1) :
    (matrixPullback (referenceEdgeBlockCode e (referenceEdgeActiveIndex e b).val)
      (referenceBlockHamiltonian (m := m) (referenceEdgeActiveIndex e b).val)).submatrix
      (referenceEdgeActiveLocalEquiv e b) (referenceEdgeActiveLocalEquiv e b) =
      referenceBlockHamiltonian b := by
  refine (referenceEdgeActive_pullback e b (referenceBlockHamiltonian (referenceEdgeMap e b))).trans ?_
  rcases b with c | f
  · fin_cases c <;> rfl
  · rfl

private theorem referenceEdgeActive_contact_eq {m : ℕ} (e : Fin m) (right : Bool) (b : ReferenceBlock 1) :
    (matrixPullback (referenceEdgeBlockCode e (referenceEdgeActiveIndex e b).val)
      (referenceContactLocal e right (referenceEdgeActiveIndex e b).val)).submatrix
      (referenceEdgeActiveLocalEquiv e b) (referenceEdgeActiveLocalEquiv e b) =
      referenceContactLocal (0 : Fin 1) right b := by
  refine (referenceEdgeActive_pullback e b (referenceContactLocal e right (referenceEdgeMap e b))).trans ?_
  have hEnds := referenceEdgeMap_distinct_ends e
  have hEnds' := hEnds.symm
  rcases b with c | f
  · fin_cases c <;> cases right <;>
      simp [referenceEdgeMap, referenceContactLocal, referenceNeighborCore, hEnds, hEnds'] <;> rfl
  · have hf : f = 0 := Subsingleton.elim _ _
    subst f
    simp [referenceEdgeMap, referenceContactLocal] <;> rfl

abbrev referenceEdgeActiveCoordinates {m : ℕ} (e : Fin m) :
    ReferenceChainState 1 ≃ ReferenceEdgeActiveState e :=
  (referenceEdgeActiveIndex e).piCongr (referenceEdgeActiveLocalEquiv e)

/-- The three active blocks carry the same Hamiltonian as the two-core response window. -/
theorem referenceEdgeActiveHamiltonian_reindex {m : ℕ} (e : Fin m) :
    Matrix.reindex (referenceEdgeActiveCoordinates e).symm (referenceEdgeActiveCoordinates e).symm
      (referenceEdgeActiveHamiltonian e) = referenceChainH0 1 := by
  let f := referenceEdgeActiveCoordinates e
  let L := Matrix.reindexLinearEquiv ℂ ℂ f.symm f.symm
  have hBlocks :
      L (∑ b : {b // referenceEdgeActivePredicate e b}, liftSite b
        (matrixPullback (referenceEdgeBlockCode e b.val) (referenceBlockHamiltonian (m := m) b.val))) =
      ∑ b : ReferenceBlock 1, liftSite b (referenceBlockHamiltonian b) := by
    rw [map_sum]
    symm
    refine Fintype.sum_equiv (referenceEdgeActiveIndex e) _ _ fun b => ?_
    symm
    change Matrix.reindex f.symm f.symm (liftSite (referenceEdgeActiveIndex e b)
      (matrixPullback (referenceEdgeBlockCode e (referenceEdgeActiveIndex e b).val)
        (referenceBlockHamiltonian (referenceEdgeActiveIndex e b).val))) = _
    calc
      _ = liftSite b ((matrixPullback
            (referenceEdgeBlockCode e (referenceEdgeActiveIndex e b).val)
            (referenceBlockHamiltonian (referenceEdgeActiveIndex e b).val)).submatrix
            (referenceEdgeActiveLocalEquiv e b) (referenceEdgeActiveLocalEquiv e b)) :=
        reindex_liftSite_piCongr (ι := ReferenceBlockState (m := 1))
          (κ := fun k : ReferenceEdgeActiveBlock e => ReferenceEdgeLocalState e k.val)
          (referenceEdgeActiveIndex e) (referenceEdgeActiveLocalEquiv e) b _
      _ = _ := congrArg (liftSite b) (referenceEdgeActive_block_eq e b)
  have hContact (right : Bool) : L (referenceEdgeActiveContact e right) = referenceContact (0 : Fin 1) right := by
    let B (b : ReferenceEdgeActiveBlock e) :=
      matrixPullback (referenceEdgeBlockCode e b.val) (referenceContactLocal e right b.val)
    have hR : Matrix.reindex f.symm f.symm (siteTensor B) =
        siteTensor (referenceContactLocal (0 : Fin 1) right) := by
      calc
        _ = siteTensor (fun b => (B (referenceEdgeActiveIndex e b)).submatrix
            (referenceEdgeActiveLocalEquiv e b) (referenceEdgeActiveLocalEquiv e b)) :=
          reindex_siteTensor_piCongr (ι := ReferenceBlockState (m := 1))
            (κ := fun k : ReferenceEdgeActiveBlock e => ReferenceEdgeLocalState e k.val)
            (referenceEdgeActiveIndex e) (referenceEdgeActiveLocalEquiv e) B
        _ = _ := congrArg siteTensor (funext fun b => referenceEdgeActive_contact_eq e right b)
    rw [referenceEdgeActiveContact, map_smul]
    change (4 : ℂ) • Matrix.reindex f.symm f.symm (siteTensor B) = _
    rw [hR, referenceContact, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  change L (referenceEdgeActiveHamiltonian e) = referenceChainH0 1
  rw [referenceEdgeActiveHamiltonian, map_add, map_add, hBlocks, hContact, hContact,
    referenceChainH0, Fin.sum_univ_one]

/-- Every invariant single-edge Hamiltonian is the local pair tensored with a spectator identity. -/
theorem referenceEdgeHamiltonian_reindex {m : ℕ} (e : Fin m) :
    Matrix.reindex (referenceEdgeCoordinates e) (referenceEdgeCoordinates e) (referenceEdgeHamiltonian e) =
      referenceChainH0 1 ⊗ₖ (1 : Matrix (ReferenceEdgeSpectatorState e) (ReferenceEdgeSpectatorState e) ℂ) := by
  let f := referenceEdgeActiveCoordinates e
  have h : Matrix.reindex f f (referenceChainH0 1) = referenceEdgeActiveHamiltonian e := by
    rw [← referenceEdgeActiveHamiltonian_reindex e]
    exact (Matrix.reindex f f).apply_symm_apply _
  rw [referenceEdgeHamiltonian_eq_liftActive, ← h]
  exact reindex_liftSiteSupport_split (referenceEdgeActivePredicate e) f (referenceChainH0 1)

end

end QMA1D

import QMA1D.ReferenceEdgePairHamiltonian

/-! The invariant edge window as an isometric embedding of the physical pair and spectator labels. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

abbrev ReferenceEdgeProductState {m : ℕ} (e : Fin m) :=
  ReferenceChainState 1 × ReferenceEdgeSpectatorState e

/-- The window embedding with the pair and spectators in separate coordinates. -/
def referenceEdgeProductEncoding {m : ℕ} (e : Fin m) :
    Matrix (ReferenceChainState m) (ReferenceEdgeProductState e) ℂ :=
  (referenceEdgeEncoding e).submatrix id (referenceEdgeCoordinates e).symm

theorem referenceEdgeProductEncoding_isometry {m : ℕ} (e : Fin m) :
    (referenceEdgeProductEncoding e)ᴴ * referenceEdgeProductEncoding e = 1 := by
  rw [referenceEdgeProductEncoding, Matrix.conjTranspose_submatrix]
  change ((referenceEdgeEncoding e)ᴴ).submatrix (referenceEdgeCoordinates e).symm
      (Equiv.refl (ReferenceChainState m)) * (referenceEdgeEncoding e).submatrix
      (Equiv.refl (ReferenceChainState m)) (referenceEdgeCoordinates e).symm = _
  rw [Matrix.submatrix_mul_equiv, referenceEdgeEncoding_isometry, Matrix.submatrix_one_equiv]

private theorem intertwines_submatrix_columns
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (M : Matrix α α ℂ) (J : Matrix α β ℂ) (N : Matrix β β ℂ)
    (h : M * J = J * N) (e : β ≃ γ) :
    M * J.submatrix id e.symm = J.submatrix id e.symm * Matrix.reindex e e N := by
  have hL : M * J.submatrix id e.symm = (M * J).submatrix id e.symm := by
    simpa only [Matrix.submatrix_id_id] using
      (Matrix.submatrix_mul M J id id e.symm Function.bijective_id).symm
  rw [hL, h, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

theorem referenceEdgeProductEncoding_intertwines {m : ℕ} (e : Fin m) :
    referenceChainH0 m * referenceEdgeProductEncoding e =
      referenceEdgeProductEncoding e *
        (referenceChainH0 1 ⊗ₖ (1 : Matrix (ReferenceEdgeSpectatorState e) (ReferenceEdgeSpectatorState e) ℂ)) := by
  rw [← referenceEdgeHamiltonian_reindex e]
  exact intertwines_submatrix_columns _ _ _ (referenceEdgeEncoding_intertwines e) _

/-- A matrix on the chosen physical mediator acts only in the pair coordinates. -/
theorem referenceEdgeProductEncoding_liftMediator {m : ℕ} (e : Fin m)
    (A : Matrix (SpinConfig 2 10) (SpinConfig 2 10) ℂ) :
    liftSite (ι := ReferenceBlockState (m := m)) (Sum.inr e) A * referenceEdgeProductEncoding e =
      referenceEdgeProductEncoding e *
        (liftSite (ι := ReferenceBlockState (m := 1)) (Sum.inr 0) A ⊗ₖ
          (1 : Matrix (ReferenceEdgeSpectatorState e) (ReferenceEdgeSpectatorState e) ℂ)) := by
  let j : ReferenceBlock 1 := Sum.inr 0
  let b := referenceEdgeActiveIndex e j
  let p := referenceEdgeActivePredicate e
  let B := matrixPullback (referenceEdgeBlockCode e (Sum.inr e)) A
  let T := liftSite (ι := ReferenceEdgeLocalState e) (Sum.inr e) B
  have hS : referenceEdgeSpectator e (Sum.inr e) = false := referenceEdgeMap_active e j
  have hInter : liftSite (ι := ReferenceBlockState (m := m)) (Sum.inr e) A * referenceEdgeEncoding e =
      referenceEdgeEncoding e * T :=
    liftSite_intertwines_block (referenceEdgeBlockCode e) (Sum.inr e) A B
      (partialSiteFirst_intertwines_local _ (referenceGroundBlockCode_isometry (Sum.inr e)) A _
        (fun h => ((Bool.false_ne_true (hS.symm.trans h))).elim))
  have hSupport : T = liftSiteSupport p (liftSite b B) :=
    supported_liftSite_eq (ι := ReferenceEdgeLocalState e) p b B
  let f := referenceEdgeActiveCoordinates e
  have hActive : Matrix.reindex f.symm f.symm (liftSite b B) =
      liftSite (ι := ReferenceBlockState (m := 1)) j A := by
    change Matrix.reindex f.symm f.symm (liftSite (referenceEdgeActiveIndex e j)
      (matrixPullback (referenceEdgeBlockCode e (referenceEdgeActiveIndex e j).val) A)) = _
    calc
      _ = liftSite (ι := ReferenceBlockState (m := 1)) j
          (B.submatrix (referenceEdgeActiveLocalEquiv e j) (referenceEdgeActiveLocalEquiv e j)) :=
        reindex_liftSite_piCongr (ι := ReferenceBlockState (m := 1))
          (κ := fun k : ReferenceEdgeActiveBlock e => ReferenceEdgeLocalState e k.val)
          (referenceEdgeActiveIndex e) (referenceEdgeActiveLocalEquiv e) j B
      _ = _ := congrArg (liftSite j) (referenceEdgeActive_pullback e j A)
  have hReindex : Matrix.reindex f f (liftSite (ι := ReferenceBlockState (m := 1)) j A) =
      liftSite b B := by
    rw [← hActive]
    exact (Matrix.reindex f f).apply_symm_apply _
  have hT : Matrix.reindex (referenceEdgeCoordinates e) (referenceEdgeCoordinates e) T =
      liftSite (ι := ReferenceBlockState (m := 1)) j A ⊗ₖ
        (1 : Matrix (ReferenceEdgeSpectatorState e) (ReferenceEdgeSpectatorState e) ℂ) := by
    rw [hSupport, ← hReindex]
    exact reindex_liftSiteSupport_split p f _
  rw [← hT]
  exact intertwines_submatrix_columns _ _ _ hInter _

end

end QMA1D

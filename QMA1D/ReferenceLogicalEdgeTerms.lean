import QMA1D.ReferenceEdgeGroundFactor
import QMA1D.ResponsePauliDecomposition
import QMA1D.OrderedSiteContact

/-! The local chart matrices act on precisely the adjacent source logical qubits. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

theorem referenceEdgeCore_ne {m : ℕ} (e : Fin m) :
    (Sum.inl e.castSucc : ReferenceBlock m) ≠ Sum.inl e.succ := by
  intro h
  have hh := congrArg Fin.val (Sum.inl.inj h)
  simp only [Fin.val_castSucc, Fin.val_succ] at hh
  omega

/-- View any four-dimensional response matrix as an operator on a logical edge. -/
def referenceEdgeLogicalLift {m : ℕ} (e : Fin m) :
    Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (ReferenceLogicalState m) (ReferenceLogicalState m) ℂ :=
  let c := (referenceEdgeLogicalCoordinates e).symm
  (Matrix.reindexLinearEquiv ℂ ℂ c c).toLinearMap.comp
    ((Matrix.kroneckerMapBilinear (Algebra.lmul ℂ ℂ).toLinearMap).flip
      (1 : Matrix (ReferenceEdgeSpectatorState e) (ReferenceEdgeSpectatorState e) ℂ))

theorem referenceEdgeLogicalLift_apply {m : ℕ} (e : Fin m) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    referenceEdgeLogicalLift e A =
      Matrix.reindex (referenceEdgeLogicalCoordinates e).symm (referenceEdgeLogicalCoordinates e).symm
        (A ⊗ₖ (1 : Matrix (ReferenceEdgeSpectatorState e) (ReferenceEdgeSpectatorState e) ℂ)) :=
  rfl

theorem referenceEdgeLogicalLift_one {m : ℕ} (e : Fin m) :
    referenceEdgeLogicalLift e 1 = 1 := by
  rw [referenceEdgeLogicalLift_apply, Matrix.one_kronecker_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

private theorem referenceEdgeLogical_spectators {m : ℕ} (e : Fin m) (x y : ReferenceLogicalState m) :
    ((referenceEdgeLogicalCoordinates e x).2 = (referenceEdgeLogicalCoordinates e y).2) ↔
      ∀ b : ReferenceBlock m, b ≠ Sum.inl e.castSucc → b ≠ Sum.inl e.succ → x b = y b := by
  rw [referenceEdgeLogicalCoordinates_spectators_eq]
  constructor
  · intro h b hl hr
    rcases b with c | f
    · have hL : c ≠ e.castSucc := fun hh => hl (congrArg Sum.inl hh)
      have hR : c ≠ e.succ := fun hh => hr (congrArg Sum.inl hh)
      exact h ⟨Sum.inl c, by simp [referenceEdgeActivePredicate, referenceEdgeSpectator, hL, hR]⟩
    · exact Subsingleton.elim _ _
  · intro h b
    have hl : b.val ≠ Sum.inl e.castSucc := by
      intro he
      apply b.property
      rw [he]
      simp [referenceEdgeActivePredicate, referenceEdgeSpectator]
    have hr : b.val ≠ Sum.inl e.succ := by
      intro he
      apply b.property
      rw [he]
      simp [referenceEdgeActivePredicate, referenceEdgeSpectator]
    exact h b.val hl hr

private theorem liftSitePair_reindex_product {σ β γ : Type*} [Fintype σ] [DecidableEq σ]
    {ι : σ → Type*} [∀ j, DecidableEq (ι j)] [DecidableEq γ]
    (a b : σ) (hab : a ≠ b) (f : ι a × ι b ≃ β) (c : (∀ j, ι j) ≃ β × γ)
    (hPair : ∀ x, (c x).1 = f (x a, x b))
    (hSpec : ∀ x y, (c x).2 = (c y).2 ↔ ∀ j, j ≠ a → j ≠ b → x j = y j)
    (A : Matrix (ι a × ι b) (ι a × ι b) ℂ) :
    Matrix.reindex c.symm c.symm (Matrix.reindex f f A ⊗ₖ (1 : Matrix γ γ ℂ)) =
      liftSitePair a b hab A := by
  ext x y : 1
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.kroneckerMap_apply,
    Matrix.one_apply, hPair, Equiv.symm_apply_apply, liftSitePair_apply]
  by_cases h : (c x).2 = (c y).2
  · rw [if_pos h, if_pos ((hSpec x y).1 h), mul_one]
  · rw [if_neg h, if_neg (fun h' => h ((hSpec x y).2 h')), mul_zero]

/-- Inserting a response pair is the same as lifting the matrix to the adjacent core coordinates. -/
theorem referenceEdgeLogicalLift_pair {m : ℕ} (e : Fin m)
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    referenceEdgeLogicalLift e (Matrix.reindex finProdFinEquiv finProdFinEquiv A) =
      liftSitePair (ι := ReferenceLogicalBlock (m := m)) (Sum.inl e.castSucc) (Sum.inl e.succ)
        (referenceEdgeCore_ne e) A := by
  rw [referenceEdgeLogicalLift_apply]
  exact liftSitePair_reindex_product (ι := ReferenceLogicalBlock (m := m)) _ _
    (referenceEdgeCore_ne e) (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4)
    (referenceEdgeLogicalCoordinates e) (referenceEdgeLogicalCoordinates_pair e)
    (referenceEdgeLogical_spectators e) A

theorem referenceEdgeLogicalLift_left {m : ℕ} (e : Fin m) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    referenceEdgeLogicalLift e (responsePairLeft A) =
      liftSite (ι := ReferenceLogicalBlock (m := m)) (Sum.inl e.castSucc) A := by
  have h := referenceEdgeLogicalLift_pair e (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
  rw [← responsePairLeft_apply A] at h
  exact h.trans (liftSitePair_tensor_one (ι := ReferenceLogicalBlock (m := m))
    (Sum.inl e.castSucc) (Sum.inl e.succ) (referenceEdgeCore_ne e) A)

theorem referenceEdgeLogicalLift_right {m : ℕ} (e : Fin m) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    referenceEdgeLogicalLift e (responsePairRight A) =
      liftSite (ι := ReferenceLogicalBlock (m := m)) (Sum.inl e.succ) A := by
  have h := referenceEdgeLogicalLift_pair e ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ A)
  rw [← responsePairRight_apply A] at h
  exact h.trans (liftSitePair_one_tensor (ι := ReferenceLogicalBlock (m := m))
    (Sum.inl e.castSucc) (Sum.inl e.succ) (referenceEdgeCore_ne e) A)

end

end QMA1D

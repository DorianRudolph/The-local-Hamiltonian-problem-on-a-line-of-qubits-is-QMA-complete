import QMA1D.ReferenceLogicalDimension
import QMA1D.SitePair

/-! The encoded sites and bonds give exactly the operators of the source qubit chain. -/

namespace QMA1D

open Matrix

noncomputable section

set_option maxHeartbeats 800000
set_option maxRecDepth 8192

private theorem referenceChainNeighbors_ne {m : ℕ} (e : Fin m) :
    (Sum.inl e.castSucc : ReferenceBlock m) ≠ Sum.inl e.succ := by
  intro h
  have hh := congrArg Fin.val (Sum.inl.inj h)
  simp only [Fin.val_castSucc, Fin.val_succ] at hh
  omega

private theorem referenceFinNeighbors_ne {m : ℕ} (e : Fin m) : e.castSucc ≠ e.succ :=
  fun h => referenceChainNeighbors_ne e (congrArg Sum.inl h)

/-- Erasing the vacuum labels sends a logical core field to its source site. -/
theorem referenceLogical_reindex_liftSite {m : ℕ} (i : Fin (m + 1))
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.reindex (referenceLogicalSpinCoordinates m) (referenceLogicalSpinCoordinates m)
        (liftSite (ι := ReferenceLogicalBlock (m := m)) (Sum.inl i) A) =
      embedSite i A := by
  rw [← liftSite_eq_embedSite]
  ext x y : 1
  let c := referenceLogicalSpinCoordinates m
  let u := c.symm x
  let v := c.symm y
  have h : (∀ j : {k : ReferenceBlock m // k ≠ Sum.inl i}, u j.val = v j.val) ↔
      ∀ j : {k : Fin (m + 1) // k ≠ i}, x j.val = y j.val := by
    constructor
    · intro h j
      exact h ⟨Sum.inl j.val, fun hh => j.property (Sum.inl.inj hh)⟩
    · rintro h ⟨j, hj⟩
      rcases j with j | f
      · exact h ⟨j, fun he => hj (congrArg Sum.inl he)⟩
      · exact Subsingleton.elim _ _
  change liftSite (ι := ReferenceLogicalBlock (m := m)) (Sum.inl i) A u v =
    liftSite (ι := fun _ : Fin (m + 1) => Fin 2) i A x y
  rw [liftSite_apply_spectators, liftSite_apply_spectators]
  by_cases hx : ∀ j : {k : Fin (m + 1) // k ≠ i}, x j.val = y j.val
  · rw [if_pos (h.2 hx), if_pos hx]
    rfl
  · rw [if_neg (fun h' => hx (h.1 h')), if_neg hx]

/-- Erasing the vacuum labels sends a logical two-core operator to its nearest-neighbor bond. -/
theorem referenceLogical_reindex_liftBond {m : ℕ} (e : Fin m)
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix.reindex (referenceLogicalSpinCoordinates m) (referenceLogicalSpinCoordinates m)
        (liftSitePair (ι := ReferenceLogicalBlock (m := m)) (Sum.inl e.castSucc) (Sum.inl e.succ)
          (referenceChainNeighbors_ne e) A) =
      embedBond (n := m + 1) e A := by
  have hne : bondLeft (n := m + 1) e ≠ bondRight (n := m + 1) e :=
    referenceFinNeighbors_ne e
  rw [← liftSitePair_embedBond (n := m + 1) e hne]
  ext x y : 1
  let c := referenceLogicalSpinCoordinates m
  let u := c.symm x
  let v := c.symm y
  have h :
      (∀ j : ReferenceBlock m, j ≠ Sum.inl e.castSucc → j ≠ Sum.inl e.succ → u j = v j) ↔
      ∀ j : Fin (m + 1), j ≠ e.castSucc → j ≠ e.succ → x j = y j := by
    constructor
    · intro h j hl hr
      exact h (.inl j) (fun hh => hl (Sum.inl.inj hh)) (fun hh => hr (Sum.inl.inj hh))
    · intro h j hl hr
      rcases j with j | f
      · exact h j (fun hh => hl (congrArg Sum.inl hh)) (fun hh => hr (congrArg Sum.inl hh))
      · exact Subsingleton.elim _ _
  change liftSitePair (ι := ReferenceLogicalBlock (m := m)) _ _ (referenceChainNeighbors_ne e) A u v =
    liftSitePair (ι := fun _ : Fin (m + 1) => Fin 2) e.castSucc e.succ hne A x y
  rw [liftSitePair_apply (ι := ReferenceLogicalBlock (m := m)) _ _ (referenceChainNeighbors_ne e) A u v,
    liftSitePair_apply (ι := fun _ : Fin (m + 1) => Fin 2) e.castSucc e.succ hne A x y]
  by_cases hx : ∀ j : Fin (m + 1), j ≠ e.castSucc → j ≠ e.succ → x j = y j
  · rw [if_pos (h.2 hx), if_pos hx]
    rfl
  · rw [if_neg (fun h' => hx (h.1 h')), if_neg hx]

end

end QMA1D

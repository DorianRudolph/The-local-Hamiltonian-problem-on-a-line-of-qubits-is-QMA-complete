import QMA1D.SiteProductSupport

/-! Ordered pairs of sites inside a finite product of site spaces. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

variable {σ : Type*} [DecidableEq σ] {ι κ : σ → Type*}

/-- Configurations on two distinct sites, in the specified order. -/
def sitePairEquiv (a b : σ) (hab : a ≠ b) (ι : σ → Type*) :
    (∀ j : {i // i = a ∨ i = b}, ι j) ≃ ι a × ι b :=
  Equiv.ofBijective (fun x => (x ⟨a, Or.inl rfl⟩, x ⟨b, Or.inr rfl⟩)) (by
    constructor
    · intro x y h
      funext j
      rcases j with ⟨j, hj⟩
      rcases hj with hj | hj
      · subst j
        exact congrArg Prod.fst h
      · subst j
        exact congrArg Prod.snd h
    · intro x
      let f (j : {i // i = a ∨ i = b}) : ι j :=
        if h : j.val = a then h.symm ▸ x.1 else (j.property.resolve_left h).symm ▸ x.2
      exact ⟨f, by simp [f, hab.symm]⟩)

private def sitePairMemberEquiv (a b : σ) (hab : a ≠ b) : Bool ≃ {i // i = a ∨ i = b} :=
  Equiv.ofBijective (fun j => if j then ⟨a, Or.inl rfl⟩ else ⟨b, Or.inr rfl⟩) (by
    constructor
    · intro x y h
      cases x <;> cases y <;> simp_all
    · rintro ⟨j, hj⟩
      rcases hj with hj | hj
      · subst j
        exact ⟨true, rfl⟩
      · subst j
        exact ⟨false, rfl⟩)

variable [Fintype σ]

theorem siteTensor_pair (a b : σ) (hab : a ≠ b) (W : ∀ j, Matrix (ι j) (κ j) ℂ) :
    siteTensor (fun j : {i // i = a ∨ i = b} => W j) =
      Matrix.reindex (sitePairEquiv a b hab ι).symm (sitePairEquiv a b hab κ).symm
        (W a ⊗ₖ W b) := by
  ext x y
  change (∏ j : {i // i = a ∨ i = b}, W j (x j) (y j)) =
    W a (x ⟨a, Or.inl rfl⟩) (y ⟨a, Or.inl rfl⟩) * W b (x ⟨b, Or.inr rfl⟩) (y ⟨b, Or.inr rfl⟩)
  let f (j : {i // i = a ∨ i = b}) := W j (x j) (y j)
  rw [← (sitePairMemberEquiv a b hab).prod_comp f, Fintype.prod_bool]
  rfl

variable [∀ j, DecidableEq (ι j)]

/-- Lift a two-site operator into product coordinates. -/
def liftSitePair (a b : σ) (hab : a ≠ b)
    (A : Matrix (ι a × ι b) (ι a × ι b) ℂ) : Matrix (∀ j, ι j) (∀ j, ι j) ℂ :=
  liftSiteSupport (fun j => j = a ∨ j = b)
    (Matrix.reindex (sitePairEquiv a b hab ι).symm (sitePairEquiv a b hab ι).symm A)

theorem liftSitePair_apply (a b : σ) (hab : a ≠ b)
    (A : Matrix (ι a × ι b) (ι a × ι b) ℂ) (x y : ∀ j, ι j) :
    liftSitePair a b hab A x y =
      if ∀ j, j ≠ a → j ≠ b → x j = y j then A (x a, x b) (y a, y b) else 0 := by
  classical
  rw [liftSitePair, liftSiteSupport_apply]
  simp only [Subtype.forall, not_or, and_imp]
  rfl

theorem liftSitePair_swap (a b : σ) (hab : a ≠ b) (A : Matrix (ι a × ι b) (ι a × ι b) ℂ) :
    liftSitePair b a hab.symm (Matrix.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _) A) =
      liftSitePair a b hab A := by
  ext x y
  simp only [liftSitePair_apply]
  have h : (∀ j, j ≠ b → j ≠ a → x j = y j) ↔ (∀ j, j ≠ a → j ≠ b → x j = y j) :=
    ⟨fun h j ha hb => h j hb ha, fun h j hb ha => h j ha hb⟩
  by_cases hx : ∀ j, j ≠ a → j ≠ b → x j = y j
  · rw [ite_eq_left (h.mpr hx), ite_eq_left hx]
    rfl
  · rw [ite_eq_right (fun hs => hx (h.mp hs)), ite_eq_right hx]

theorem liftSitePair_embedBond {d n : ℕ} (e : Fin (n - 1)) (h : bondLeft e ≠ bondRight e)
    (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    liftSitePair (ι := fun _ => Fin d) (bondLeft e) (bondRight e) h A = embedBond e A := by
  ext x y
  rw [liftSitePair_apply]
  simp only [embedBond, localMatrix, Matrix.of_apply, Finset.mem_insert, Finset.mem_singleton,
    not_or, and_imp]
  by_cases hx : ∀ j, j ≠ bondLeft e → j ≠ bondRight e → x j = y j
  · simp only [ite_eq_left hx]
  · simp only [ite_eq_right hx]

variable [∀ j, Fintype (ι j)] [∀ j, DecidableEq (κ j)]

theorem liftSitePair_compression (a b : σ) (hab : a ≠ b)
    (A : Matrix (ι a × ι b) (ι a × ι b) ℂ)
    (W : ∀ j, Matrix (ι j) (κ j) ℂ) (hW : ∀ j, (W j)ᴴ * W j = 1) :
    matrixPullback (siteTensor W) (liftSitePair a b hab A) =
      liftSitePair a b hab (matrixPullback (W a ⊗ₖ W b) A) := by
  rw [liftSitePair, liftSiteSupport_compression _ _ W hW, siteTensor_pair a b hab W,
    matrixPullback_reindex]
  rfl

theorem liftSitePair_norm_le [∀ j, Nonempty (ι j)]
    (a b : σ) (hab : a ≠ b) (A : Matrix (ι a × ι b) (ι a × ι b) ℂ) :
    opNorm (liftSitePair a b hab A) ≤ opNorm A := by
  unfold liftSitePair
  exact (liftSiteSupport_norm_le _ _).trans_eq (operatorNorm_reindex _ _ _)

theorem liftSitePair_action_norm_le [∀ j, Fintype (κ j)]
    [∀ j, Nonempty (ι j)] [∀ j, Nonempty (κ j)]
    (a b : σ) (hab : a ≠ b) (A : Matrix (ι a × ι b) (ι a × ι b) ℂ)
    (W : ∀ j, Matrix (ι j) (κ j) ℂ) (hW : ∀ j, (W j)ᴴ * W j = 1) :
    opNorm (liftSitePair a b hab A * siteTensor W) ≤ opNorm (A * (W a ⊗ₖ W b)) := by
  unfold liftSitePair
  refine (liftSiteSupport_action_norm_le _ _ W hW).trans_eq ?_
  rw [siteTensor_pair a b hab W]
  have hm : Matrix.reindex (sitePairEquiv a b hab ι).symm (sitePairEquiv a b hab ι).symm A *
      Matrix.reindex (sitePairEquiv a b hab ι).symm (sitePairEquiv a b hab κ).symm (W a ⊗ₖ W b) =
    Matrix.reindex (sitePairEquiv a b hab ι).symm (sitePairEquiv a b hab κ).symm (A * (W a ⊗ₖ W b)) := by
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  rw [hm, operatorNorm_reindex]

end
end QMA1D

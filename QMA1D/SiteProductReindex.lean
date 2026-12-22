import QMA1D.SiteProductSupport

/-! Relabeling product coordinates and supported operators. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

variable {σ τ : Type*} [Fintype σ] [Fintype τ] {ι : σ → Type*} {κ : τ → Type*}

theorem reindex_siteTensor_piCongr (e : σ ≃ τ) (f : ∀ j, ι j ≃ κ (e j))
    (A : ∀ k, Matrix (κ k) (κ k) ℂ) :
    Matrix.reindex (e.piCongr f).symm (e.piCongr f).symm (siteTensor A) =
      siteTensor (fun j => (A (e j)).submatrix (f j) (f j)) := by
  ext x y : 1
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, siteTensor_apply]
  symm
  refine Fintype.prod_equiv e _ _ fun j => ?_
  rw [Equiv.piCongr_apply_apply, Equiv.piCongr_apply_apply]

theorem reindex_liftSite_piCongr [DecidableEq σ] [DecidableEq τ]
    [∀ j, DecidableEq (ι j)] [∀ k, DecidableEq (κ k)]
    (e : σ ≃ τ) (f : ∀ j, ι j ≃ κ (e j)) (j : σ) (A : Matrix (κ (e j)) (κ (e j)) ℂ) :
    Matrix.reindex (e.piCongr f).symm (e.piCongr f).symm (liftSite (e j) A) =
      liftSite j (A.submatrix (f j) (f j)) := by
  simp only [liftSite, reindex_siteTensor_piCongr]
  apply congrArg siteTensor
  funext k
  by_cases h : k = j
  · subst k
    simp only [Function.update_self]
  · rw [Function.update_of_ne (fun he => h (e.injective he)), Function.update_of_ne h,
      Matrix.submatrix_one_equiv]

omit [Fintype τ] in
theorem reindex_liftSiteSupport_split [∀ j, DecidableEq (ι j)]
    (p : σ → Prop) [DecidablePred p] {α : Type*}
    (f : α ≃ (∀ k : {i // p i}, ι k)) (A : Matrix α α ℂ) :
    let e := (Equiv.piEquivPiSubtypeProd p ι).trans (Equiv.prodCongr f.symm (Equiv.refl _))
    Matrix.reindex e e (liftSiteSupport p (Matrix.reindex f f A)) =
      A ⊗ₖ (1 : Matrix (∀ k : {i // ¬p i}, ι k) (∀ k : {i // ¬p i}, ι k) ℂ) := by
  ext x y : 1
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, liftSiteSupport, Equiv.symm_trans_apply,
    Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Matrix.kroneckerMap_apply, Prod.map_fst, Prod.map_snd,
    Equiv.symm_apply_apply, Equiv.refl_symm, Equiv.refl_apply]
  rfl

end

end QMA1D

import QMA1D.SitePair
import QMA1D.PartialSiteCompression

/-! Product changes of basis preserve the support of a local operator. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {ι κ : σ → Type*}
  [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] [∀ j, DecidableEq (κ j)]

theorem matrixPullback_liftSiteSupport (p : σ → Prop) [DecidablePred p]
    (W : ∀ j, Matrix (ι j) (κ j) ℂ) (hW : ∀ j, (W j)ᴴ * W j = 1)
    (A : Matrix (∀ j : {i // p i}, ι j) (∀ j : {i // p i}, ι j) ℂ) :
    matrixPullback (siteTensor W) (liftSiteSupport p A) =
      liftSiteSupport p (matrixPullback (siteTensor (fun j : {i // p i} => W j)) A) := by
  let T := siteTensor (fun j : {i // ¬p i} => W j)
  have hOne : matrixPullback T
      (1 : Matrix (∀ j : {i // ¬p i}, ι j) (∀ j : {i // ¬p i}, ι j) ℂ) = 1 := by
    change Tᴴ * (1 : Matrix (∀ j : {i // ¬p i}, ι j) (∀ j : {i // ¬p i}, ι j) ℂ) * T = 1
    rw [Matrix.mul_one]
    exact siteTensor_isometry _ (fun j => hW j)
  rw [siteTensor_split p W, liftSiteSupport, matrixPullback_reindex, matrixPullback_kronecker, hOne]
  rfl

theorem matrixPullback_liftSitePair (a b : σ) (hab : a ≠ b)
    (W : ∀ j, Matrix (ι j) (κ j) ℂ) (hW : ∀ j, (W j)ᴴ * W j = 1)
    (A : Matrix (ι a × ι b) (ι a × ι b) ℂ) :
    matrixPullback (siteTensor W) (liftSitePair a b hab A) =
      liftSitePair a b hab (matrixPullback (W a ⊗ₖ W b) A) := by
  rw [liftSitePair, matrixPullback_liftSiteSupport _ W hW, siteTensor_pair a b hab,
    matrixPullback_reindex]
  rfl

end
end QMA1D

import QMA1D.SitePairPullback

/-! Invertible site filters transport local kernel constraints. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {ι : σ → Type*}
  [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]

/-- Invertibility of a product of invertible single-site filters. -/
def siteTensorUnit (L : ∀ j, (Matrix (ι j) (ι j) ℂ)ˣ) :
    (Matrix (∀ j, ι j) (∀ j, ι j) ℂ)ˣ where
  val := siteTensor (fun j => (L j : Matrix (ι j) (ι j) ℂ))
  inv := siteTensor (fun j => (↑(L j)⁻¹ : Matrix (ι j) (ι j) ℂ))
  val_inv := by
    rw [siteTensor_mul]
    simpa only [Units.mul_inv] using (siteTensor_one (ι := ι))
  inv_val := by
    rw [siteTensor_mul]
    simpa only [Units.inv_mul] using (siteTensor_one (ι := ι))

private theorem liftSiteSupport_filter_kernel (p : σ → Prop) [DecidablePred p]
    (L : ∀ j, (Matrix (ι j) (ι j) ℂ)ˣ)
    (A : Matrix (∀ j : {i // p i}, ι j) (∀ j : {i // p i}, ι j) ℂ)
    (ψ : (∀ j, ι j) → ℂ)
    (h : (liftSiteSupport p A).mulVec ((siteTensor fun j => (L j : Matrix (ι j) (ι j) ℂ)).mulVec ψ) = 0) :
    (liftSiteSupport p (matrixPullback
      (siteTensor fun j : {i // p i} => (L j : Matrix (ι j) (ι j) ℂ)) A)).mulVec ψ = 0 := by
  let e := (Equiv.piEquivPiSubtypeProd p ι).symm
  let U := siteTensor (fun j => (L j : Matrix (ι j) (ι j) ℂ))
  let W := siteTensor (fun j : {i // p i} => (L j : Matrix (ι j) (ι j) ℂ))
  let V := siteTensorUnit (fun j : {i // ¬p i} => L j)
  let S := (V : Matrix (∀ j : {i // ¬p i}, ι j) (∀ j : {i // ¬p i}, ι j) ℂ)
  let R := (↑V⁻¹ : Matrix (∀ j : {i // ¬p i}, ι j) (∀ j : {i // ¬p i}, ι j) ℂ)
  let B := matrixPullback W A
  have hRS : R * S = 1 := V.inv_mul
  have hSR : S * R = 1 := V.mul_inv
  have hUndo : (R * Rᴴ) * (Sᴴ * S) = 1 := by
    have hAdj : Rᴴ * Sᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hSR, Matrix.conjTranspose_one]
    calc
      _ = R * (Rᴴ * Sᴴ) * S := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hAdj, Matrix.mul_one, hRS]
  have hPull : matrixPullback U (liftSiteSupport p A) =
      Matrix.reindex e e (B ⊗ₖ (Sᴴ * S)) := by
    change matrixPullback (siteTensor fun j => (L j : Matrix (ι j) (ι j) ℂ)) (liftSiteSupport p A) = _
    rw [siteTensor_split p, liftSiteSupport, matrixPullback_reindex, matrixPullback_kronecker]
    change Matrix.reindex e e (B ⊗ₖ matrixPullback S 1) = _
    change Matrix.reindex e e (B ⊗ₖ (Sᴴ * 1 * S)) = _
    rw [Matrix.mul_one]
  have hZero : (matrixPullback U (liftSiteSupport p A)).mulVec ψ = 0 := by
    change (liftSiteSupport p A).mulVec (U.mulVec ψ) = 0 at h
    change (Uᴴ * liftSiteSupport p A * U).mulVec ψ = 0
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  let J := Matrix.reindex e e ((1 : Matrix (∀ j : {i // p i}, ι j) (∀ j : {i // p i}, ι j) ℂ) ⊗ₖ (R * Rᴴ))
  have hCancel : J * matrixPullback U (liftSiteSupport p A) = liftSiteSupport p B := by
    rw [hPull]
    change Matrix.reindex e e (1 ⊗ₖ (R * Rᴴ)) * Matrix.reindex e e (B ⊗ₖ (Sᴴ * S)) =
      Matrix.reindex e e (B ⊗ₖ 1)
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hUndo]
  change (liftSiteSupport p B).mulVec ψ = _
  rw [← hCancel, ← Matrix.mulVec_mulVec, hZero, Matrix.mulVec_zero]

/-- Transform the kernel condition for a two-site term under a product of invertible filters. -/
theorem liftSitePair_filter_kernel (a b : σ) (hab : a ≠ b)
    (L : ∀ j, (Matrix (ι j) (ι j) ℂ)ˣ)
    (A : Matrix (ι a × ι b) (ι a × ι b) ℂ) (ψ : (∀ j, ι j) → ℂ)
    (h : (liftSitePair a b hab A).mulVec ((siteTensor fun j => (L j : Matrix (ι j) (ι j) ℂ)).mulVec ψ) = 0) :
    (liftSitePair a b hab (matrixPullback ((L a : Matrix (ι a) (ι a) ℂ) ⊗ₖ
      (L b : Matrix (ι b) (ι b) ℂ)) A)).mulVec ψ = 0 := by
  unfold liftSitePair at h ⊢
  have hL := liftSiteSupport_filter_kernel (fun j => j = a ∨ j = b) L _ ψ h
  have hPair := siteTensor_pair (ι := ι) (κ := ι) a b hab
    (fun j => (L j : Matrix (ι j) (ι j) ℂ))
  rw [hPair, matrixPullback_reindex] at hL
  exact hL

end

end QMA1D

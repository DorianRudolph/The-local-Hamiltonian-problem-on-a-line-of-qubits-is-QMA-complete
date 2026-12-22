import QMA1D.SiteProduct
import QMA1D.SiteBoundary

/-! Lift a local matrix and its compression to a finite product of sites. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

private theorem vecNormSq_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (v : β → ℂ) : vecNormSq (v ∘ e) = vecNormSq v := by
  simp only [vecNormSq_sum_normSq, Function.comp_apply]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

private theorem operatorNorm_reindex_le {α β α' β' : Type*}
    [Fintype α] [Fintype α'] [Fintype β] [Fintype β']
    [DecidableEq β] [DecidableEq β'] [Nonempty β'] (e : α ≃ α') (f : β ≃ β')
    (A : Matrix α β ℂ) : opNorm (Matrix.reindex e f A) ≤ opNorm A := by
  apply opNorm_le_of_unit_bound
  intro v hv
  have hmul : (Matrix.reindex e f A).mulVec v = A.mulVec (v ∘ f) ∘ e.symm := by
    funext x
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact (Fintype.sum_equiv f _ _ fun y => by rw [Equiv.symm_apply_apply]).symm
  rw [hmul, vecNormSq_comp_equiv]
  simpa only [vecNormSq_comp_equiv, hv, Real.sqrt_one, mul_one] using opNorm_mulVec_le A (v ∘ f)

theorem operatorNorm_reindex {α β α' β' : Type*}
    [Fintype α] [Fintype α'] [Fintype β] [Fintype β']
    [DecidableEq β] [DecidableEq β'] [Nonempty β] [Nonempty β']
    (e : α ≃ α') (f : β ≃ β') (A : Matrix α β ℂ) :
    opNorm (Matrix.reindex e f A) = opNorm A := by
  refine le_antisymm (operatorNorm_reindex_le e f A) ?_
  have h : Matrix.reindex e.symm f.symm (Matrix.reindex e f A) = A := by
    ext x y
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  simpa only [h] using operatorNorm_reindex_le e.symm f.symm (Matrix.reindex e f A)

theorem operatorNorm_isometry_le_one {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [Nonempty β] (W : Matrix α β ℂ) (hW : Wᴴ * W = 1) : opNorm W ≤ 1 := by
  apply opNorm_le_of_unit_bound
  intro v hv
  have h : rayleigh (Wᴴ * W) v = vecNormSq (W.mulVec v) := by
    unfold rayleigh vecNormSq
    rw [← Matrix.mulVec_mulVec, innerVec_conjTranspose_mulVec, Matrix.conjTranspose_conjTranspose]
  rw [← h, hW, rayleigh, Matrix.one_mulVec, ← vecNormSq, hv, Real.sqrt_one]

variable {σ : Type*} [Fintype σ] {ι κ : σ → Type*}

theorem siteTensor_split (p : σ → Prop) [DecidablePred p] (A : ∀ j, Matrix (ι j) (κ j) ℂ) :
    siteTensor A =
      Matrix.reindex (Equiv.piEquivPiSubtypeProd p ι).symm (Equiv.piEquivPiSubtypeProd p κ).symm
        (siteTensor (fun j : {i // p i} => A j) ⊗ₖ siteTensor (fun j : {i // ¬p i} => A j)) := by
  ext x y
  change (∏ j, A j (x j) (y j)) =
    (∏ j : {i // p i}, A j (x j) (y j)) * ∏ j : {i // ¬p i}, A j (x j) (y j)
  exact (Fintype.prod_subtype_mul_prod_subtype p _).symm

/-- Insert an operator on a subset of sites with identity on the complement. -/
def liftSiteSupport (p : σ → Prop) [DecidablePred p] [∀ j, DecidableEq (ι j)]
    (A : Matrix (∀ j : {i // p i}, ι j) (∀ j : {i // p i}, ι j) ℂ) :
    Matrix (∀ j, ι j) (∀ j, ι j) ℂ :=
  Matrix.reindex (Equiv.piEquivPiSubtypeProd p ι).symm (Equiv.piEquivPiSubtypeProd p ι).symm
    (A ⊗ₖ (1 : Matrix (∀ j : {i // ¬p i}, ι j) (∀ j : {i // ¬p i}, ι j) ℂ))

theorem liftSiteSupport_apply (p : σ → Prop) [DecidablePred p] [∀ j, DecidableEq (ι j)]
    (A : Matrix (∀ j : {i // p i}, ι j) (∀ j : {i // p i}, ι j) ℂ) (x y : ∀ j, ι j) :
    liftSiteSupport p A x y =
      if ∀ j : {i // ¬p i}, x j = y j then A (fun j => x j) (fun j => y j) else 0 := by
  classical
  change A (fun j => x j) (fun j => y j) *
    (1 : Matrix (∀ j : {i // ¬p i}, ι j) (∀ j : {i // ¬p i}, ι j) ℂ)
      (fun j => x j) (fun j => y j) = _
  simp only [Matrix.one_apply, funext_iff, mul_ite, mul_one, mul_zero]

theorem liftSiteSupport_eq_localMatrix {d n : ℕ} (s : Finset (Fin n))
    (A : Matrix ({j // j ∈ s} → Fin d) ({j // j ∈ s} → Fin d) ℂ) :
    liftSiteSupport (ι := fun _ => Fin d) (· ∈ s) A =
      localMatrix s (fun x (j : {j // j ∈ s}) => x j) A := by
  ext x y
  rw [liftSiteSupport_apply]
  simp only [localMatrix, Matrix.of_apply, Subtype.forall]

variable [DecidableEq σ] [∀ j, Fintype (ι j)] [∀ j, Fintype (κ j)]
  [∀ j, DecidableEq (ι j)] [∀ j, DecidableEq (κ j)]

omit [∀ j, Fintype (κ j)] in
theorem liftSiteSupport_compression (p : σ → Prop) [DecidablePred p]
    (A : Matrix (∀ j : {i // p i}, ι j) (∀ j : {i // p i}, ι j) ℂ)
    (W : ∀ j, Matrix (ι j) (κ j) ℂ) (hW : ∀ j, (W j)ᴴ * W j = 1) :
    matrixPullback (siteTensor W) (liftSiteSupport p A) =
      liftSiteSupport p (matrixPullback (siteTensor (fun j : {i // p i} => W j)) A) := by
  let V := siteTensor (fun j : {i // ¬p i} => W j)
  have hV : matrixPullback V 1 = 1 := by
    change Vᴴ * (1 : Matrix (∀ j : {i // ¬p i}, ι j) (∀ j : {i // ¬p i}, ι j) ℂ) * V = 1
    rw [Matrix.mul_one]
    exact siteTensor_isometry _ (fun j => hW j)
  rw [siteTensor_split p, liftSiteSupport, matrixPullback_reindex, matrixPullback_kronecker]
  change Matrix.reindex _ _ (_ ⊗ₖ matrixPullback V 1) = _
  rw [hV]
  rfl

/-- The lift of a local operator acts on the spectator codes by isometries. -/
theorem liftSiteSupport_action_norm_le (p : σ → Prop) [DecidablePred p]
    [∀ j, Nonempty (ι j)] [∀ j, Nonempty (κ j)]
    (A : Matrix (∀ j : {i // p i}, ι j) (∀ j : {i // p i}, ι j) ℂ)
    (W : ∀ j, Matrix (ι j) (κ j) ℂ) (hW : ∀ j, (W j)ᴴ * W j = 1) :
    opNorm (liftSiteSupport p A * siteTensor W) ≤
      opNorm (A * siteTensor (fun j : {i // p i} => W j)) := by
  let U := siteTensor (fun j : {i // p i} => W j)
  let V := siteTensor (fun j : {i // ¬p i} => W j)
  have hV : opNorm V ≤ 1 := operatorNorm_isometry_le_one _ (siteTensor_isometry _ (fun j => hW j))
  have hmul : liftSiteSupport p A * siteTensor W =
      Matrix.reindex (Equiv.piEquivPiSubtypeProd p ι).symm (Equiv.piEquivPiSubtypeProd p κ).symm
        ((A * U) ⊗ₖ V) := by
    rw [liftSiteSupport, siteTensor_split p]
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul]
    rfl
  rw [hmul, operatorNorm_reindex]
  exact (operatorNorm_kronecker_le (A * U) V).trans
    (mul_le_of_le_one_right (operatorNorm_nonneg _) hV)

theorem liftSiteSupport_norm_le (p : σ → Prop) [DecidablePred p] [∀ j, Nonempty (ι j)]
    (A : Matrix (∀ j : {i // p i}, ι j) (∀ j : {i // p i}, ι j) ℂ) :
    opNorm (liftSiteSupport p A) ≤ opNorm A := by
  rw [liftSiteSupport, operatorNorm_reindex]
  exact operatorNorm_kronecker_one_le A

/-- Lifted bond action bounds add over an arbitrary finite collection of supports. -/
theorem sum_liftSiteSupport_action_norm_le {E : Type*} (edges : Finset E)
    [∀ j, Nonempty (ι j)] [∀ j, Nonempty (κ j)]
    (p : E → σ → Prop) [∀ e, DecidablePred (p e)]
    (A : ∀ e, Matrix (∀ j : {i // p e i}, ι j) (∀ j : {i // p e i}, ι j) ℂ)
    (W : ∀ j, Matrix (ι j) (κ j) ℂ) (hW : ∀ j, (W j)ᴴ * W j = 1) :
    opNorm ((∑ e ∈ edges, liftSiteSupport (p e) (A e)) * siteTensor W) ≤
      ∑ e ∈ edges, opNorm (A e * siteTensor (fun j : {i // p e i} => W j)) := by
  rw [Matrix.sum_mul]
  exact (operatorNorm_sum_le _ _).trans
    (Finset.sum_le_sum fun e _ => liftSiteSupport_action_norm_le (p e) (A e) W hW)

end
end QMA1D

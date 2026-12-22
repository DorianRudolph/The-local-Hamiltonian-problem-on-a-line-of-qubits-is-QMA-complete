import QMA1D.SiteProductSupport

/-! Bounds on an observable when product encodings change on its support. -/

namespace QMA1D

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {ι κ : σ → Type*}

theorem siteTensor_split_at (W : ∀ j, Matrix (ι j) (κ j) ℂ) (j : σ) :
    siteTensor W = Matrix.reindex (Equiv.piSplitAt j ι).symm (Equiv.piSplitAt j κ).symm
      (W j ⊗ₖ siteTensor (fun i : {i // i ≠ j} => W i)) := by
  ext x y
  change (∏ i, W i (x i) (y i)) = W j (x j) (y j) * ∏ i : {i // i ≠ j}, W i (x i) (y i)
  exact Fintype.prod_eq_mul_prod_subtype_ne _ j

variable [∀ j, Fintype (ι j)] [∀ j, Fintype (κ j)] [∀ j, DecidableEq (ι j)]
  [∀ j, DecidableEq (κ j)] [∀ j, Nonempty (ι j)] [∀ j, Nonempty (κ j)]

theorem liftSite_action_norm_le (W : ∀ j, Matrix (ι j) (κ j) ℂ) (hW : ∀ j, (W j)ᴴ * W j = 1)
    (j : σ) (A : Matrix (ι j) (ι j) ℂ) :
    opNorm (liftSite j A * siteTensor W) ≤ opNorm (A * W j) := by
  let V := siteTensor (fun i : {i // i ≠ j} => W i)
  have hV : opNorm V ≤ 1 := operatorNorm_isometry_le_one _
    (siteTensor_isometry _ (fun i => hW i))
  have hprod : liftSite j A * siteTensor W = Matrix.reindex
      (Equiv.piSplitAt j ι).symm (Equiv.piSplitAt j κ).symm ((A * W j) ⊗ₖ V) := by
    rw [liftSite_eq_reindex, siteTensor_split_at W j]
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul]
    rfl
  rw [hprod, operatorNorm_reindex]
  exact (operatorNorm_kronecker_le (A * W j) V).trans
    (mul_le_of_le_one_right (operatorNorm_nonneg _) hV)

private theorem siteTensor_update_sub_norm_le (W : ∀ j, Matrix (ι j) (κ j) ℂ)
    (hW : ∀ j, (W j)ᴴ * W j = 1) (j : σ) (A B : Matrix (ι j) (κ j) ℂ) :
    opNorm (siteTensor (Function.update W j A) - siteTensor (Function.update W j B)) ≤ opNorm (A - B) := by
  let V := siteTensor (fun i : {i // i ≠ j} => W i)
  let e := (Equiv.piSplitAt j ι).symm
  let f := (Equiv.piSplitAt j κ).symm
  have hV : opNorm V ≤ 1 := operatorNorm_isometry_le_one _ (siteTensor_isometry _ (fun i => hW i))
  have heq (C : Matrix (ι j) (κ j) ℂ) :
      siteTensor (Function.update W j C) = Matrix.reindex e f (C ⊗ₖ V) := by
    rw [siteTensor_split_at _ j, Function.update_self]
    have hrest (i : {i // i ≠ j}) : Function.update W j C i = W i := Function.update_of_ne i.property _ _
    simp only [hrest, e, f, V]
  have hsub : Matrix.reindex e f (A ⊗ₖ V) - Matrix.reindex e f (B ⊗ₖ V) =
      Matrix.reindex e f ((A - B) ⊗ₖ V) := by
    ext x y
    simp only [Matrix.sub_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      sub_mul]
  rw [heq, heq, hsub, operatorNorm_reindex]
  exact (operatorNorm_kronecker_le (A - B) V).trans
    (mul_le_of_le_one_right (operatorNorm_nonneg _) hV)

theorem siteTensor_sub_norm_le (W J : ∀ j, Matrix (ι j) (κ j) ℂ)
    (hW : ∀ j, (W j)ᴴ * W j = 1) (hJ : ∀ j, (J j)ᴴ * J j = 1) :
    opNorm (siteTensor W - siteTensor J) ≤ ∑ j, opNorm (W j - J j) := by
  let F (s : Finset σ) (j : σ) := if j ∈ s then W j else J j
  have hF (s : Finset σ) (j : σ) : (F s j)ᴴ * F s j = 1 := by
    by_cases hj : j ∈ s <;> simp [F, hj, hW, hJ]
  have h (s : Finset σ) : opNorm (siteTensor (F s) - siteTensor J) ≤ ∑ j ∈ s, opNorm (W j - J j) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [F, Finset.notMem_empty, ite_false, sub_self, Finset.sum_empty]
      apply opNorm_le_of_unit_bound
      intro v _
      simp [vecNormSq, innerVec]
    | @insert j s hj ih =>
      have hNew : F (insert j s) = Function.update (F s) j (W j) := by
        funext i
        by_cases hi : i = j
        · subst i
          simp [F]
        · simp [F, hi, Function.update_of_ne]
      have hOld : Function.update (F s) j (J j) = F s := by
        rw [show J j = F s j by simp [F, hj], Function.update_eq_self]
      have hStep := siteTensor_update_sub_norm_le (F s) (hF s) j (W j) (J j)
      rw [← hNew, hOld] at hStep
      rw [Finset.sum_insert hj]
      calc
        _ = opNorm ((siteTensor (F (insert j s)) - siteTensor (F s)) +
          (siteTensor (F s) - siteTensor J)) := by rw [sub_add_sub_cancel]
        _ ≤ _ := (operatorNorm_add_le _ _).trans (add_le_add hStep ih)
  simpa only [F, Finset.mem_univ, ite_true] using h Finset.univ

theorem matrixPullback_sub_norm_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β]
    (W J : Matrix α β ℂ) (hW : Wᴴ * W = 1) (hJ : Jᴴ * J = 1) (A : Matrix α α ℂ) :
    opNorm (matrixPullback W A - matrixPullback J A) ≤ 2 * opNorm A * opNorm (W - J) := by
  have hnorm (X : Matrix α β ℂ) : opNorm Xᴴ = opNorm X := by
    rw [operatorNorm_eq_l2, Matrix.l2_opNorm_conjTranspose, ← operatorNorm_eq_l2]
  have hW' : opNorm Wᴴ ≤ 1 := (hnorm W).trans_le (operatorNorm_isometry_le_one W hW)
  have hJ' : opNorm J ≤ 1 := operatorNorm_isometry_le_one J hJ
  have hsplit : matrixPullback W A - matrixPullback J A =
      (Wᴴ * A) * (W - J) + ((W - J)ᴴ * A) * J := by
    change Wᴴ * A * W - Jᴴ * A * J = _
    rw [Matrix.conjTranspose_sub]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have hleft : opNorm ((Wᴴ * A) * (W - J)) ≤ opNorm A * opNorm (W - J) :=
    (operatorNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((operatorNorm_mul_le _ _).trans (mul_le_of_le_one_left (operatorNorm_nonneg _) hW'))
      (operatorNorm_nonneg _))
  have hright : opNorm (((W - J)ᴴ * A) * J) ≤ opNorm A * opNorm (W - J) := by
    refine (operatorNorm_mul_le _ _).trans ((mul_le_of_le_one_right (operatorNorm_nonneg _) hJ').trans ?_)
    calc
      _ ≤ opNorm (W - J)ᴴ * opNorm A := operatorNorm_mul_le _ _
      _ = _ := by rw [hnorm, mul_comm]
  rw [hsplit]
  exact (operatorNorm_add_le _ _).trans ((add_le_add hleft hright).trans_eq (by ring))

/-- The change of a lifted observable is controlled only by changes on its support. -/
theorem liftSiteSupport_compression_sub_norm_le (p : σ → Prop) [DecidablePred p]
    (A : Matrix (∀ j : {i // p i}, ι j) (∀ j : {i // p i}, ι j) ℂ)
    (W J : ∀ j, Matrix (ι j) (κ j) ℂ)
    (hW : ∀ j, (W j)ᴴ * W j = 1) (hJ : ∀ j, (J j)ᴴ * J j = 1) :
    opNorm (matrixPullback (siteTensor W) (liftSiteSupport p A) -
        matrixPullback (siteTensor J) (liftSiteSupport p A)) ≤
      2 * opNorm A * ∑ j : {i // p i}, opNorm (W j - J j) := by
  let W' := siteTensor (fun j : {i // p i} => W j)
  let J' := siteTensor (fun j : {i // p i} => J j)
  have hW' : W'ᴴ * W' = 1 := siteTensor_isometry _ (fun j => hW j)
  have hJ' : J'ᴴ * J' = 1 := siteTensor_isometry _ (fun j => hJ j)
  rw [liftSiteSupport_compression p A W hW, liftSiteSupport_compression p A J hJ]
  change opNorm (liftSiteSupport p (matrixPullback W' A) - liftSiteSupport p (matrixPullback J' A)) ≤ _
  have hsub : liftSiteSupport p (matrixPullback W' A) - liftSiteSupport p (matrixPullback J' A) =
      liftSiteSupport p (matrixPullback W' A - matrixPullback J' A) := by
    ext x y
    simp only [Matrix.sub_apply, liftSiteSupport_apply]
    split_ifs <;> simp
  rw [hsub]
  exact (liftSiteSupport_norm_le _ _).trans ((matrixPullback_sub_norm_le _ _ hW' hJ' A).trans
    (mul_le_mul_of_nonneg_left (siteTensor_sub_norm_le _ _ (fun j => hW j) (fun j => hJ j))
      (mul_nonneg (by norm_num) (operatorNorm_nonneg _))))

end
end QMA1D

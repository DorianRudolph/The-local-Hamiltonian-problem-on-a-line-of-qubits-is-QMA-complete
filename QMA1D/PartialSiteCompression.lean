import QMA1D.SiteProductGap
import QMA1D.SiteProductSupport

/-! The two product isometries used to compress complementary sets of sites. -/

namespace QMA1D

open Matrix

noncomputable section

universe u

/-- The first compression leaves a physical index on the unselected sites. -/
abbrev partialSiteIndex (ι κ : Type u) : Bool → Type u
  | false => ι
  | true => κ

instance {ι κ : Type u} [Fintype ι] [Fintype κ] (b : Bool) :
    Fintype (partialSiteIndex ι κ b) := by cases b <;> assumption

instance {ι κ : Type u} [DecidableEq ι] [DecidableEq κ] (b : Bool) :
    DecidableEq (partialSiteIndex ι κ b) := by cases b <;> assumption

instance {ι κ : Type u} [Nonempty ι] [Nonempty κ] (b : Bool) :
    Nonempty (partialSiteIndex ι κ b) := by cases b <;> assumption

def partialSiteFirst {ι κ : Type u} [DecidableEq ι] (W : Matrix ι κ ℂ) (b : Bool) :
    Matrix ι (partialSiteIndex ι κ b) ℂ := by
  cases b
  · exact (1 : Matrix ι ι ℂ)
  · exact W

def partialSiteSecond {ι κ : Type u} [DecidableEq κ] (W : Matrix ι κ ℂ) (b : Bool) :
    Matrix (partialSiteIndex ι κ b) κ ℂ := by
  cases b
  · exact W
  · exact (1 : Matrix κ κ ℂ)

theorem partialSiteFirst_isometry {ι κ : Type u} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (W : Matrix ι κ ℂ) (hW : Wᴴ * W = 1) (b : Bool) :
    (partialSiteFirst W b)ᴴ * partialSiteFirst W b = 1 := by
  cases b
  · change (1 : Matrix ι ι ℂ)ᴴ * 1 = 1
    rw [Matrix.conjTranspose_one, Matrix.one_mul]
  · exact hW

theorem partialSiteSecond_isometry {ι κ : Type u} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (W : Matrix ι κ ℂ) (hW : Wᴴ * W = 1) (b : Bool) :
    (partialSiteSecond W b)ᴴ * partialSiteSecond W b = 1 := by
  cases b
  · exact hW
  · change (1 : Matrix κ κ ℂ)ᴴ * 1 = 1
    rw [Matrix.conjTranspose_one, Matrix.one_mul]

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {ι κ : σ → Type u}
  [∀ j, Fintype (ι j)] [∀ j, Fintype (κ j)] [∀ j, DecidableEq (ι j)] [∀ j, DecidableEq (κ j)]

theorem partialSiteTensors_mul (W : ∀ j, Matrix (ι j) (κ j) ℂ) (selected : σ → Bool) :
    siteTensor (fun j => partialSiteFirst (W j) (selected j)) *
      siteTensor (fun j => partialSiteSecond (W j) (selected j)) = siteTensor W := by
  rw [siteTensor_mul]
  congr 1
  funext j
  cases h : selected j
  · change (1 : Matrix (ι j) (ι j) ℂ) * W j = W j
    exact Matrix.one_mul _
  · change W j * (1 : Matrix (κ j) (κ j) ℂ) = W j
    exact Matrix.mul_one _

omit [∀ j, DecidableEq (κ j)] in
theorem partialSiteTensor_projector (W : ∀ j, Matrix (ι j) (κ j) ℂ) (selected : σ → Bool) :
    let U := siteTensor (fun j => partialSiteFirst (W j) (selected j))
    U * Uᴴ = selectedSiteProjector (Finset.univ.filter (fun j => selected j = true))
      (fun j => W j * (W j)ᴴ) := by
  dsimp only
  rw [siteTensor_conjTranspose, siteTensor_mul, selectedSiteProjector]
  congr 1
  funext j
  cases h : selected j <;> simp [h, partialSiteFirst, Matrix.conjTranspose_one]

omit [∀ j, Fintype (κ j)] [∀ j, DecidableEq (ι j)] [∀ j, DecidableEq (κ j)] in
theorem matrixPullback_siteTensor (W : ∀ j, Matrix (ι j) (κ j) ℂ)
    (A : ∀ j, Matrix (ι j) (ι j) ℂ) :
    matrixPullback (siteTensor W) (siteTensor A) =
      siteTensor (fun j => matrixPullback (W j) (A j)) := by
  change (siteTensor W)ᴴ * siteTensor A * siteTensor W = _
  rw [siteTensor_conjTranspose, siteTensor_mul, siteTensor_mul]
  rfl

omit [∀ j, Fintype (κ j)] in
theorem matrixPullback_liftSite (W : ∀ j, Matrix (ι j) (κ j) ℂ)
    (hW : ∀ j, (W j)ᴴ * W j = 1) (j : σ) (A : Matrix (ι j) (ι j) ℂ) :
    matrixPullback (siteTensor W) (liftSite j A) = liftSite j (matrixPullback (W j) A) := by
  simp only [liftSite, matrixPullback_siteTensor]
  congr 1
  funext i
  by_cases hi : i = j
  · subst i
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hi, Function.update_of_ne hi]
    change (W i)ᴴ * (1 : Matrix (ι i) (ι i) ℂ) * W i = 1
    rw [Matrix.mul_one, hW]

private theorem liftSite_intertwine (W : ∀ j, Matrix (ι j) (κ j) ℂ)
    (j : σ) (A : Matrix (ι j) (ι j) ℂ) (B : Matrix (κ j) (κ j) ℂ)
    (h : A * W j = W j * B) : liftSite j A * siteTensor W = siteTensor W * liftSite j B := by
  simp only [liftSite, siteTensor_mul]
  congr 1
  funext i
  by_cases hi : i = j
  · subst i
    rw [Function.update_self, Function.update_self, h]
  · rw [Function.update_of_ne hi, Function.update_of_ne hi, Matrix.one_mul, Matrix.mul_one]

private theorem partialSiteFirst_intertwine_false {α β : Type u} [Fintype α] [Fintype β]
    [DecidableEq α] (W : Matrix α β ℂ) (L : Matrix α α ℂ) (b : Bool) (hb : b = false) :
    L * partialSiteFirst W b = partialSiteFirst W b * matrixPullback (partialSiteFirst W b) L := by
  subst b
  change L * (1 : Matrix α α ℂ) = 1 * ((1 : Matrix α α ℂ)ᴴ * L * 1)
  rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_mul]

/-- A penalty on the complementary sites preserves the image of the first compression. -/
theorem partialSiteTensor_complement_offdiag (W : ∀ j, Matrix (ι j) (κ j) ℂ)
    (hW : ∀ j, (W j)ᴴ * W j = 1) (selected : σ → Bool)
    (s : Finset σ) (L : ∀ j, Matrix (ι j) (ι j) ℂ)
    (hs : ∀ j ∈ s, selected j = false) :
    let U := siteTensor (fun j => partialSiteFirst (W j) (selected j))
    (1 - U * Uᴴ) * ((∑ j ∈ s, liftSite j (L j)) * U) = 0 := by
  let F := fun j => partialSiteFirst (W j) (selected j)
  let U := siteTensor F
  let H := ∑ j ∈ s, liftSite j (L j)
  have hF (j : σ) : (F j)ᴴ * F j = 1 := partialSiteFirst_isometry _ (hW j) _
  have hU : Uᴴ * U = 1 := siteTensor_isometry _ hF
  have hpres : H * U = U * matrixPullback U H := by
    dsimp only [H, U]
    rw [Matrix.sum_mul, map_sum, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [matrixPullback_liftSite F hF]
    apply liftSite_intertwine
    exact partialSiteFirst_intertwine_false (W j) (L j) (selected j) (hs j hj)
  change (1 - U * Uᴴ) * (H * U) = 0
  rw [hpres, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc U Uᴴ U, hU,
    Matrix.mul_one, sub_self, Matrix.zero_mul]

private theorem partialSite_pullback_projector {α β : Type u} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (W : Matrix α β ℂ) (hW : Wᴴ * W = 1) (b : Bool) :
    matrixPullback (partialSiteFirst W b) (if b = false then W * Wᴴ else 1) =
      partialSiteSecond W b * (partialSiteSecond W b)ᴴ := by
  cases b
  · simp only [ite_true, partialSiteFirst, partialSiteSecond]
    change (1 : Matrix α α ℂ)ᴴ * (W * Wᴴ) * 1 = W * Wᴴ
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  · simp only [ite_eq_right (show (true : Bool) ≠ false by decide), partialSiteFirst, partialSiteSecond]
    change Wᴴ * (1 : Matrix α α ℂ) * W = (1 : Matrix β β ℂ) * (1 : Matrix β β ℂ)ᴴ
    rw [Matrix.mul_one, hW, Matrix.conjTranspose_one, Matrix.one_mul]

/-- Compressing the complementary code projector gives the projector of the second isometry. -/
theorem partialSiteTensor_compress_complement_projector
    (W : ∀ j, Matrix (ι j) (κ j) ℂ) (hW : ∀ j, (W j)ᴴ * W j = 1) (selected : σ → Bool) :
    let U := siteTensor (fun j => partialSiteFirst (W j) (selected j))
    let Z := siteTensor (fun j => partialSiteSecond (W j) (selected j))
    matrixPullback U (selectedSiteProjector (Finset.univ.filter (fun j => selected j = false))
      (fun j => W j * (W j)ᴴ)) = Z * Zᴴ := by
  dsimp only
  rw [selectedSiteProjector, matrixPullback_siteTensor, siteTensor_conjTranspose, siteTensor_mul]
  congr 1
  funext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact partialSite_pullback_projector _ (hW j) (selected j)

theorem matrixPullback_matLe {α β : Type*} [Fintype α] [Fintype β]
    (U : Matrix α β ℂ) {A B : Matrix α α ℂ} (h : matLe A B) :
    matLe (matrixPullback U A) (matrixPullback U B) := by
  intro v
  have hr (M : Matrix α α ℂ) :
      rayleigh (matrixPullback U M) v = rayleigh M (U.mulVec v) := by
    change (innerVec v ((Uᴴ * M * U).mulVec v)).re = _
    rw [← Matrix.mulVec_mulVec v (Uᴴ * M) U, ← Matrix.mulVec_mulVec,
      ← innerVec_mulVec_conjTranspose]
    rfl
  rw [hr, hr]
  exact h _

/-- The complementary gap transfers through the first compression with the same constant. -/
theorem partialSiteTensor_complement_gap (W : ∀ j, Matrix (ι j) (κ j) ℂ)
    (hW : ∀ j, (W j)ᴴ * W j = 1) (selected : σ → Bool)
    (L : Matrix (∀ j, ι j) (∀ j, ι j) ℂ) (γ : ℝ)
    (hGap : matLe ((γ : ℂ) • (1 - selectedSiteProjector
      (Finset.univ.filter (fun j => selected j = false)) (fun j => W j * (W j)ᴴ))) L) :
    let U := siteTensor (fun j => partialSiteFirst (W j) (selected j))
    let Z := siteTensor (fun j => partialSiteSecond (W j) (selected j))
    matLe ((γ : ℂ) • (1 - Z * Zᴴ)) (matrixPullback U L) := by
  let U := siteTensor (fun j => partialSiteFirst (W j) (selected j))
  have hOne : matrixPullback U 1 = 1 := by
    change Uᴴ * (1 : Matrix (∀ j, ι j) (∀ j, ι j) ℂ) * U = 1
    rw [Matrix.mul_one]
    exact siteTensor_isometry _ (fun j => partialSiteFirst_isometry _ (hW j) _)
  have h := matrixPullback_matLe U hGap
  rw [map_smul, map_sub, hOne] at h
  rwa [partialSiteTensor_compress_complement_projector W hW selected] at h

end
end QMA1D

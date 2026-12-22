import QMA1D.SiteProduct

/-! Gap and kernel identities for sums of penalties on disjoint site factors. -/

namespace QMA1D

open Matrix
open scoped ComplexOrder

noncomputable section

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {ι : σ → Type*}
  [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]

/-- Tensor the selected local projectors with identity on the unselected sites. -/
def selectedSiteProjector (s : Finset σ) (P : ∀ j, Matrix (ι j) (ι j) ℂ) :
    Matrix (∀ j, ι j) (∀ j, ι j) ℂ :=
  siteTensor (fun j => if j ∈ s then P j else 1)

omit [∀ j, Fintype (ι j)] in
theorem selectedSiteProjector_empty (P : ∀ j, Matrix (ι j) (ι j) ℂ) :
    selectedSiteProjector ∅ P = 1 := by
  simp only [selectedSiteProjector, Finset.notMem_empty, ite_false, siteTensor_one]

omit [∀ j, Fintype (ι j)] in
theorem selectedSiteProjector_singleton (j : σ) (P : ∀ i, Matrix (ι i) (ι i) ℂ) :
    selectedSiteProjector {j} P = liftSite j (P j) := by
  unfold selectedSiteProjector liftSite
  congr 1
  funext i
  by_cases h : i = j
  · subst i
    rw [Function.update_self, ite_eq_left (Finset.mem_singleton_self j)]
  · rw [Function.update_of_ne h, ite_eq_right (by simpa only [Finset.mem_singleton] using h)]

omit [∀ j, Fintype (ι j)] in
theorem selectedSiteProjector_isHermitian (s : Finset σ) (P : ∀ j, Matrix (ι j) (ι j) ℂ)
    (hP : ∀ j, (P j).IsHermitian) : (selectedSiteProjector s P).IsHermitian := by
  unfold Matrix.IsHermitian selectedSiteProjector
  rw [siteTensor_conjTranspose]
  congr 1
  funext j
  by_cases h : j ∈ s <;> simp [h, (hP j).eq]

theorem selectedSiteProjector_mul (s t : Finset σ) (P : ∀ j, Matrix (ι j) (ι j) ℂ)
    (hP : ∀ j, P j * P j = P j) :
    selectedSiteProjector s P * selectedSiteProjector t P = selectedSiteProjector (s ∪ t) P := by
  simp only [selectedSiteProjector, siteTensor_mul]
  congr 1
  funext j
  by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;> simp [hs, ht, hP]

theorem projector_complement_posSemidef {α : Type*} [Fintype α] [DecidableEq α]
    (P : Matrix α α ℂ) (hH : P.IsHermitian) (hP : P * P = P) :
    (1 - P).PosSemidef := by
  have h : (1 - P)ᴴ * (1 - P) = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH.eq, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP, sub_self, sub_zero]
  rw [← h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private theorem selectedSiteProjector_deficit (s : Finset σ)
    (P : ∀ j, Matrix (ι j) (ι j) ℂ) (hH : ∀ j, (P j).IsHermitian)
    (hP : ∀ j, P j * P j = P j) :
    ((∑ j ∈ s, (1 - liftSite j (P j))) - (1 - selectedSiteProjector s P)).PosSemidef := by
  induction s using Finset.induction_on with
  | empty => simp [selectedSiteProjector_empty, Matrix.PosSemidef.zero]
  | @insert j s hj ih =>
    let X := selectedSiteProjector {j} P
    let Y := selectedSiteProjector s P
    have hXH : X.IsHermitian := selectedSiteProjector_isHermitian _ P hH
    have hYH : Y.IsHermitian := selectedSiteProjector_isHermitian _ P hH
    have hXX : X * X = X := by
      dsimp only [X]
      rw [selectedSiteProjector_mul _ _ P hP, Finset.union_self]
    have hYY : Y * Y = Y := by
      dsimp only [Y]
      rw [selectedSiteProjector_mul _ _ P hP, Finset.union_self]
    have hXY : X * Y = selectedSiteProjector (insert j s) P := by
      dsimp only [X, Y]
      rw [selectedSiteProjector_mul _ _ P hP, Finset.singleton_union]
    have hComm : X * Y = Y * X := by
      dsimp only [X, Y]
      rw [selectedSiteProjector_mul _ _ P hP, selectedSiteProjector_mul _ _ P hP, Finset.union_comm]
    have hSquares : (1 - Y)ᴴ * (1 - X) * (1 - Y) = (1 - X) * (1 - Y) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hYH.eq]
      have hYXY : (Y * X) * Y = X * Y := by rw [← hComm, Matrix.mul_assoc, hYY]
      noncomm_ring [hComm, hYY, hYXY]
    have hCross : ((1 - X) * (1 - Y)).PosSemidef := by
      rw [← hSquares]
      exact (projector_complement_posSemidef _ hXH hXX).conjTranspose_mul_mul_same (1 - Y)
    rw [Finset.sum_insert hj, ← selectedSiteProjector_singleton, ← hXY]
    change ((1 - X) + (∑ i ∈ s, (1 - liftSite i (P i))) - (1 - X * Y)).PosSemidef
    convert ih.add hCross using 1
    noncomm_ring

/-- Loewner comparison for a sum of penalties on a selected set of sites. -/
theorem sitePenalty_gap_posSemidef (s : Finset σ) (L P : ∀ j, Matrix (ι j) (ι j) ℂ)
    {γ : ℝ} (hγ : 0 ≤ γ) (hH : ∀ j, (P j).IsHermitian) (hP : ∀ j, P j * P j = P j)
    (hL : ∀ j ∈ s, (L j - (γ : ℂ) • (1 - P j)).PosSemidef) :
    ((∑ j ∈ s, liftSite j (L j)) - (γ : ℂ) • (1 - selectedSiteProjector s P)).PosSemidef := by
  have hsum : (∑ j ∈ s, liftSite j (L j - (γ : ℂ) • (1 - P j))).PosSemidef :=
    Matrix.posSemidef_sum s fun j hj => liftSite_posSemidef j (hL j hj)
  simp only [liftSite_sub, liftSite_smul, liftSite_one] at hsum
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum] at hsum
  have hgap := (selectedSiteProjector_deficit s P hH hP).smul hγ
  change (((γ : ℂ) • _) : Matrix (∀ j, ι j) (∀ j, ι j) ℂ).PosSemidef at hgap
  rw [smul_sub] at hgap
  convert hsum.add hgap using 1
  abel

/-- The sum annihilates the simultaneous selected-site code. -/
theorem sitePenalty_mul_selectedSiteProjector (s : Finset σ)
    (L P : ∀ j, Matrix (ι j) (ι j) ℂ) (hL : ∀ j ∈ s, L j * P j = 0) :
    (∑ j ∈ s, liftSite j (L j)) * selectedSiteProjector s P = 0 := by
  rw [Matrix.sum_mul]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [liftSite, selectedSiteProjector, siteTensor_mul]
  ext x y
  rw [siteTensor_apply, Matrix.zero_apply]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rw [Function.update_self, ite_eq_left hj, hL j hj, Matrix.zero_apply]

theorem matLe_of_posSemidef_sub {α : Type*} [Fintype α] {A B : Matrix α α ℂ}
    (h : (B - A).PosSemidef) : matLe A B := by
  intro v
  have h₀ : 0 ≤ rayleigh (B - A) v :=
    (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg v)).1
  rwa [rayleigh_sub, sub_nonneg] at h₀

/-- All selected penalties retain the same gap above the product of their local codes. -/
theorem sitePenalty_gap (s : Finset σ) (L P : ∀ j, Matrix (ι j) (ι j) ℂ)
    {γ : ℝ} (hγ : 0 ≤ γ) (hH : ∀ j, (P j).IsHermitian) (hP : ∀ j, P j * P j = P j)
    (hL : ∀ j ∈ s, (L j - (γ : ℂ) • (1 - P j)).PosSemidef) :
    matLe ((γ : ℂ) • (1 - selectedSiteProjector s P)) (∑ j ∈ s, liftSite j (L j)) :=
  matLe_of_posSemidef_sub (sitePenalty_gap_posSemidef s L P hγ hH hP hL)

/-- A positive gap above a projector and annihilation identify the kernel with its range. -/
theorem kernel_eq_range_of_projector_gap {α : Type*} [Fintype α] [DecidableEq α]
    {H R : Matrix α α ℂ} {γ : ℝ} (hγ : 0 < γ)
    (hRH : R.IsHermitian) (hRR : R * R = R)
    (hGap : matLe ((γ : ℂ) • (1 - R)) H) (hZero : H * R = 0) :
    LinearMap.ker H.mulVecLin = LinearMap.range R.mulVecLin := by
  let Q : Matrix α α ℂ := 1 - R
  have hQsq : Qᴴ * Q = Q := by
    change (1 - R)ᴴ * (1 - R) = 1 - R
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hRH.eq, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hRR, sub_self, sub_zero]
  have hRayleigh (v : α → ℂ) : rayleigh Q v = vecNormSq (Q.mulVec v) := by
    unfold rayleigh vecNormSq
    rw [innerVec_mulVec_conjTranspose, Matrix.mulVec_mulVec, hQsq]
  ext v
  change H.mulVec v = 0 ↔ ∃ w, R.mulVec w = v
  constructor
  · intro hv
    have h := hGap v
    change rayleigh ((γ : ℂ) • Q) v ≤ rayleigh H v at h
    rw [rayleigh_real_smul, hRayleigh, show rayleigh H v = 0 by simp [rayleigh, hv, innerVec]] at h
    have hz : Q.mulVec v = 0 :=
      vecNormSq_eq_zero (le_antisymm (nonpos_of_mul_nonpos_right h hγ) (vecNormSq_nonneg _))
    change (1 - R).mulVec v = 0 at hz
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hz
    exact ⟨v, (sub_eq_zero.mp hz).symm⟩
  · rintro ⟨w, rfl⟩
    rw [Matrix.mulVec_mulVec, hZero, Matrix.zero_mulVec]

/-- A positive gap and annihilation identify the kernel of the sum with the selected code. -/
theorem sitePenalty_kernel (s : Finset σ) (L P : ∀ j, Matrix (ι j) (ι j) ℂ)
    {γ : ℝ} (hγ : 0 < γ) (hH : ∀ j, (P j).IsHermitian) (hP : ∀ j, P j * P j = P j)
    (hL : ∀ j ∈ s, (L j - (γ : ℂ) • (1 - P j)).PosSemidef)
    (hZero : ∀ j ∈ s, L j * P j = 0) :
    LinearMap.ker (∑ j ∈ s, liftSite j (L j)).mulVecLin =
      LinearMap.range (selectedSiteProjector s P).mulVecLin := by
  refine kernel_eq_range_of_projector_gap hγ (selectedSiteProjector_isHermitian _ _ hH) ?_
    (sitePenalty_gap s L P hγ.le hH hP hL) (sitePenalty_mul_selectedSiteProjector s L P hZero)
  rw [selectedSiteProjector_mul _ _ P hP, Finset.union_self]

end
end QMA1D

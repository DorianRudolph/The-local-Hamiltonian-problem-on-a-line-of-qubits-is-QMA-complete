import QMA1D.SiteProductGap
import QMA1D.SiteBondTable
import QMA1D.SitePhysical

/-! The selected-site gap for the actual endpoint and interior AI-12 site codes. -/

namespace QMA1D

open Matrix
open scoped ComplexOrder

noncomputable section

private theorem isometry_projector_idempotent {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (W : Matrix α β ℂ) (hW : Wᴴ * W = 1) :
    (W * Wᴴ) * (W * Wᴴ) = W * Wᴴ := by
  calc
    (W * Wᴴ) * (W * Wᴴ) = (W * (Wᴴ * W)) * Wᴴ := by simp only [Matrix.mul_assoc]
    _ = W * Wᴴ := by rw [hW, Matrix.mul_one]

private theorem gap_posSemidef_of_orthogonal {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (W : Matrix α β ℂ) (hW : Wᴴ * W = 1)
    (L : Matrix α α ℂ) (hL : L.IsHermitian) (hKer : L * W = 0) (γ : ℝ)
    (hgap : ∀ ψ, Wᴴ.mulVec ψ = 0 → γ * vecNormSq ψ ≤ rayleigh L ψ) :
    (L - (γ : ℂ) • (1 - W * Wᴴ)).PosSemidef := by
  let Q : Matrix α α ℂ := 1 - W * Wᴴ
  have hQ : Q.IsHermitian := by simp [Q, Matrix.IsHermitian, Matrix.conjTranspose_mul]
  have hQQ : Q * Q = Q := by
    change (1 - W * Wᴴ) * (1 - W * Wᴴ) = 1 - W * Wᴴ
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      isometry_projector_idempotent W hW, sub_self, sub_zero]
  have hWQ : Wᴴ * Q = 0 := by
    rw [show Q = 1 - W * Wᴴ from rfl, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc, hW, Matrix.one_mul, sub_self]
  have hLQ : L * Q = L := by
    rw [show Q = 1 - W * Wᴴ from rfl, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc, hKer, Matrix.zero_mul, sub_zero]
  have hQL : Qᴴ * L = L := by
    simpa only [Matrix.conjTranspose_mul, hL.eq] using congrArg Matrix.conjTranspose hLQ
  have hEnergy (ψ : α → ℂ) : rayleigh L (Q.mulVec ψ) = rayleigh L ψ := by
    unfold rayleigh
    rw [innerVec_mulVec_conjTranspose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQL, hLQ]
  have hNorm (ψ : α → ℂ) : vecNormSq (Q.mulVec ψ) = rayleigh Q ψ := by
    unfold rayleigh vecNormSq
    rw [innerVec_mulVec_conjTranspose, Matrix.mulVec_mulVec, hQ.eq, hQQ]
  have hH : (L - (γ : ℂ) • Q).IsHermitian := hL.sub (hQ.smul (Complex.conj_ofReal γ))
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH
  intro ψ
  apply Complex.nonneg_iff.mpr
  refine ⟨?_, (Complex.conj_eq_iff_im.mp (hH.star_dotProduct_mulVec_comm ψ ψ)).symm⟩
  change 0 ≤ rayleigh (L - (γ : ℂ) • Q) ψ
  rw [rayleigh_sub, sub_nonneg, rayleigh_real_smul, ← hNorm, ← hEnergy]
  exact hgap _ (by rw [Matrix.mulVec_mulVec, hWQ, Matrix.zero_mulVec])

namespace SitePort

/-- The retained-row comparison matrix for a port's site geometry. -/
def comparison : (p : SitePort) → ℂ → Matrix p.Index p.Index ℂ
  | .single, t => siteComparisonOne (m := 63) auxSiteLadder t contactA
  | .first, t => siteComparisonTwo (m := 63) auxSiteLadder t contactA
  | .second, t => siteComparisonTwo (m := 63) auxSiteLadder t contactA

/-- Orthogonal projection onto the normalized recurrence code. -/
def recurrenceProjector (p : SitePort) (t : ℂ) : Matrix p.Index p.Index ℂ :=
  p.encoding t * (p.encoding t)ᴴ

theorem recurrenceProjector_isHermitian (p : SitePort) (t : ℂ) :
    (p.recurrenceProjector t).IsHermitian := by
  simp [recurrenceProjector, Matrix.IsHermitian, Matrix.conjTranspose_mul]

theorem recurrenceProjector_idempotent (p : SitePort) (t : ℂ) :
    p.recurrenceProjector t * p.recurrenceProjector t = p.recurrenceProjector t :=
  isometry_projector_idempotent _ (p.encoding_isometry t)

attribute [local irreducible] auxSiteLadder contactA siteRowsOne siteRowsTwo

set_option maxRecDepth 4096 in
theorem comparison_isHermitian (p : SitePort) (t : ℂ) : (p.comparison t).IsHermitian := by
  cases p <;> simp only [comparison, siteComparisonOne, siteComparisonTwo] <;>
    exact Matrix.isHermitian_conjTranspose_mul_self _

private theorem mul_eq_zero_of_kernel_range {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (L : Matrix α α ℂ) (W : Matrix α β ℂ)
    (h : LinearMap.ker L.mulVecLin = LinearMap.range W.mulVecLin) : L * W = 0 := by
  ext i j
  have hx : W.mulVec (Pi.single j 1) ∈ LinearMap.range W.mulVecLin := ⟨Pi.single j 1, rfl⟩
  rw [← h] at hx
  have hzero : (L * W).mulVec (Pi.single j 1) = 0 := by
    rw [← Matrix.mulVec_mulVec]
    exact LinearMap.mem_ker.mp hx
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply, Matrix.zero_apply] using
    congrFun hzero i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem comparison_mul_encoding (p : SitePort) (t : ℝ) : p.comparison t * p.encoding t = 0 := by
  apply mul_eq_zero_of_kernel_range
  cases p <;> simp only [comparison, encoding]
  · exact (auxSite_one_kernel_isometry t).2
  · exact (auxSite_two_kernel_isometry t).2
  · exact (auxSite_two_kernel_isometry t).2

theorem comparison_mul_projector (p : SitePort) (t : ℝ) :
    p.comparison t * p.recurrenceProjector t = 0 := by
  rw [recurrenceProjector, ← Matrix.mul_assoc, comparison_mul_encoding, Matrix.zero_mul]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem comparison_uniform_gap :
    ∃ (γ t₀ : ℝ), 0 < γ ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ (p : SitePort) (t : ℝ),
      0 ≤ t → t ≤ t₀ → (p.comparison t - (γ : ℂ) • (1 - p.recurrenceProjector t)).PosSemidef := by
  obtain ⟨γ, t₀, hγ, ht₀, ht₁, hgap⟩ := auxSite_uniform_gap
  refine ⟨γ, t₀, hγ, ht₀, ht₁, fun p t ht ht' => ?_⟩
  apply gap_posSemidef_of_orthogonal _ (p.encoding_isometry t) _ (p.comparison_isHermitian t)
    (p.comparison_mul_encoding t)
  cases p <;> simp only [comparison, encoding]
  · exact (hgap t ht ht').1
  · exact (hgap t ht ht').2
  · exact (hgap t ht ht').2

end SitePort

/-- The actual AI-12 comparison penalties have a common gap on every selected set of sites. -/
theorem auxSite_selected_chain_gap :
    ∃ (γ t₀ : ℝ), 0 < γ ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧
      ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (p : σ → SitePort) (t : σ → ℝ)
        (s : Finset σ), (∀ j ∈ s, 0 ≤ t j ∧ t j ≤ t₀) →
        let L := fun j => (p j).comparison (t j)
        let P := fun j => (p j).recurrenceProjector (t j)
        let H := ∑ j ∈ s, liftSite j (L j)
        matLe ((γ : ℂ) • (1 - selectedSiteProjector s P)) H ∧
          H * selectedSiteProjector s P = 0 ∧
          LinearMap.ker H.mulVecLin = LinearMap.range (selectedSiteProjector s P).mulVecLin := by
  obtain ⟨γ, t₀, hγ, ht₀, ht₁, hgap⟩ := SitePort.comparison_uniform_gap
  refine ⟨γ, t₀, hγ, ht₀, ht₁, fun {σ} _ _ p t s ht => ?_⟩
  have localHermitian j := (p j).recurrenceProjector_isHermitian (t j)
  have localIdempotent j := (p j).recurrenceProjector_idempotent (t j)
  have localGap j (hj : j ∈ s) := hgap (p j) (t j) (ht j hj).1 (ht j hj).2
  have localZero j (_ : j ∈ s) := (p j).comparison_mul_projector (t j)
  exact ⟨sitePenalty_gap s _ _ hγ.le localHermitian localIdempotent localGap,
    sitePenalty_mul_selectedSiteProjector s _ _ localZero,
    sitePenalty_kernel s _ _ hγ localHermitian localIdempotent localGap localZero⟩

end
end QMA1D

import QMA1D.SiteGap
import QMA1D.Step2_AuxAndSite

/-! Identification of the site comparison with the physical auxiliary ladder. -/

namespace QMA1D

open Matrix

noncomputable section

private abbrev nearAux : Fin 63 := 0

/-- Ladder coefficients of the paper's 63-qubit auxiliary, at its data end. -/
def auxSiteLadder (r : ℕ) : ℂ :=
  (Real.sqrt (auxWeights nearAux) * elemSymmOff auxWeights nearAux r /
    (Real.sqrt (elemSymm 63 auxWeights r) * Real.sqrt (elemSymm 63 auxWeights (r + 1))) : ℝ)

theorem auxSiteLadder_ne_zero {r : ℕ} (hr : r < 63) : auxSiteLadder r ≠ 0 := by
  have hoff : 0 < elemSymmOff auxWeights nearAux r := by
    unfold elemSymmOff
    apply Finset.sum_pos (fun s _ => Finset.prod_pos fun i _ => auxWeights_pos i)
    apply Finset.powersetCard_nonempty.mpr
    have hcard : (Finset.univ.erase nearAux).card = 62 := by simp
    omega
  have he : 0 < elemSymm 63 auxWeights r := elemSymm_pos auxWeights_pos ⟨r, by omega⟩
  have hen : 0 < elemSymm 63 auxWeights (r + 1) := elemSymm_pos auxWeights_pos ⟨r + 1, by omega⟩
  exact Complex.ofReal_ne_zero.mpr (div_pos (mul_pos (Real.sqrt_pos.mpr (auxWeights_pos nearAux)) hoff)
    (mul_pos (Real.sqrt_pos.mpr he) (Real.sqrt_pos.mpr hen))).ne'

theorem auxSiteLadder_eq_physical :
    centralOccupationLadder 63 auxSiteLadder = auxLadderF auxWeights auxWeights_pos nearAux := by
  ext i j
  rw [auxLadderF_entry]
  change (if j.val = i.val + 1 then auxSiteLadder i.val else 0) = _
  by_cases h : j.val = i.val + 1
  · simp only [auxSiteLadder, h]
  · simp only [ite_eq_right h]

attribute [local irreducible] auxSiteLadder contactA

private theorem site_gap_constants {κ : Type*} [Fintype κ] {m : ℕ} (hm : 0 < m)
    (f : ℕ → ℂ) (A : Matrix κ κ ℂ) (hf : ∀ r < m, f r ≠ 0) :
    ∃ (g t₀ : ℝ), 0 < g ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧
      (∀ r < m, g ≤ Complex.normSq (f r)) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ t₀ → Complex.normSq (t : ℂ) * opNorm A ^ 2 ≤ g / 24 := by
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let c : Fin m → ℝ := fun r => Complex.normSq (f r)
  let S := Finset.univ.image c
  have hS : S.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
  let g := S.min' hS
  have hg : 0 < g := by
    obtain ⟨r, _, h⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
    rw [show g = c r from h.symm]
    exact Complex.normSq_pos.mpr (hf r r.isLt)
  let denom := 24 * (1 + opNorm A ^ 2)
  have hdenom : 0 < denom := by
    exact mul_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))
  let t₀ := min 1 (Real.sqrt (g / denom))
  have ht₀ : 0 < t₀ := lt_min zero_lt_one (Real.sqrt_pos.mpr (div_pos hg hdenom))
  refine ⟨g, t₀, hg, ht₀, min_le_left _ _, ?_, ?_⟩
  · intro r hr
    exact Finset.min'_le S (c ⟨r, hr⟩) (Finset.mem_image_of_mem c (Finset.mem_univ _))
  · intro t h₀ ht
    have ht' : t ≤ Real.sqrt (g / denom) := ht.trans (min_le_right _ _)
    have hs := (sq_le_sq₀ h₀ (Real.sqrt_nonneg _)).mpr ht'
    rw [Real.sq_sqrt (div_nonneg hg.le hdenom.le)] at hs
    have hb := (le_div_iff₀ hdenom).mp hs
    rw [Complex.normSq_ofReal, ← pow_two]
    dsimp only [denom] at hb
    nlinarith [sq_nonneg t]

/-- A single positive gap and a common drive threshold for both site geometries of AI-12. -/
theorem auxSite_uniform_gap :
    ∃ (γ t₀ : ℝ), 0 < γ ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      (∀ ψ : Fin 64 × Fin 8 → ℂ,
        (siteNormalizedTransfer (siteTransferOne auxSiteLadder (t : ℂ) contactA))ᴴ.mulVec ψ = 0 →
        γ * vecNormSq ψ ≤ rayleigh (siteComparisonOne auxSiteLadder (t : ℂ) contactA) ψ) ∧
      (∀ ψ : Fin 64 × (Fin 64 × Fin 8) → ℂ,
        (siteNormalizedTransfer (siteTransferTwo auxSiteLadder (t : ℂ) contactA))ᴴ.mulVec ψ = 0 →
        γ * vecNormSq ψ ≤ rayleigh (siteComparisonTwo auxSiteLadder (t : ℂ) contactA) ψ) := by
  obtain ⟨g, t₀, hg, ht₀, ht₁, hf, ht⟩ :=
    site_gap_constants (m := 63) (by decide) auxSiteLadder contactA (fun _ => auxSiteLadder_ne_zero)
  refine ⟨g / 2, t₀, by positivity, ht₀, ht₁, fun t h₀ hsmall => ?_⟩
  exact ⟨siteComparisonOne_gap auxSiteLadder t contactA hg hf (ht t h₀ hsmall),
    siteComparisonTwo_gap auxSiteLadder t contactA hg hf (ht t h₀ hsmall)⟩

theorem auxSite_one_kernel_isometry (t : ℝ) :
    let W := siteNormalizedTransfer (siteTransferOne (m := 63) auxSiteLadder (t : ℂ) contactA)
    Wᴴ * W = 1 ∧
      LinearMap.ker (siteComparisonOne (m := 63) auxSiteLadder (t : ℂ) contactA).mulVecLin =
        LinearMap.range W.mulVecLin :=
  siteComparisonOne_kernel_isometry auxSiteLadder t contactA (fun _ => auxSiteLadder_ne_zero)

theorem auxSite_two_kernel_isometry (t : ℝ) :
    let W := siteNormalizedTransfer (siteTransferTwo (m := 63) auxSiteLadder (t : ℂ) contactA)
    Wᴴ * W = 1 ∧
      LinearMap.ker (siteComparisonTwo (m := 63) auxSiteLadder (t : ℂ) contactA).mulVecLin =
        LinearMap.range W.mulVecLin :=
  siteComparisonTwo_kernel_isometry auxSiteLadder t contactA (fun _ => auxSiteLadder_ne_zero)

end
end QMA1D

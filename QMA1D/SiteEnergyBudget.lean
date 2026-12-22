import QMA1D.StaggeredBudget
import QMA1D.TwoStageEnergy

/-! The two-sided energy budget used for the site stage of Part I. -/

namespace QMA1D

open Matrix

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- The site-stage estimate from the odd and even norm bounds and the compressed terminal cost. -/
theorem staggered_site_energy_budget {D d k : ℕ} [NeZero D] [NeZero d] [NeZero k]
    (Wo : Isometry D d) (We : Isometry d k) (H Lo Le V : Matrix (Fin D) (Fin D) ℂ)
    {s a γ η : ℝ} (hs : 0 < s) (hss : s ≤ 1) (ha : 0 ≤ a) (hγ : 0 < γ) (hη : 0 ≤ η)
    (hmargin : 8 * a * s ≤ γ) (hcost : a ^ 2 * s ≤ η * γ / 2) (hterminal : a * s ≤ η)
    (hLo : Lo.IsHermitian) (hLe : Le.IsHermitian) (hV : V.IsHermitian)
    (hKerO : compress Wo Lo = 0) (hKerE : compress We (compress Wo Le) = 0)
    (hGapO : matLe ((γ : ℂ) • Wo.perpProj) Lo)
    (hGapE : matLe ((γ : ℂ) • We.perpProj) (compress Wo Le))
    (hNoCross : Wo.perpProj * (Le * Wo.mat) = 0) :
    let Δo : ℝ := 1 / (s ^ 253) ^ 127
    let Δe : ℝ := 1 / s ^ 127
    let Mo := a * (1 / s ^ 127 + 1 / ((s ^ 253) ^ 126 * s ^ 126))
    let Me := a * (1 / s ^ 126)
    let bo := a * (1 / ((s ^ 253) ^ 63 * s ^ 126))
    let be := a * (1 / s ^ 63)
    let K := compress We (compress Wo V)
    matLe ((Δo : ℂ) • Lo + ((Δe : ℂ) • Le + V)) H →
    opNorm ((Δe : ℂ) • Le + V) ≤ Mo →
    opNorm (compress Wo V) ≤ Me →
    opNorm (V * Wo.mat) ≤ bo →
    opNorm (compress Wo V * We.mat) ≤ be →
    opNorm (compress We (compress Wo H) - K) ≤ a * s →
    Emin K - 2 * η ≤ Emin H ∧ Emin H ≤ Emin K + η := by
  intro Δo Δe Mo Me bo be K hDom hNormO hNormE hActionO hActionE hTop
  obtain ⟨⟨hMarginO, hErrorO⟩, ⟨hMarginE, hErrorE⟩⟩ :=
    staggered_projection_budgets hs hss ha hγ hη hmargin hcost
  have hΔo : 0 < Δo := one_div_pos.mpr (pow_pos (pow_pos hs 253) 127)
  have hΔe : 0 < Δe := one_div_pos.mpr (pow_pos hs 127)
  obtain ⟨hLower, hUpper⟩ := two_site_projections_energy_bounds Wo We H Lo Le V
    γ Δo Δe Mo Me bo be η hγ hΔo hΔe hLo hLe hV hKerO hKerE hGapO hGapE hNoCross
    hDom hNormO hNormE hActionO hActionE hMarginO hMarginE (hTop.trans hterminal)
  refine ⟨?_, hUpper⟩
  change Emin K - (bo ^ 2 / (Δo * γ - 2 * Mo) + be ^ 2 / (Δe * γ - 2 * Me)) ≤ Emin H at hLower
  change bo ^ 2 / (Δo * γ - 2 * Mo) ≤ η at hErrorO
  change be ^ 2 / (Δe * γ - 2 * Me) ≤ η at hErrorE
  have hTotal := add_le_add hErrorO hErrorE
  rw [← two_mul] at hTotal
  exact (sub_le_sub_left hTotal _).trans hLower

end QMA1D

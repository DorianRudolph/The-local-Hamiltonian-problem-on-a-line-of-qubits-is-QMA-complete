import QMA1D.StaggeredScales

/-! Uniform dyadic choices and the two KKR error budgets for the staggered site drives. -/

namespace QMA1D

theorem projection_margin_and_error {Δ γ M b η : ℝ} (hΔ : 0 < Δ) (hγ : 0 < γ)
    (hη : 0 ≤ η) (hM : M / Δ ≤ γ / 4) (hb : b ^ 2 / Δ ≤ η * γ / 2) :
    2 * M < Δ * γ ∧ b ^ 2 / (Δ * γ - 2 * M) ≤ η := by
  have hM' := (div_le_iff₀ hΔ).mp hM
  have hm : Δ * γ / 2 ≤ Δ * γ - 2 * M := by linarith
  have hpos : 0 < Δ * γ - 2 * M := (half_pos (mul_pos hΔ hγ)).trans_le hm
  refine ⟨sub_pos.mp hpos, (div_le_iff₀ hpos).mpr ?_⟩
  calc
    _ ≤ (η * γ / 2) * Δ := (div_le_iff₀ hΔ).mp hb
    _ = η * (Δ * γ / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm hη

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- The two staggered scales satisfy the strict KKR margins and each spends at most `η`. -/
theorem staggered_projection_budgets {s a γ η : ℝ} (hs : 0 < s) (hss : s ≤ 1) (ha : 0 ≤ a)
    (hγ : 0 < γ) (hη : 0 ≤ η) (hmargin : 8 * a * s ≤ γ) (hcost : a ^ 2 * s ≤ η * γ / 2) :
    let Δo := 1 / (s ^ 253) ^ 127
    let Δe := 1 / s ^ 127
    let Mo := a * (1 / s ^ 127 + 1 / ((s ^ 253) ^ 126 * s ^ 126))
    let Me := a * (1 / s ^ 126)
    let bo := a * (1 / ((s ^ 253) ^ 63 * s ^ 126))
    let be := a * (1 / s ^ 63)
    (2 * Mo < Δo * γ ∧ bo ^ 2 / (Δo * γ - 2 * Mo) ≤ η) ∧
      (2 * Me < Δe * γ ∧ be ^ 2 / (Δe * γ - 2 * Me) ≤ η) := by
  intro Δo Δe Mo Me bo be
  have hΔo : 0 < Δo := one_div_pos.mpr (pow_pos (pow_pos hs 253) 127)
  have hΔe : 0 < Δe := one_div_pos.mpr (pow_pos hs 127)
  obtain ⟨hO₁, hO₂⟩ := staggered_odd_perturbation_ratios hs
  obtain ⟨hB₁, hB₂⟩ := staggered_cross_term_ratios hs
  have hE := staggered_even_perturbation_ratio hs
  have hp (k : ℕ) (hk : 1 ≤ k) : s ^ k ≤ s := by
    simpa only [pow_one] using pow_le_pow_of_le_one hs.le hss hk
  constructor
  · apply projection_margin_and_error hΔo hγ hη
    · dsimp only [Mo, Δo]
      rw [mul_div_assoc, add_div, hO₁, hO₂]
      calc
        _ ≤ a * (s + s) := mul_le_mul_of_nonneg_left (add_le_add (hp _ (by decide)) (hp _ (by decide))) ha
        _ ≤ _ := by linarith
    · dsimp only [bo, Δo]
      rw [mul_pow, mul_div_assoc, hB₁]
      exact hcost
  · apply projection_margin_and_error hΔe hγ hη
    · dsimp only [Me, Δe]
      rw [mul_div_assoc, hE]
      linarith
    · dsimp only [be, Δe]
      rw [mul_pow, mul_div_assoc, hB₂]
      exact hcost

/-- Choose dyadic drives with a uniform rational constant and a real size bound. -/
theorem exists_dyadic_energy_scale {C γ t₀ : ℝ} (hC : 0 < C) (hγ : 0 < γ) (ht₀ : 0 < t₀) :
    ∃ c : ℚ, 0 < c ∧ ∀ {r : ℝ}, 1 ≤ r → ∀ {η : ℝ}, 0 < η → η ≤ 1 →
      ∃ k : ℕ,
        let s := (1 / 2 : ℝ) ^ k
        (c : ℝ) * η / (2 * r ^ 2) < s ∧ s ≤ (c : ℝ) * η / r ^ 2 ∧
          0 < s ∧ s ≤ 1 ∧ s ≤ t₀ ∧
          8 * (C * r) * s ≤ γ ∧ (C * r) ^ 2 * s ≤ η * γ / 2 ∧ C * r * s ≤ η := by
  let bound := min 1 (min t₀ (min (γ / (8 * C)) (min (γ / (2 * C ^ 2)) (1 / C))))
  have hbound : 0 < bound := by
    dsimp only [bound]
    exact lt_min zero_lt_one (lt_min ht₀ (lt_min (div_pos hγ (by positivity))
      (lt_min (div_pos hγ (by positivity)) (one_div_pos.mpr hC))))
  obtain ⟨j, _, hj⟩ := exists_dyadic_drive hbound (min_le_left _ _)
  let c : ℚ := (1 / 2) ^ j
  have hc_cast : (c : ℝ) = (1 / 2 : ℝ) ^ j := by simp [c]
  have hc_bound : (c : ℝ) ≤ bound := hc_cast ▸ hj
  have hc : 0 < (c : ℝ) := by rw [hc_cast]; positivity
  have hcs := le_min_iff.mp hc_bound
  have ht := le_min_iff.mp hcs.2
  have hsmall := le_min_iff.mp ht.2
  have hbudget := le_min_iff.mp hsmall.2
  refine ⟨c, by exact_mod_cast hc, fun {r} hr₁ {η} hη hη₁ => ?_⟩
  have hr : 0 < r := zero_lt_one.trans_le hr₁
  have hr₂ : 1 ≤ r ^ 2 := one_le_pow₀ hr₁
  let x := (c : ℝ) * η / r ^ 2
  have hx : 0 < x := div_pos (mul_pos hc hη) (pow_pos hr _)
  have hx_le : x ≤ (c : ℝ) := by
    rw [show x = (c : ℝ) * (η / r ^ 2) by exact mul_div_assoc _ _ _]
    exact mul_le_of_le_one_right hc.le ((div_le_iff₀ (pow_pos hr _)).mpr (by simpa using hη₁.trans hr₂))
  obtain ⟨k, hklo, hkhi⟩ := exists_dyadic_drive hx (hx_le.trans hcs.1)
  let s := (1 / 2 : ℝ) ^ k
  have hs : 0 < s := by positivity
  have hsc : s ≤ (c : ℝ) := hkhi.trans hx_le
  have hs₁ := hsc.trans hcs.1
  have hst := hsc.trans ht.1
  have hsr₂ : s * r ^ 2 ≤ (c : ℝ) * η := (le_div_iff₀ (pow_pos hr _)).mp hkhi
  have hsr : r * s ≤ (c : ℝ) * η := by
    calc
      _ = s * r := mul_comm _ _
      _ ≤ s * r ^ 2 := mul_le_mul_of_nonneg_left (by
        rw [sq]
        exact le_mul_of_one_le_right hr.le hr₁) hs.le
      _ ≤ _ := hsr₂
  have hsr_le := hsr.trans (mul_le_of_le_one_right hc.le hη₁)
  refine ⟨k, ?_, hkhi, hs, hs₁, hst, ?_, ?_, ?_⟩
  · change (c : ℝ) * η / (2 * r ^ 2) < s
    calc
      _ = x / 2 := by rw [show x = (c : ℝ) * η / r ^ 2 from rfl, div_div, mul_comm (r ^ 2) 2]
      _ < _ := hklo
  · change 8 * (C * r) * s ≤ γ
    calc
      _ = (r * s) * (8 * C) := by ring
      _ ≤ (c : ℝ) * (8 * C) := mul_le_mul_of_nonneg_right hsr_le (by positivity)
      _ ≤ _ := (le_div_iff₀ (by positivity)).mp hsmall.1
  · change (C * r) ^ 2 * s ≤ η * γ / 2
    have hcγ : C ^ 2 * (c : ℝ) ≤ γ / 2 := by
      have h := (le_div_iff₀ (show 0 < 2 * C ^ 2 by positivity)).mp hbudget.1
      linarith
    calc
      _ = C ^ 2 * (s * r ^ 2) := by ring
      _ ≤ C ^ 2 * ((c : ℝ) * η) := mul_le_mul_of_nonneg_left hsr₂ (sq_nonneg _)
      _ = η * (C ^ 2 * (c : ℝ)) := by ring
      _ ≤ η * (γ / 2) := mul_le_mul_of_nonneg_left hcγ hη.le
      _ = _ := by ring
  · change C * r * s ≤ η
    calc
      _ = C * (r * s) := mul_assoc _ _ _
      _ ≤ C * ((c : ℝ) * η) := mul_le_mul_of_nonneg_left hsr hC.le
      _ = ((c : ℝ) * C) * η := by ring
      _ ≤ 1 * η := mul_le_mul_of_nonneg_right ((le_div_iff₀ hC).mp hbudget.2) hη.le
      _ = _ := one_mul _

/-- Choose a rational constant and then a dyadic drive for each site count and error tolerance. -/
theorem exists_staggered_site_drive {C γ t₀ : ℝ} (hC : 0 < C) (hγ : 0 < γ) (ht₀ : 0 < t₀) :
    ∃ c : ℚ, 0 < c ∧ ∀ {n : ℕ}, 1 ≤ n → ∀ {η : ℝ}, 0 < η → η ≤ 1 →
      ∃ k : ℕ,
        let s := (1 / 2 : ℝ) ^ k
        (c : ℝ) * η / (2 * (n : ℝ) ^ 2) < s ∧ s ≤ (c : ℝ) * η / (n : ℝ) ^ 2 ∧
          0 < s ∧ s ≤ 1 ∧ s ≤ t₀ ∧ s ^ 253 ≤ t₀ ∧
          8 * (C * n) * s ≤ γ ∧ (C * n) ^ 2 * s ≤ η * γ / 2 ∧ C * n * s ≤ η := by
  obtain ⟨c, hc, hscale⟩ := exists_dyadic_energy_scale hC hγ ht₀
  refine ⟨c, hc, fun {n} hn {η} hη hη₁ => ?_⟩
  have hr : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  obtain ⟨k, hlo, hhi, hs, hs₁, hst, hm, he, hu⟩ := hscale hr hη hη₁
  let s := (1 / 2 : ℝ) ^ k
  have hpow : s ^ 253 ≤ s := by
    simpa only [pow_one] using pow_le_pow_of_le_one hs.le hs₁ (show 1 ≤ 253 by decide)
  exact ⟨k, hlo, hhi, hs, hs₁, hst, hpow.trans hst, hm, he, hu⟩

end QMA1D

import QMA1D.PartIIScale

/-! Choose a rational perturbation scale uniformly in length and promise gap. -/

namespace QMA1D

set_option maxHeartbeats 1200000

theorem partII_cubic_coefficient_le {g M n : ℝ} (hg : 0 < g) (hM : 0 ≤ M) (hn : 1 ≤ n) :
    8 * (M * n)^3 / g^2 + 6 * (M * n)^2 / g ≤
      (8 * M^3 / g^2 + 6 * M^2 / g) * n^3 := by
  have hn₂ : 0 ≤ n^2 := sq_nonneg n
  have hPow : n^2 ≤ n^3 := by
    calc
      n^2 ≤ n^2 * n := le_mul_of_one_le_right hn₂ hn
      _ = n^3 := by ring
  have hCoeff : 6 * M^2 / g ≥ 0 := by positivity
  calc
    _ = (8 * M^3 / g^2) * n^3 + (6 * M^2 / g) * n^2 := by ring
    _ ≤ (8 * M^3 / g^2) * n^3 + (6 * M^2 / g) * n^3 :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hPow hCoeff)
    _ = _ := by ring

/-- A fixed rational constant works for every normalized input size and every positive
promise gap at most one. The bound also leaves room for field rounding. -/
theorem partII_uniform_rational_scale {σ g M τ : ℝ}
    (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (hg : 0 < g) (hM : 0 < M) (hτ : 0 < τ) :
    ∃ c₀ : ℚ, 0 < c₀ ∧ ∀ {δ n : ℝ}, 0 < δ → δ ≤ 1 → 1 ≤ n →
      let ε : ℝ := (c₀ : ℝ) * σ * δ / n^3
      let α := ε^2 * σ
      0 < ε ∧ ε ≤ 1 ∧ 0 < α ∧ α = (c₀ : ℝ)^2 * σ^3 * δ^2 / n^6 ∧
      2 * ε * (M * n) ≤ min (g / 8) (τ / 2) ∧ α * δ / 16 ≤ g / 8 ∧
      (8 * (M * n)^3 / g^2 + 6 * (M * n)^2 / g) * ε^3 ≤ α * δ / 16 := by
  let C := 8 * M^3 / g^2 + 6 * M^2 / g
  let ρ := min (g / 8) (τ / 2)
  let d := min (min 1 (ρ / (2 * σ * M))) (min (1 / (16 * C)) (2 * g))
  have hC : 0 < C := by dsimp [C]; positivity
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hd : 0 < d := lt_min (lt_min zero_lt_one (by positivity)) (lt_min (by positivity) (by positivity))
  obtain ⟨q, hq, hqd⟩ := exists_rat_btwn hd
  have hq₁ : (q : ℝ) ≤ 1 := hqd.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hq₂ : (q : ℝ) ≤ ρ / (2 * σ * M) := hqd.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hq₃ : (q : ℝ) ≤ 1 / (16 * C) := hqd.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hq₄ : (q : ℝ) ≤ 2 * g := hqd.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hqσ : (q : ℝ) * σ ≤ 1 := (mul_le_of_le_one_right hq.le hσ₁).trans hq₁
  have hqM : 2 * (q : ℝ) * σ * M ≤ ρ := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * σ * M)).mp hq₂
    convert h using 1 <;> ring
  have hqC : C * (q : ℝ) ≤ 1 / 16 := by
    have h := (le_div_iff₀ (by positivity : 0 < 16 * C)).mp hq₃
    linarith
  refine ⟨q, Rat.cast_pos.mp hq, ?_⟩
  intro δ n hδ hδ₁ hn ε α
  have hscale := partII_scale_bounds (g := 4 * ρ) hq hσ hδ hδ₁ hn hM.le hqσ
    (by linarith only [hqM]) hqC
  rcases hscale with ⟨hε, hε₁, hα, hαform, hSmall, hError⟩
  have hεq : ε ≤ (q : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < n^3)).2
    calc
      (q : ℝ) * σ * δ ≤ (q : ℝ) * σ := mul_le_of_le_one_right (by positivity) hδ₁
      _ ≤ q := mul_le_of_le_one_right hq.le hσ₁
      _ ≤ (q : ℝ) * n^3 := le_mul_of_one_le_right hq.le (one_le_pow₀ hn)
  have hRound : α * δ / 16 ≤ g / 8 := by
    have h : α * δ ≤ ε := by
      dsimp only [α]
      calc
        ε^2 * σ * δ ≤ ε^2 * σ := mul_le_of_le_one_right (by positivity) hδ₁
        _ ≤ ε^2 := mul_le_of_le_one_right (sq_nonneg _) hσ₁
        _ ≤ ε := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε₁)]
    linarith
  refine ⟨hε, hε₁, hα, hαform, ?_, hRound, ?_⟩
  · linarith only [hSmall]
  · calc
      _ ≤ (C * n^3) * ε^3 :=
        mul_le_mul_of_nonneg_right (partII_cubic_coefficient_le hg hM.le hn) (by positivity)
      _ ≤ _ := hError

end QMA1D

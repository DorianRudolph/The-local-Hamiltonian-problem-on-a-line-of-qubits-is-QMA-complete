import QMA1D.SecondOrderEstimate

/-! Quantitative scaling and error bookkeeping for the fixed-exchange reduction. -/

namespace QMA1D

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

/-- Positive affine transformations of a finite Hamiltonian transform its minimum exactly. -/
theorem emin_affine {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (K : Matrix ι ι ℂ) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    Emin ((a : ℂ) • K + (b : ℂ) • 1) = a * Emin K + b := by
  let T := (a : ℂ) • K + (b : ℂ) • 1
  have hr (v : ι → ℂ) : rayleigh T v = a * rayleigh K v + b * vecNormSq v := by
    have hOne : rayleigh (1 : Matrix ι ι ℂ) v = vecNormSq v := by simp [rayleigh, vecNormSq]
    have hAdd (A B : Matrix ι ι ℂ) : rayleigh (A + B) v = rayleigh A v + rayleigh B v := by
      simp only [rayleigh, Matrix.add_mulVec, innerVec_add_right, Complex.add_re]
    rw [show T = (a : ℂ) • K + (b : ℂ) • 1 from rfl, hAdd, rayleigh_real_smul,
      rayleigh_real_smul, hOne]
  apply le_antisymm
  · obtain ⟨v, hv, he⟩ := emin_attained K
    have h : Emin T ≤ rayleigh T v := csInf_le (rayleigh_bddBelow T) ⟨v, hv, rfl⟩
    rw [hr, hv, he, mul_one] at h
    exact h
  · obtain ⟨v, hv, he⟩ := emin_attained T
    have h : Emin K ≤ rayleigh K v := csInf_le (rayleigh_bddBelow K) ⟨v, hv, rfl⟩
    rw [hr, hv, mul_one] at he
    exact (add_le_add (mul_le_mul_of_nonneg_left h ha) (le_refl b)).trans_eq he

/-- Tool 2 has a cubic error bound when both perturbations have norm at most `L`. -/
theorem secondOrder_ground_energy_cubic {d k : ℕ} [NeZero d] [NeZero k]
    (A₂ : Matrix (Fin d) (Fin d) ℂ) (B₁ B₂ : Matrix (Fin d) (Fin k) ℂ)
    (C₀ C₁ C₂ : Matrix (Fin k) (Fin k) ℂ) (hA₂ : A₂.IsHermitian)
    (hC₁ : C₁.IsHermitian) (hC₂ : C₂.IsHermitian)
    {e g L : ℝ} (he : 0 ≤ e) (he₁ : e ≤ 1) (hg : 0 < g) (hL : 0 ≤ L)
    (hGap : (C₀ - (g : ℂ) • 1).PosSemidef)
    (h₁ : ‖blockHerm 0 B₁ C₁‖ ≤ L) (h₂ : ‖blockHerm A₂ B₂ C₂‖ ≤ L)
    (hSmall : 2 * e * L ≤ g / 4) :
    let V := (e : ℂ) • blockHerm 0 B₁ C₁ + ((e^2 : ℝ) : ℂ) • blockHerm A₂ B₂ C₂
    let H := blockHerm (0 : Matrix (Fin d) (Fin d) ℂ) 0 C₀ + V
    let T := ((e^2 : ℝ) : ℂ) • (A₂ - B₁ * C₀⁻¹ * B₁ᴴ)
    |Emin H - Emin T| ≤ (8 * L^3 / g^2 + 6 * L^2 / g) * e^3 := by
  intro V H T
  let V₁ := blockHerm 0 B₁ C₁
  let V₂ := blockHerm A₂ B₂ C₂
  have he₂ : e^2 ≤ e := by nlinarith [mul_nonneg he (sub_nonneg.mpr he₁)]
  have he₄ : e^4 ≤ e^3 := by nlinarith [mul_nonneg (pow_nonneg he 3) (sub_nonneg.mpr he₁)]
  have hV : ‖V‖ ≤ 2 * e * L := by
    calc
      _ ≤ ‖(e : ℂ) • V₁‖ + ‖((e^2 : ℝ) : ℂ) • V₂‖ := norm_add_le _ _
      _ = e * ‖V₁‖ + e^2 * ‖V₂‖ := by
        rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg he, Real.norm_of_nonneg (sq_nonneg e)]
      _ ≤ e * L + e * L :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ he)
          ((mul_le_mul_of_nonneg_left h₂ (sq_nonneg e)).trans (mul_le_mul_of_nonneg_right he₂ hL))
      _ = _ := by ring
  have h := secondOrder_ground_energy_estimate A₂ B₁ B₂ C₀ C₁ C₂ hA₂ hC₁ hC₂ he hg hGap
    (hV.trans hSmall)
  calc
    _ ≤ 4 * e^2 * ‖V₁‖^2 * ‖V‖ / g^2 +
          (2 / g) * (2 * e^3 * ‖V₁‖ * ‖V₂‖ + e^4 * ‖V₂‖^2) := h
    _ ≤ 4 * e^2 * L^2 * (2 * e * L) / g^2 +
          (2 / g) * (2 * e^3 * L * L + e^3 * L^2) := by gcongr
    _ = _ := by ring

/-- The paper's scale gives a perturbation below the required norm and energy budgets. -/
theorem partII_scale_bounds {c₀ σ δ n g M C : ℝ}
    (hc : 0 < c₀) (hσ : 0 < σ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hn : 1 ≤ n)
    (hM : 0 ≤ M) (hOne : c₀ * σ ≤ 1)
    (hGap : 2 * c₀ * σ * M ≤ g / 4) (hError : C * c₀ ≤ 1 / 16) :
    let e := c₀ * σ * δ / n^3
    let α := e^2 * σ
    0 < e ∧ e ≤ 1 ∧ 0 < α ∧ α = c₀^2 * σ^3 * δ^2 / n^6 ∧
      2 * e * (M * n) ≤ g / 4 ∧ C * n^3 * e^3 ≤ α * δ / 16 := by
  intro e α
  have hn₀ : 0 < n := by linarith
  have he : 0 < e := by dsimp only [e]; positivity
  have heMul : e * n^3 = c₀ * σ * δ := by dsimp only [e]; field_simp
  have hn₃ : 1 ≤ n^3 := one_le_pow₀ hn
  have hMul : e * n^3 ≤ 1 := by
    rw [heMul]
    exact (mul_le_of_le_one_right (mul_nonneg hc.le hσ.le) hδ₁).trans hOne
  refine ⟨he, (le_mul_of_one_le_right he.le hn₃).trans hMul, by positivity, ?_, ?_, ?_⟩
  · dsimp only [α, e]
    ring
  · have hn₂ : 1 ≤ n^2 := one_le_pow₀ hn
    calc
      2 * e * (M * n) ≤ 2 * e * (M * n) * n^2 := le_mul_of_one_le_right (by positivity) hn₂
      _ = 2 * M * (e * n^3) := by ring
      _ = 2 * c₀ * σ * M * δ := by rw [heMul]; ring
      _ ≤ 2 * c₀ * σ * M := mul_le_of_le_one_right (by positivity) hδ₁
      _ ≤ _ := hGap
  · calc
      C * n^3 * e^3 = (C * c₀) * α * δ := by dsimp only [α]; linear_combination C * e^2 * heMul
      _ ≤ (1 / 16) * α * δ := by gcongr
      _ = _ := by ring

/-- The three allocated errors leave the strict promised energy margin. -/
theorem partII_rounded_error {Eout Ephys Ein ω ωround α δ : ℝ}
    (hα : 0 < α) (hδ : 0 < δ)
    (hPert : |Ephys - ω - α * Ein| ≤ α * δ / 16)
    (hFieldRound : |Eout - Ephys| ≤ α * δ / 16)
    (hShiftRound : |ω - ωround| ≤ α * δ / 16) :
    |Eout - ωround - α * Ein| < α * δ / 4 := by
  have h : Eout - ωround - α * Ein = (Eout - Ephys) + (Ephys - ω - α * Ein) + (ω - ωround) := by ring
  rw [h]
  calc
    _ ≤ |Eout - Ephys| + |Ephys - ω - α * Ein| + |ω - ωround| :=
      (abs_add_le ..).trans (add_le_add (abs_add_le ..) (le_refl _))
    _ ≤ α * δ / 16 + α * δ / 16 + α * δ / 16 := add_le_add (add_le_add hFieldRound hPert) hShiftRound
    _ < _ := by linarith [mul_pos hα hδ]

end

end QMA1D

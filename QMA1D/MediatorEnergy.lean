import QMA1D.StaggeredBudget
import QMA1D.TwoStageEnergy

/-! Projection and scale estimates for the mediator stage of Part I. -/

namespace QMA1D

open Matrix

private theorem inverse_penalty_ratio (a τ : ℝ) (k : ℕ) (hτ : τ ≠ 0) :
    (a / τ ^ k) / (1 / τ ^ (k + 1)) = a * τ := by
  rw [div_div_eq_mul_div, div_one, div_mul_eq_mul_div]
  apply (div_eq_iff (pow_ne_zero _ hτ)).mpr
  rw [pow_succ']
  ring

private theorem inverse_pow_pos (τ : ℝ) (k : ℕ) (hτ : 0 < τ) : 0 < 1 / τ ^ k :=
  one_div_pos.mpr (pow_pos hτ k)

private theorem power_projection_budgets (k : ℕ) {τ a γ η : ℝ}
    (hτ : 0 < τ) (hγ : 0 < γ) (hη : 0 ≤ η)
    (hMargin : 8 * a * τ ≤ γ) (hError : a ^ 2 * τ ≤ η * γ / 2) (hTop : a * τ ≤ η) :
    let Δ : ℝ := 1 / τ ^ (k * 2 + 1)
    let M := a / τ ^ (k * 2)
    let b := a / τ ^ k
    (2 * M < Δ * γ ∧ b ^ 2 / (Δ * γ - 2 * M) ≤ η) ∧
      Δ * (a * τ ^ (k * 2 + 1 + 1)) ≤ η := by
  intro Δ M b
  have hΔ : 0 < Δ := inverse_pow_pos τ _ hτ
  refine ⟨projection_margin_and_error hΔ hγ hη ?_ ?_, ?_⟩
  · dsimp only [M, Δ]
    rw [inverse_penalty_ratio a τ (k * 2) hτ.ne']
    linarith
  · dsimp only [b, Δ]
    rw [div_pow, ← pow_mul, inverse_penalty_ratio (a ^ 2) τ (k * 2) hτ.ne']
    exact hError
  · dsimp only [Δ]
    calc
      _ = (1 / τ ^ (k * 2 + 1)) * (τ ^ (k * 2 + 1) * (a * τ)) := by
        rw [pow_succ τ (k * 2 + 1)]
        ring
      _ = a * τ := by rw [one_div, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hτ.ne'), one_mul]
      _ ≤ _ := hTop

set_option maxRecDepth 32768 in
/-- The strict projection margin and the two errors at the central drive scale. -/
theorem mediator_projection_budgets {τ a γ η : ℝ}
    (hτ : 0 < τ) (hγ : 0 < γ) (hη : 0 ≤ η)
    (hMargin : 8 * a * τ ≤ γ) (hError : a ^ 2 * τ ≤ η * γ / 2) (hTop : a * τ ≤ η) :
    let Δ : ℝ := 1 / τ ^ 8191
    let M := a / τ ^ 8190
    let b := a / τ ^ 4095
    (2 * M < Δ * γ ∧ b ^ 2 / (Δ * γ - 2 * M) ≤ η) ∧
      Δ * (a * τ ^ 8192) ≤ η :=
  power_projection_budgets 4095 hτ hγ hη hMargin hError hTop

/-- One projection with a variational upper bound from the compressed positive penalty. -/
theorem one_projection_energy_bounds {D d : ℕ} [NeZero D] [NeZero d]
    (W : Isometry D d) (L S A : Matrix (Fin D) (Fin D) ℂ)
    {Δ γ M b ε : ℝ} (hΔ : 0 < Δ) (hγ : 0 < γ)
    (hL : L.IsHermitian) (hA : A.IsHermitian) (hker : compress W L = 0)
    (hgap : matLe ((γ : ℂ) • W.perpProj) L) (hdom : matLe L S)
    (hNorm : opNorm A ≤ M) (hAction : opNorm (A * W.mat) ≤ b)
    (hMargin : 2 * M < Δ * γ) (hTop : opNorm (compress W S) ≤ ε) :
    Emin (compress W A) - b ^ 2 / (Δ * γ - 2 * M) ≤ Emin ((Δ : ℂ) • S + A) ∧
      Emin ((Δ : ℂ) • S + A) ≤ Emin (compress W A) + Δ * ε := by
  have hcross : opNorm (W.perpProj * A * W.proj) ≤ b := by
    refine (opNorm_mul_projection_le (W.perpProj * A) W).trans ?_
    rw [Matrix.mul_assoc]
    exact (operatorNorm_mul_le _ _).trans ((mul_le_of_le_one_left (operatorNorm_nonneg _)
      (opNorm_perpProj_le_one W)).trans hAction)
  have hKKR := kkr_projection_offdiag W L A hL hA hker γ M Δ hγ
    ((operatorNorm_nonneg _).trans hNorm) hΔ hgap hNorm hMargin
  have hKKR' := hKKR.trans (div_le_div_of_nonneg_right
    ((sq_le_sq₀ (operatorNorm_nonneg _) ((operatorNorm_nonneg _).trans hcross)).mpr hcross)
    (sub_nonneg.mpr hMargin.le))
  constructor
  · have hFull : Emin ((Δ : ℂ) • L + A) ≤ Emin ((Δ : ℂ) • S + A) := by
      apply emin_mono_matLe
      intro v
      simp only [rayleigh, Matrix.add_mulVec, innerVec_add_right, Complex.add_re]
      change rayleigh ((Δ : ℂ) • L) v + rayleigh A v ≤ rayleigh ((Δ : ℂ) • S) v + rayleigh A v
      rw [rayleigh_real_smul, rayleigh_real_smul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hdom v) hΔ.le) le_rfl
    linarith [(abs_le.mp hKKR').1]
  · have hUp := emin_le_compress W ((Δ : ℂ) • S + A)
    have hcomp : compress W ((Δ : ℂ) • S + A) - compress W A = (Δ : ℂ) • compress W S := by
      change matrixPullback W.mat ((Δ : ℂ) • S + A) - matrixPullback W.mat A =
        (Δ : ℂ) • matrixPullback W.mat S
      rw [map_add, map_smul, add_sub_cancel_right]
    have hnorm := emin_sub_abs_le_opNorm (compress W ((Δ : ℂ) • S + A)) (compress W A)
    rw [hcomp] at hnorm
    have hScaled : opNorm ((Δ : ℂ) • compress W S) ≤ Δ * ε := by
      refine (operatorNorm_smul_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg hΔ.le]
      exact mul_le_mul_of_nonneg_left hTop hΔ.le
    linarith [(abs_le.mp (hnorm.trans hScaled)).2]

private theorem power_stage_energy_bounds (k : ℕ) {D d : ℕ} [NeZero D] [NeZero d]
    (W : Isometry D d) (L S A : Matrix (Fin D) (Fin D) ℂ)
    (H₀ : Matrix (Fin d) (Fin d) ℂ) {τ a γ η : ℝ}
    (hτ : 0 < τ) (hγ : 0 < γ) (hη : 0 ≤ η)
    (hMargin : 8 * a * τ ≤ γ) (hError : a ^ 2 * τ ≤ η * γ / 2) (hSmall : a * τ ≤ η)
    (hL : L.IsHermitian) (hA : A.IsHermitian) (hker : compress W L = 0)
    (hgap : matLe ((γ : ℂ) • W.perpProj) L) (hdom : matLe L S)
    (hNorm : opNorm A ≤ a / τ ^ (k * 2)) (hAction : opNorm (A * W.mat) ≤ a / τ ^ k)
    (hTop : opNorm (compress W S) ≤ a * τ ^ (k * 2 + 1 + 1))
    (hDist : opNorm (compress W A - H₀) ≤ a * τ) :
    let Δ : ℝ := 1 / τ ^ (k * 2 + 1)
    Emin H₀ - 2 * η ≤ Emin ((Δ : ℂ) • S + A) ∧
      Emin ((Δ : ℂ) • S + A) ≤ Emin H₀ + 2 * η := by
  intro Δ
  obtain ⟨⟨hm, he⟩, hu⟩ := power_projection_budgets k hτ hγ hη hMargin hError hSmall
  have hΔ : 0 < Δ := inverse_pow_pos τ (k * 2 + 1) hτ
  obtain ⟨hl, hh⟩ := one_projection_energy_bounds W L S A hΔ hγ hL hA hker hgap hdom
    hNorm hAction hm hTop
  have hd := abs_le.mp ((emin_sub_abs_le_opNorm _ _).trans (hDist.trans hSmall))
  exact ⟨by linarith [((sub_le_sub_left he _).trans hl : Emin (compress W A) - η ≤ _)],
    by linarith [hh.trans (add_le_add le_rfl hu)]⟩

set_option maxRecDepth 32768 in
/-- The central energy budget, given the assembled comparison, table and terminal bounds. -/
theorem mediator_stage_energy_bounds {D d : ℕ} [NeZero D] [NeZero d]
    (W : Isometry D d) (L S A : Matrix (Fin D) (Fin D) ℂ)
    (H₀ : Matrix (Fin d) (Fin d) ℂ) {τ a γ η : ℝ}
    (hτ : 0 < τ) (hγ : 0 < γ) (hη : 0 ≤ η)
    (hMargin : 8 * a * τ ≤ γ) (hError : a ^ 2 * τ ≤ η * γ / 2) (hSmall : a * τ ≤ η)
    (hL : L.IsHermitian) (hA : A.IsHermitian) (hker : compress W L = 0)
    (hgap : matLe ((γ : ℂ) • W.perpProj) L) (hdom : matLe L S)
    (hNorm : opNorm A ≤ a / τ ^ 8190) (hAction : opNorm (A * W.mat) ≤ a / τ ^ 4095)
    (hTop : opNorm (compress W S) ≤ a * τ ^ 8192)
    (hDist : opNorm (compress W A - H₀) ≤ a * τ) :
    let Δ : ℝ := 1 / τ ^ 8191
    Emin H₀ - 2 * η ≤ Emin ((Δ : ℂ) • S + A) ∧
      Emin ((Δ : ℂ) • S + A) ≤ Emin H₀ + 2 * η :=
  power_stage_energy_bounds 4095 W L S A H₀ hτ hγ hη hMargin hError hSmall
    hL hA hker hgap hdom hNorm hAction hTop hDist

end QMA1D

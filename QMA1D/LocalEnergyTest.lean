import QMA1D.XYZRounding
import QMA1D.SecondOrderSchur

/-! The acceptance probabilities of the local tests used for the membership direction. -/

namespace QMA1D

open Matrix

noncomputable section

/-- The effect of accepting with the opposite outcome of a normalized energy test. -/
def localEnergyTestEffect {ι : Type*} [DecidableEq ι] (H : Matrix ι ι ℂ) (L : ℝ) : Matrix ι ι ℂ :=
  ((1 / 2 : ℝ) : ℂ) • 1 - ((1 / (2 * L) : ℝ) : ℂ) • H

theorem localEnergyTestEffect_rayleigh {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (L : ℝ) (ψ : ι → ℂ) (hψ : vecNormSq ψ = 1) :
    rayleigh (localEnergyTestEffect H L) ψ = 1 / 2 - rayleigh H ψ / (2 * L) := by
  have hOne : rayleigh (1 : Matrix ι ι ℂ) ψ = 1 := by
    change (innerVec ψ ((1 : Matrix ι ι ℂ).mulVec ψ)).re = 1
    rw [Matrix.one_mulVec]
    exact hψ
  rw [localEnergyTestEffect, rayleigh_sub, rayleigh_real_smul, rayleigh_real_smul, hOne]
  ring

theorem localEnergyTestEffect_probability {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} {L : ℝ} (hL : 0 < L) (hBound : opNorm H ≤ L)
    {ψ : ι → ℂ} (hψ : vecNormSq ψ = 1) :
    rayleigh (localEnergyTestEffect H L) ψ ∈ Set.Icc (0 : ℝ) 1 := by
  have h := (rayleigh_abs_le_opNorm H ψ)
  rw [hψ, mul_one] at h
  obtain ⟨hl, hr⟩ := abs_le.mp (h.trans hBound)
  have hp : 0 < 2 * L := by positivity
  have h1 : rayleigh H ψ / (2 * L) ≤ 1 / 2 :=
    (div_le_div_of_nonneg_right hr hp.le).trans_eq (by field_simp)
  have h0 : -(1 / 2 : ℝ) ≤ rayleigh H ψ / (2 * L) := by
    have h' := div_le_div_of_nonneg_right hl hp.le
    convert h' using 1
    field_simp
  rw [localEnergyTestEffect_rayleigh H L ψ hψ]
  exact ⟨by linarith, by linarith⟩

/-- The local energy test maps the two energy promises to acceptance cutoffs with the stated gap. -/
theorem localEnergyTestEffect_thresholds {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H : Matrix ι ι ℂ) {L a b : ℝ} (hL : 0 < L) :
    (Emin H ≤ a → ∃ ψ : ι → ℂ, vecNormSq ψ = 1 ∧
      1 / 2 - a / (2 * L) ≤ rayleigh (localEnergyTestEffect H L) ψ) ∧
    (b ≤ Emin H → ∀ ψ : ι → ℂ, vecNormSq ψ = 1 →
      rayleigh (localEnergyTestEffect H L) ψ ≤ 1 / 2 - b / (2 * L)) ∧
    (1 / 2 - a / (2 * L)) - (1 / 2 - b / (2 * L)) = (b - a) / (2 * L) := by
  have hp : 0 ≤ 2 * L := by positivity
  refine ⟨?_, ?_, by ring⟩
  · intro h
    obtain ⟨ψ, hψ, hψE⟩ := emin_attained H
    refine ⟨ψ, hψ, ?_⟩
    rw [localEnergyTestEffect_rayleigh H L ψ hψ, hψE]
    exact sub_le_sub_left (div_le_div_of_nonneg_right h hp) _
  · intro h ψ hψ
    have hψE : Emin H ≤ rayleigh H ψ := csInf_le (rayleigh_bddBelow H) ⟨ψ, hψ, rfl⟩
    rw [localEnergyTestEffect_rayleigh H L ψ hψ]
    exact sub_le_sub_left (div_le_div_of_nonneg_right (h.trans hψE) hp) _

/-- The norm budget provided by bounded XYZ coefficients is linear in the chain length. -/
theorem xyzScalarlessEnergyTest_bound {N : ℕ} (H : XYZChain N)
    (hS : H.scalar = 0) (hE : ∀ e a, |H.exchange e a| ≤ 1) (hF : ∀ q a, |H.field q a| ≤ 2) :
    opNorm H.toMatrix ≤ 9 * (N : ℝ) := by
  have hCard : Fintype.card PauliAxis = 3 := by decide
  have hSumE :
      (∑ e : Fin (N - 1), ∑ a : PauliAxis, |H.exchange e a|) ≤ 3 * ((N - 1 : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ _ : Fin (N - 1), ∑ _ : PauliAxis, (1 : ℝ) :=
        Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun a _ => hE e a
      _ = _ := by simp [hCard, nsmul_eq_mul, mul_comm]
  have hSumF :
      (∑ q : Fin N, ∑ a : PauliAxis, |H.field q a|) ≤ 6 * (N : ℝ) := by
    calc
      _ ≤ ∑ _ : Fin N, ∑ _ : PauliAxis, (2 : ℝ) :=
        Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun a _ => hF q a
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, hCard, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        ring
  have hLen : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
  have h := xyzChain_opNorm_le_coefficients H
  rw [hS, abs_zero, zero_add] at h
  linarith

private def localTestSign (c : ℝ) : ℝ := if c < 0 then -1 else 1

private theorem localTestSign_spec (c : ℝ) : |c| * localTestSign c = c := by
  by_cases h : c < 0
  · simp [localTestSign, h, abs_of_neg h]
  · simp [localTestSign, h, abs_of_nonneg (le_of_not_gt h)]

/-- Measuring one summand, with probability proportional to the magnitude of its
coefficient, realizes the energy-test effect. Remaining probability uses a fair coin. -/
theorem localEnergyTestEffect_convex_split {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (A : κ → Matrix ι ι ℂ) (c : κ → ℝ) {L : ℝ} (hL : 0 < L)
    (hBound : (∑ i, |c i|) ≤ L) :
    let w (i : κ) := |c i| / L
    (∀ i, 0 ≤ w i) ∧ (0 ≤ 1 - ∑ i, w i) ∧
      localEnergyTestEffect (∑ i, (c i : ℂ) • A i) L =
        (∑ i, (w i : ℂ) • (((1 / 2 : ℝ) : ℂ) • 1 - ((localTestSign (c i) / 2 : ℝ) : ℂ) • A i)) +
          ((1 - ∑ i, w i : ℝ) : ℂ) • (((1 / 2 : ℝ) : ℂ) • 1) := by
  intro w
  have hw : (∑ i, w i) ≤ 1 := by
    simp only [w, ← Finset.sum_div]
    exact (div_le_iff₀ hL).2 (by simpa only [one_mul] using hBound)
  refine ⟨fun i => div_nonneg (abs_nonneg _) hL.le, sub_nonneg.mpr hw, ?_⟩
  have hEach (i : κ) :
      (w i : ℂ) • (((1 / 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - ((localTestSign (c i) / 2 : ℝ) : ℂ) • A i) =
        ((w i / 2 : ℝ) : ℂ) • 1 - ((c i / (2 * L) : ℝ) : ℂ) • A i := by
    rw [smul_sub, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have h : w i * (localTestSign (c i) / 2) = c i / (2 * L) := by
      dsimp only [w]
      rw [div_mul_div_comm, localTestSign_spec, mul_comm L 2]
    rw [h, show w i * (1 / 2) = w i / 2 by ring]
  simp only [hEach, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Complex.ofReal_sum,
    ← Finset.sum_div, smul_smul, ← Complex.ofReal_mul, localEnergyTestEffect, Finset.smul_sum]
  have hTerms : (∑ i, ((1 / (2 * L) * c i : ℝ) : ℂ) • A i) =
      ∑ i, ((c i / (2 * L) : ℝ) : ℂ) • A i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show 1 / (2 * L) * c i = c i / (2 * L) by ring]
  rw [hTerms]
  have hConstant : (∑ i, w i) / 2 + (1 - ∑ i, w i) * (1 / 2) = (1 / 2 : ℝ) := by ring
  rw [← add_sub_right_comm, ← add_smul, ← Complex.ofReal_add, hConstant]

end

end QMA1D

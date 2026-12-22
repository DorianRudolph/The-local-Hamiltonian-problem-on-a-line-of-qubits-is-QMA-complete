import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Dyadic drives and penalty ratios for the odd and even site projections. -/

namespace QMA1D

/-- Choose the largest reciprocal power of two at most the desired drive. -/
theorem exists_dyadic_drive {x : ℝ} (hx : 0 < x) (h₁ : x ≤ 1) :
    ∃ k : ℕ, x / 2 < (1 / 2 : ℝ) ^ k ∧ (1 / 2 : ℝ) ^ k ≤ x := by
  have hex : ∃ k : ℕ, (1 / 2 : ℝ) ^ k ≤ x := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hx (show (1 / 2 : ℝ) < 1 by norm_num)
    exact ⟨k, hk.le⟩
  have hk := Nat.find_spec hex
  refine ⟨Nat.find hex, ?_, hk⟩
  rcases hmin : Nat.find hex with _ | k
  · simp only [pow_zero]
    linarith
  · have hprev : x < (1 / 2 : ℝ) ^ k :=
      lt_of_not_ge (Nat.find_min hex (hmin ▸ Nat.lt_succ_self k))
    rw [pow_succ]
    linarith

set_option maxRecDepth 4096 in
/-- The two contributions to the first perturbation norm, divided by the odd site penalty. -/
theorem staggered_odd_perturbation_ratios {s : ℝ} (hs : 0 < s) :
    (1 / s ^ 127) / (1 / (s ^ 253) ^ 127) = s ^ 32004 ∧
      (1 / ((s ^ 253) ^ 126 * s ^ 126)) / (1 / (s ^ 253) ^ 127) = s ^ 127 := by
  constructor
  · rw [div_div_eq_mul_div, div_one, div_mul_eq_mul_div, one_mul, ← pow_mul]
    apply (div_eq_iff (pow_ne_zero 127 hs.ne')).2
    rw [← pow_add]
  · rw [div_div_eq_mul_div, div_one, div_mul_eq_mul_div, one_mul, ← pow_mul, ← pow_mul]
    apply (div_eq_iff (mul_ne_zero (pow_ne_zero (253 * 126) hs.ne') (pow_ne_zero 126 hs.ne'))).2
    rw [mul_left_comm, ← pow_add, ← pow_add]

set_option maxRecDepth 4096 in
/-- Squaring the two bounds on the cross terms and dividing by the applicable penalty gives the even drive. -/
theorem staggered_cross_term_ratios {s : ℝ} (hs : 0 < s) :
    (1 / ((s ^ 253) ^ 63 * s ^ 126)) ^ 2 / (1 / (s ^ 253) ^ 127) = s ∧
      (1 / s ^ 63) ^ 2 / (1 / s ^ 127) = s := by
  constructor
  · rw [div_pow, one_pow, div_div_eq_mul_div, div_one, div_mul_eq_mul_div, one_mul, mul_pow,
      ← pow_mul (s ^ 253) 63 2, ← pow_mul s 126 2]
    apply (div_eq_iff (mul_ne_zero (pow_ne_zero (63 * 2) (pow_ne_zero 253 hs.ne'))
      (pow_ne_zero (126 * 2) hs.ne'))).2
    rw [mul_left_comm s, ← pow_succ' s 252]
    exact pow_succ (s ^ 253) 126
  · rw [div_pow, one_pow, div_div_eq_mul_div, div_one, div_mul_eq_mul_div, one_mul, ← pow_mul]
    exact (div_eq_iff (pow_ne_zero (63 * 2) hs.ne')).2 (pow_succ' s 126)

/-- The even projection's full perturbation bound, divided by its penalty. -/
theorem staggered_even_perturbation_ratio {s : ℝ} (hs : 0 < s) :
    (1 / s ^ 126) / (1 / s ^ 127) = s := by
  rw [div_div_eq_mul_div, div_one, div_mul_eq_mul_div, one_mul]
  exact (div_eq_iff (pow_ne_zero 126 hs.ne')).2 (pow_succ' s 126)

end QMA1D

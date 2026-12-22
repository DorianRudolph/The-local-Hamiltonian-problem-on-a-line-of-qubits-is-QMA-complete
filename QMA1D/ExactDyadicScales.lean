import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! Executable power-of-two scale selection for positive rational budgets. -/

namespace QMA1D

/-- Compute the least nonnegative exponent of a power of two bounding `q`. -/
def ceilDyadicExponent (q : ℚ) : ℕ := if q ≤ 1 then 0 else (⌈q⌉₊ - 1).log2 + 1

theorem ceilDyadicExponent_spec {q : ℚ} (hq : 1 ≤ q) :
    q ≤ (2 : ℚ)^ceilDyadicExponent q ∧ (2 : ℚ)^ceilDyadicExponent q < 2*q := by
  by_cases h : q ≤ 1
  · rw [ceilDyadicExponent, if_pos h, pow_zero]
    exact ⟨h, by linarith⟩
  · let d := ⌈q⌉₊ - 1
    have hq₁ : 1 < q := lt_of_not_ge h
    have hN : 1 < ⌈q⌉₊ := (Nat.lt_ceil).mpr (by exact_mod_cast hq₁)
    have hd : 0 < d := by dsimp only [d]; omega
    have hN' : d+1 = ⌈q⌉₊ := by dsimp only [d]; omega
    have hLo : (d : ℚ) < q := by
      apply Nat.lt_ceil.mp
      omega
    rw [ceilDyadicExponent, if_neg h]
    change q ≤ (2 : ℚ)^(d.log2+1) ∧ (2 : ℚ)^(d.log2+1) < 2*q
    constructor
    · have hPow : d+1 ≤ 2^(d.log2+1) := Nat.lt_log2_self
      rw [hN'] at hPow
      exact (Nat.le_ceil q).trans (by exact_mod_cast hPow)
    · rw [pow_succ']
      have hPow : (2 : ℚ)^d.log2 ≤ d := by exact_mod_cast Nat.log2_self_le hd.ne'
      exact mul_lt_mul_of_pos_left (hPow.trans_lt hLo) (by norm_num)

theorem ceilDyadicExponent_minimal (q : ℚ) (k : ℕ) (hk : q ≤ (2 : ℚ)^k) :
    ceilDyadicExponent q ≤ k := by
  by_cases h : q ≤ 1
  · simp [ceilDyadicExponent, h]
  · have hq : 1 ≤ q := (lt_of_not_ge h).le
    have h := (ceilDyadicExponent_spec hq).2
    by_contra! hK
    have hPow : (2 : ℚ)^(k+1) ≤ 2^ceilDyadicExponent q :=
      pow_le_pow_right₀ (by norm_num) hK
    rw [pow_succ'] at hPow
    linarith [mul_le_mul_of_nonneg_left hk (by norm_num : (0 : ℚ) ≤ 2)]

/-- Select the largest inverse power of two within the prescribed scale budget. -/
def floorDyadicScale (x : ℚ) : ℚ := (1 / 2)^ceilDyadicExponent (1/x)

theorem floorDyadicScale_spec {x : ℚ} (hx : 0 < x) (hx₁ : x ≤ 1) :
    x/2 < floorDyadicScale x ∧ floorDyadicScale x ≤ x := by
  let k := ceilDyadicExponent (1/x)
  have hInv : 1 ≤ 1/x := (le_div_iff₀ hx).mpr (by simpa only [one_mul] using hx₁)
  obtain ⟨hLo, hHi⟩ := ceilDyadicExponent_spec hInv
  have hk : (0 : ℚ) < 2^k := by positivity
  change x/2 < (1/2 : ℚ)^k ∧ (1/2 : ℚ)^k ≤ x
  rw [one_div_pow]
  constructor
  · apply (lt_div_iff₀ hk).mpr
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by norm_num : (0 : ℚ) < 2)]
    have h := (lt_div_iff₀ hx).mp (by simpa only [mul_one_div] using hHi : (2 : ℚ)^k < 2/x)
    linarith
  · apply (div_le_iff₀ hk).mpr
    have h := (div_le_iff₀ hx).mp hLo
    simpa only [mul_comm] using h

end QMA1D

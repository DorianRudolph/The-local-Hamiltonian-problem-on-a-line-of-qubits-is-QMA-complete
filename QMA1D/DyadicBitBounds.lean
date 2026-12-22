import QMA1D.ReductionPrecision
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Floor

/-! Computable rational rounding and bit widths for the precision budgets. -/

namespace QMA1D

/-- Rational arithmetic implementation of the ordinary downward dyadic rounding. -/
def roundDyadicRat (bits : ℕ) (q : ℚ) : ℚ :=
  (⌊(2 : ℚ)^bits * q⌋ : ℚ) / 2^bits

/-- Rational arithmetic implementation of rounding with a forced denominator. -/
def roundOddDyadicRat (bits : ℕ) (q : ℚ) : ℚ :=
  ((2 * ⌊(2 : ℚ)^bits * q / 2⌋ + 1 : ℤ) : ℚ) / 2^bits

theorem roundDyadicRat_eq (bits : ℕ) (q : ℚ) :
    roundDyadicRat bits q = roundDyadic bits (q : ℝ) := by
  have hCast : (((2 : ℚ)^bits * q : ℚ) : ℝ) = (2 : ℝ)^bits * (q : ℝ) := by push_cast; rfl
  simp only [roundDyadicRat, roundDyadic, ← hCast, Rat.floor_cast]

theorem roundOddDyadicRat_eq (bits : ℕ) (q : ℚ) :
    roundOddDyadicRat bits q = roundOddDyadic bits (q : ℝ) := by
  have hCast : (((2 : ℚ)^bits * q / 2 : ℚ) : ℝ) = (2 : ℝ)^bits * (q : ℝ) / 2 := by push_cast; rfl
  simp only [roundOddDyadicRat, roundOddDyadic, oddDyadicNumerator, ← hCast, Rat.floor_cast]

/-- At least `L` bits and a grid finer than a positive rational tolerance. -/
def sufficientDyadicBits (L : ℕ) (tolerance : ℚ) : ℕ :=
  L + tolerance.den.log2 + 1

theorem sufficientDyadicBits_ge (L : ℕ) (tolerance : ℚ) :
    L ≤ sufficientDyadicBits L tolerance := by unfold sufficientDyadicBits; omega

/-- The extra bits are bounded by the binary length of the tolerance denominator. -/
theorem sufficientDyadicBits_mesh (L : ℕ) {tolerance : ℚ} (ht : 0 < tolerance) :
    1 / (2 : ℚ) ^ sufficientDyadicBits L tolerance ≤ tolerance := by
  have hd : tolerance.den ≤ 2 ^ sufficientDyadicBits L tolerance := by
    calc
      _ ≤ 2 ^ (tolerance.den.log2 + 1) := by
        have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) tolerance.den
        exact (by simpa only [Nat.log2_eq_log_two, Nat.succ_eq_add_one] using h : _ < _).le
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold sufficientDyadicBits; omega)
  have hd₀ : (0 : ℚ) < tolerance.den := by exact_mod_cast tolerance.den_pos
  have hn : (0 : ℤ) < tolerance.num := by
    have ht' : (0 : ℚ) < (tolerance.num : ℚ) / (tolerance.den : ℚ) := by rwa [Rat.num_div_den]
    exact_mod_cast (div_pos_iff_of_pos_right hd₀).1 ht'
  have hn₁ : (1 : ℚ) ≤ tolerance.num := by exact_mod_cast (show (1 : ℤ) ≤ tolerance.num by omega)
  calc
    _ ≤ 1 / (tolerance.den : ℚ) := one_div_le_one_div_of_le hd₀ (by exact_mod_cast hd)
    _ ≤ (tolerance.num : ℚ) / (tolerance.den : ℚ) := div_le_div_of_nonneg_right hn₁ hd₀.le
    _ = tolerance := Rat.num_div_den tolerance

/-- Exact rational padding attains the supplied grid tolerance and the required denominator. -/
theorem rationalDyadicPadding (L : ℕ) {ρ q : ℚ} (hρ : 0 < ρ) :
    let bits := sufficientDyadicBits L ρ
    |roundOddDyadicRat bits q - q| ≤ ρ ∧ 2^L ≤ (roundOddDyadicRat bits q).den := by
  intro bits
  have hRound : |roundOddDyadicRat bits q - q| ≤ 1 / (2 : ℚ)^bits := by
    have h := roundOddDyadic_error bits (q : ℝ)
    rw [← roundOddDyadicRat_eq] at h
    apply Rat.cast_le (K := ℝ).mp
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using h
  refine ⟨hRound.trans (sufficientDyadicBits_mesh L hρ), ?_⟩
  rw [roundOddDyadicRat_eq, roundOddDyadic_den]
  exact Nat.pow_le_pow_right (by decide) (sufficientDyadicBits_ge L ρ)

end QMA1D

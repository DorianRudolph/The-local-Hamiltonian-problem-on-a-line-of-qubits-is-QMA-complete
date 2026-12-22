import QMA1D.XYZRounding
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Lemmas

/-! Exact outward decision-threshold rounding and odd-numerator dyadic padding. -/

namespace QMA1D

noncomputable section

private theorem roundDyadic_le (bits : ℕ) (x : ℝ) : (roundDyadic bits x : ℝ) ≤ x := by
  simp only [roundDyadic, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat]
  exact (div_le_iff₀ (by positivity)).2 (by rw [mul_comm]; exact Int.floor_le _)

/-- The lower decision threshold is rounded down and the upper one is rounded up. -/
def partIIDecisionThresholds (bits : ℕ) (ω α a b : ℝ) : ℚ × ℚ :=
  (roundDyadic bits (ω + α * a + α * (b - a) / 4),
    -roundDyadic bits (-(ω + α * b - α * (b - a) / 4)))

/-- The allocated errors and one dyadic unit preserve the yes and no promises and their separation. -/
theorem partIIDecisionThresholds_spec (bits : ℕ) {ω α a b Ein Eout : ℝ}
    (hα : 0 < α) (hab : a < b)
    (hbits : 1 / (2 : ℝ)^bits ≤ α * (b - a) / 32)
    (hError : |Eout - ω - α * Ein| ≤ 3 * α * (b - a) / 16) :
    let T := partIIDecisionThresholds bits ω α a b
    (Ein ≤ a → Eout ≤ (T.1 : ℝ)) ∧ (b ≤ Ein → (T.2 : ℝ) ≤ Eout) ∧
      α * (b - a) / 2 ≤ (T.2 : ℝ) - (T.1 : ℝ) := by
  intro T
  let A := ω + α * a + α * (b - a) / 4
  let B := ω + α * b - α * (b - a) / 4
  have hA := roundDyadic_error bits A
  have hB := roundDyadic_error bits (-B)
  obtain ⟨hAL, _⟩ := abs_le.mp hA
  obtain ⟨hBL, _⟩ := abs_le.mp hB
  have hAD := roundDyadic_le bits A
  have hBD := roundDyadic_le bits (-B)
  obtain ⟨hLower, hUpper⟩ := abs_le.mp hError
  have hgap := mul_pos hα (sub_pos.mpr hab)
  dsimp only [T, partIIDecisionThresholds, Rat.cast_neg]
  change (Ein ≤ a → Eout ≤ (roundDyadic bits A : ℝ)) ∧
    (b ≤ Ein → -(roundDyadic bits (-B) : ℝ) ≤ Eout) ∧
    α * (b - a) / 2 ≤ -(roundDyadic bits (-B) : ℝ) - (roundDyadic bits A : ℝ)
  dsimp only [A, B] at *
  refine ⟨?_, ?_, ?_⟩
  · intro h
    linarith [mul_le_mul_of_nonneg_left h hα.le]
  · intro h
    linarith [mul_le_mul_of_nonneg_left h hα.le]
  · linarith

def oddDyadicNumerator (bits : ℕ) (x : ℝ) : ℤ :=
  2 * ⌊(2 : ℝ)^bits * x / 2⌋ + 1

/-- Round to the midpoint of the containing two-step interval of the dyadic grid. -/
def roundOddDyadic (bits : ℕ) (x : ℝ) : ℚ :=
  (oddDyadicNumerator bits x : ℚ) / 2^bits

theorem roundOddDyadic_error (bits : ℕ) (x : ℝ) :
    |(roundOddDyadic bits x : ℝ) - x| ≤ 1 / (2 : ℝ)^bits := by
  let d : ℝ := 2^bits
  have hd : 0 < d := by dsimp [d]; positivity
  let y := d * x / 2
  have hl := Int.floor_le y
  have hu := Int.lt_floor_add_one y
  simp only [roundOddDyadic, oddDyadicNumerator, Rat.cast_div, Rat.cast_intCast,
    Rat.cast_pow, Rat.cast_ofNat, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
  change |(2 * (⌊y⌋ : ℝ) + 1) / d - x| ≤ 1 / d
  have hA : (2 * (⌊y⌋ : ℝ) + 1) / d - x =
      (2 * (⌊y⌋ : ℝ) + 1 - x * d) / d := by
    field_simp
  rw [hA, abs_div, abs_of_pos hd, div_le_div_iff_of_pos_right hd]
  apply abs_le.mpr
  dsimp only [y] at hl hu
  constructor <;> linarith [mul_comm d x]

/-- The denominator after reduction is exactly the requested dyadic denominator. -/
theorem roundOddDyadic_den (bits : ℕ) (x : ℝ) : (roundOddDyadic bits x).den = 2^bits := by
  let k := oddDyadicNumerator bits x
  have hOdd : Odd k := ⟨⌊(2 : ℝ)^bits * x / 2⌋, by simp only [k, oddDyadicNumerator]⟩
  have hC : Nat.Coprime k.natAbs 2 := Nat.coprime_two_right.mpr (Int.natAbs_odd.mpr hOdd)
  have h := Rat.den_div_eq_of_coprime (a := k) (b := ((2^bits : ℕ) : ℤ))
    (by positivity) (by simpa only [Int.natAbs_natCast] using hC.pow_right bits)
  have hPow : (((2^bits : ℕ) : ℤ) : ℚ) = (2 : ℚ)^bits := by
    push_cast
    rfl
  rw [hPow] at h
  exact Int.ofNat_inj.mp h

/-- The padded coefficient meets the error allowance and has denominator at least 2^L. -/
theorem roundOddDyadic_padding {L bits : ℕ} {ρ x y : ℝ} (hL : L ≤ bits)
    (hApprox : |x - y| ≤ ρ / 2) (hGrid : 1 / (2 : ℝ)^bits ≤ ρ / 2) :
    |(roundOddDyadic bits x : ℝ) - y| ≤ ρ ∧ 2^L ≤ (roundOddDyadic bits x).den := by
  constructor
  · calc
      _ = |((roundOddDyadic bits x : ℝ) - x) + (x - y)| := by congr 1 <;> ring
      _ ≤ |(roundOddDyadic bits x : ℝ) - x| + |x - y| := abs_add_le _ _
      _ ≤ ρ / 2 + ρ / 2 := add_le_add ((roundOddDyadic_error bits x).trans hGrid) hApprox
      _ = ρ := by ring
  · rw [roundOddDyadic_den]
    exact Nat.pow_le_pow_right (by decide) hL

end

end QMA1D

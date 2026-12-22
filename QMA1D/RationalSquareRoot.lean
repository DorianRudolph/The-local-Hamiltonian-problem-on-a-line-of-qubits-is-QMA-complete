import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Sqrt
import QMA1D.RationalArithmeticBits

/-! Dyadic square-root approximation by one integer division and integer square root. -/

namespace QMA1D

/-- Compute the dyadic numerator of the lower square-root bracket. -/
def rationalSqrtIndex (x : ℚ) (p : ℕ) : ℕ := Nat.sqrt ((x.num.natAbs * 2^(2*p)) / x.den)

def rationalSqrtDyadic (x : ℚ) (p : ℕ) : ℚ := (rationalSqrtIndex x p : ℚ) / 2^p

theorem rationalSqrtDyadic_interval {x : ℚ} (hx : 0 ≤ x) (p : ℕ) :
    (rationalSqrtDyadic x p : ℝ) ≤ Real.sqrt (x : ℝ) ∧
      Real.sqrt (x : ℝ) < (rationalSqrtDyadic x p : ℝ) + 1 / 2^p := by
  let d := x.den
  let u := x.num.natAbs * 2^(2*p)
  let z := rationalSqrtIndex x p
  have hd : 0 < d := x.den_pos
  have hD : 0 < (d : ℝ) := by exact_mod_cast hd
  have h₂ : (0 : ℝ) < 2^p := by positivity
  have hxR : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have hNum : (x.num.natAbs : ℝ) = x.num := by
    have h := Rat.num_nonneg.mpr hx
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) (Int.natAbs_of_nonneg h)
  have hu : (u : ℝ) / d = (x : ℝ) * (2 : ℝ)^(2*p) := by
    dsimp only [u, d]
    rw [Nat.cast_mul, hNum, Nat.cast_pow, Nat.cast_ofNat, Rat.cast_def]
    ring
  have hLo : z^2 * d ≤ u := (Nat.le_div_iff_mul_le hd).mp (Nat.sqrt_le' (u/d))
  have hHi : u < (z+1)^2 * d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_sqrt' (u/d))
  have hlo : (z : ℝ)^2 ≤ (x : ℝ) * (2 : ℝ)^(2*p) := by
    rw [← hu, le_div_iff₀ hD]
    exact_mod_cast hLo
  have hhi : (x : ℝ) * (2 : ℝ)^(2*p) < ((z : ℝ)+1)^2 := by
    rw [← hu, div_lt_iff₀ hD]
    exact_mod_cast hHi
  have hCast : (rationalSqrtDyadic x p : ℝ) = (z : ℝ) / 2^p := by
    simp only [rationalSqrtDyadic, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat, z]
  have hPower : (2 : ℝ)^(2*p) = ((2 : ℝ)^p)^2 := by rw [Nat.mul_comm, pow_mul]
  rw [hCast, ← add_div]
  constructor
  · apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hxR, div_pow, div_le_iff₀ (sq_pos_of_pos h₂), ← hPower]
    exact hlo
  · apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hxR, div_pow, lt_div_iff₀ (sq_pos_of_pos h₂), ← hPower]
    exact hhi

theorem rationalSqrtDyadic_error {x : ℚ} (hx : 0 ≤ x) (p : ℕ) :
    |(rationalSqrtDyadic x p : ℝ) - Real.sqrt (x : ℝ)| < 1 / 2^p := by
  obtain ⟨hl, hh⟩ := rationalSqrtDyadic_interval hx p
  rw [abs_of_nonpos (sub_nonpos.mpr hl)]
  linarith

/-- The scaled dividend and the resulting dyadic numerator have at most `b+2p` bits. -/
theorem rationalSqrtIndex_magnitude {x : ℚ} {b : ℕ} (hx : RatFitsBits b x) (p : ℕ) :
    x.num.natAbs * 2^(2*p) < 2^(b+2*p) ∧ rationalSqrtIndex x p < 2^(b+2*p) := by
  have h : x.num.natAbs * 2^(2*p) < 2^(b+2*p) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right hx.1 (Nat.pow_pos (by decide))
  exact ⟨h, (Nat.sqrt_le_self _).trans_lt ((Nat.div_le_self _ _).trans_lt h)⟩

end QMA1D

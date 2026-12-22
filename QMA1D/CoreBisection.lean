import QMA1D.CoreGroundSpace
import Mathlib.Data.Rat.Lemmas

/-! Compute the isolated core energy with exact integer bisection. -/

namespace QMA1D

/-- Multiply the cubic at t/d by d cubed so comparisons can use integers. -/
def coreScaledCubic (t d : ℤ) : ℤ := t^3 - 2*t^2*d - 20*t*d^2 + 24*d^3

/-- The left endpoint numerator on the grid with denominator 2^p. -/
def coreBisectionIndex : ℕ → ℤ
  | 0 => -5
  | p + 1 =>
    let mid := 2 * coreBisectionIndex p + 1
    if coreScaledCubic mid ((2 : ℤ)^(p+1)) ≤ 0 then mid else mid - 1

/-- Approximate the core ground energy by its lower dyadic bracket. -/
def coreGroundDyadic (p : ℕ) : ℚ := (coreBisectionIndex p : ℚ) / 2^p

private theorem coreCubic_strictOnLeft {x y : ℝ} (hx : x ≤ -4) (hy : y ≤ -4) (hxy : x < y) :
    coreCubic x < coreCubic y := by
  have hx₂ : 16 ≤ x^2 := by
    have h := mul_nonneg_of_nonpos_of_nonpos (show x + 4 ≤ 0 by linarith) (show x - 4 ≤ 0 by linarith)
    nlinarith
  have hy₂ : 16 ≤ y^2 := by
    have h := mul_nonneg_of_nonpos_of_nonpos (show y + 4 ≤ 0 by linarith) (show y - 4 ≤ 0 by linarith)
    nlinarith
  have hxy₂ : 16 ≤ x*y := by nlinarith [mul_nonneg (show 0 ≤ -x - 4 by linarith) (show 0 ≤ -y by linarith)]
  have hFactor : 0 < y^2 + x*y + x^2 - 2*(y+x) - 20 := by linarith
  have h : coreCubic y - coreCubic x = (y-x)*(y^2 + x*y + x^2 - 2*(y+x) - 20) := by
    unfold coreCubic
    ring
  rw [← sub_pos, h]
  exact mul_pos (sub_pos.mpr hxy) hFactor

private theorem coreScaledCubic_cast (t d : ℤ) (hd : (d : ℝ) ≠ 0) :
    (coreScaledCubic t d : ℝ) = (d : ℝ)^3 * coreCubic ((t : ℝ) / d) := by
  unfold coreScaledCubic coreCubic
  push_cast
  field_simp

/-- The computed interval contains the exact core energy, and both endpoints stay in the
fixed monotonicity interval. Its width is exactly one mesh at every iteration. -/
theorem coreBisectionIndex_bracket (p : ℕ) :
    let a : ℝ := (coreBisectionIndex p : ℝ) / 2^p;
    let b : ℝ := ((coreBisectionIndex p : ℝ) + 1) / 2^p;
    -5 ≤ a ∧ a ≤ coreGroundLevel ∧ coreGroundLevel ≤ b ∧ b ≤ -4 := by
  induction p with
  | zero =>
    have h := coreGroundLevel_spec.1
    norm_num [coreBisectionIndex]
    exact ⟨h.1.le, h.2.le⟩
  | succ p ih =>
    let k := coreBisectionIndex p
    let a : ℝ := (k : ℝ) / 2^p
    let b : ℝ := ((k : ℝ) + 1) / 2^p
    let t : ℤ := 2 * k + 1
    let d : ℤ := 2^(p+1)
    let m : ℝ := (t : ℝ) / (d : ℝ)
    change -5 ≤ a ∧ a ≤ coreGroundLevel ∧ coreGroundLevel ≤ b ∧ b ≤ -4 at ih
    obtain ⟨ha, haE, hEb, hb⟩ := ih
    have hD : (0 : ℝ) < d := by dsimp only [d]; push_cast; positivity
    have hm : m = (a + b) / 2 := by
      dsimp only [m, a, b, d, t]
      push_cast
      rw [pow_succ]
      ring
    have hAB : a ≤ b := haE.trans hEb
    have ham : a ≤ m := by linarith
    have hmb : m ≤ b := by linarith
    have hm4 : m ≤ -4 := hmb.trans hb
    have hE4 : coreGroundLevel ≤ -4 := coreGroundLevel_spec.1.2.le
    have hRoot := coreGroundLevel_spec.2.1
    have hScaled := coreScaledCubic_cast t d hD.ne'
    have hMidSuccessor : ((t : ℝ) + 1) / (2 : ℝ)^(p+1) = b := by
      dsimp only [t, b]
      push_cast
      rw [pow_succ]
      ring
    have hMidPredecessor : ((t - 1 : ℤ) : ℝ) / (2 : ℝ)^(p+1) = a := by
      dsimp only [t, a]
      push_cast
      rw [pow_succ]
      ring
    have hMid : (t : ℝ) / (2 : ℝ)^(p+1) = m := by simp only [m, d, Int.cast_pow, Int.cast_ofNat]
    change -5 ≤ (coreBisectionIndex (p+1) : ℝ) / 2^(p+1) ∧
      (coreBisectionIndex (p+1) : ℝ) / 2^(p+1) ≤ coreGroundLevel ∧
      coreGroundLevel ≤ ((coreBisectionIndex (p+1) : ℝ) + 1) / 2^(p+1) ∧
      ((coreBisectionIndex (p+1) : ℝ) + 1) / 2^(p+1) ≤ -4
    rw [show coreBisectionIndex (p+1) = if coreScaledCubic t d ≤ 0 then t else t-1 from rfl]
    by_cases h : coreScaledCubic t d ≤ 0
    · have hNonpos : coreCubic m ≤ 0 := by
        have h' : (coreScaledCubic t d : ℝ) ≤ 0 := by exact_mod_cast h
        rw [hScaled] at h'
        by_contra! hPositive
        exact (not_lt_of_ge h') (mul_pos (pow_pos hD _) hPositive)
      have hE : m ≤ coreGroundLevel := by
        by_contra! h'
        have hCmp := coreCubic_strictOnLeft hE4 hm4 h'
        linarith
      rw [if_pos h, hMid, hMidSuccessor]
      exact ⟨ha.trans ham, hE, hEb, hb⟩
    · have hPos : 0 < coreCubic m := by
        have h' : 0 < (coreScaledCubic t d : ℝ) := by exact_mod_cast (lt_of_not_ge h)
        rw [hScaled, mul_pos_iff_of_pos_left (pow_pos hD _)] at h'
        exact h'
      have hE : coreGroundLevel ≤ m := by
        by_contra! h'
        have hCmp := coreCubic_strictOnLeft hm4 hE4 h'
        linarith
      rw [if_neg h, hMidPredecessor]
      have hPlus : ((↑(t - 1) : ℝ) + 1) / (2 : ℝ)^(p+1) = m := by push_cast; rw [sub_add_cancel, hMid]
      rw [hPlus]
      exact ⟨ha, haE, hE, hm4⟩

theorem coreGroundDyadic_error (p : ℕ) :
    |(coreGroundDyadic p : ℝ) - coreGroundLevel| ≤ 1 / (2 : ℝ)^p := by
  have hCast : (coreGroundDyadic p : ℝ) = (coreBisectionIndex p : ℝ) / (2 : ℝ)^p := by
    simp only [coreGroundDyadic, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat]
  obtain ⟨_, hA, hB, _⟩ := coreBisectionIndex_bracket p
  rw [hCast, abs_of_nonpos (sub_nonpos.mpr hA)]
  rw [add_div] at hB
  linarith

/-- Every bisection numerator fits within p + 3 magnitude bits. -/
theorem coreBisectionIndex_magnitude (p : ℕ) :
    (coreBisectionIndex p).natAbs < (2 : ℕ)^(p+3) := by
  let k := coreBisectionIndex p
  have hD : 0 < (2 : ℝ)^p := by positivity
  obtain ⟨hLo, _, _, hHi⟩ := coreBisectionIndex_bracket p
  have hLo' : (-5 : ℝ) * (2 : ℝ)^p ≤ (k : ℝ) := (le_div_iff₀ hD).mp hLo
  have hHi' : (k : ℝ) + 1 ≤ (-4 : ℝ) * (2 : ℝ)^p := (div_le_iff₀ hD).mp hHi
  have hNeg : (k : ℝ) ≤ 0 := by linarith
  have hAbs : |(k : ℝ)| ≤ 5 * (2 : ℝ)^p := by rw [abs_of_nonpos hNeg]; linarith
  have hAbs' : |k| ≤ (5 : ℤ) * 2^p := by exact_mod_cast hAbs
  rw [Int.abs_eq_natAbs] at hAbs'
  have hNat : k.natAbs ≤ 5 * (2 : ℕ)^p := by exact_mod_cast hAbs'
  refine hNat.trans_lt ?_
  rw [pow_add, mul_comm ((2 : ℕ)^p) ((2 : ℕ)^3)]
  exact Nat.mul_lt_mul_of_pos_right (by decide : 5 < (2 : ℕ)^3) (Nat.pow_pos (by decide : 0 < 2))

end QMA1D

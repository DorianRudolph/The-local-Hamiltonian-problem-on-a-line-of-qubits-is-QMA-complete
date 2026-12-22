import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! Quadratically convergent rational evaluation of the inverse square root near identity. -/

namespace QMA1D

/-- Newton–Schulz iterates for the inverse square root, initialized at one. -/
def inverseSqrtNewton {K : Type*} [Field K] (x : K) : ℕ → K
  | 0 => 1
  | k+1 =>
    let y := inverseSqrtNewton x k
    y * (3 - x*y^2) / 2

theorem inverseSqrtNewton_residual_step (x : ℝ) (k : ℕ) :
    let u := 1 - x * (inverseSqrtNewton x k)^2
    1 - x * (inverseSqrtNewton x (k+1))^2 = u^2 * (3+u) / 4 := by
  intro u
  rw [inverseSqrtNewton]
  dsimp only [u]
  ring

theorem inverseSqrtNewton_residual (x : ℝ) (hLo : (1 / 2 : ℝ) ≤ x) (hHi : x ≤ 3 / 2) (k : ℕ) :
    |1 - x * (inverseSqrtNewton x k)^2| ≤ (1 / 2 : ℝ)^(2^k) ∧
      0 < inverseSqrtNewton x k := by
  induction k with
  | zero =>
    simp only [inverseSqrtNewton, pow_zero, pow_one, one_pow, mul_one]
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, zero_lt_one⟩
  | succ k ih =>
    let u := 1 - x * (inverseSqrtNewton x k)^2
    let r := (1 / 2 : ℝ)^(2^k)
    have hr : r ≤ 1 / 2 := by
      conv_rhs => rw [← pow_one (1 / 2 : ℝ)]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.one_le_two_pow)
    have hAbs : |u| ≤ 1 / 2 := ih.1.trans hr
    have hUlow := (abs_le.mp hAbs).1
    have hUhigh := (abs_le.mp hAbs).2
    have hFac : 0 ≤ (3+u)/4 := by linarith
    have hFac' : (3+u)/4 ≤ 1 := by linarith
    constructor
    · rw [inverseSqrtNewton_residual_step]
      change |u^2 * (3+u) / 4| ≤ _
      rw [mul_div_assoc, abs_of_nonneg (mul_nonneg (sq_nonneg u) hFac)]
      calc
        _ ≤ u^2 := mul_le_of_le_one_right (sq_nonneg _) hFac'
        _ = |u|^2 := (sq_abs u).symm
        _ ≤ r^2 := pow_le_pow_left₀ (abs_nonneg _) ih.1 _
        _ = _ := by dsimp only [r]; rw [← pow_mul, Nat.pow_succ]
    · rw [inverseSqrtNewton]
      have hStep : 0 < 3 - x * (inverseSqrtNewton x k)^2 := by
        change -(1 / 2 : ℝ) ≤ 1 - x * (inverseSqrtNewton x k)^2 at hUlow
        linarith
      exact div_pos (mul_pos ih.2 hStep) (by norm_num)

/-- For a normalized positive input the real approximation has a doubly exponential error. -/
theorem inverseSqrtNewton_error (x : ℝ) (hLo : (1 / 2 : ℝ) ≤ x) (hHi : x ≤ 3 / 2) (k : ℕ) :
    |inverseSqrtNewton x k - (Real.sqrt x)⁻¹| ≤ 2 * (1 / 2 : ℝ)^(2^k) := by
  obtain ⟨hResidual, hY⟩ := inverseSqrtNewton_residual x hLo hHi k
  let g := Real.sqrt x
  let y := inverseSqrtNewton x k
  change 0 < y at hY
  have hx : 0 < x := by linarith
  have hg : 0 < g := Real.sqrt_pos.mpr hx
  have hg₂ : g^2 = x := Real.sq_sqrt hx.le
  have hgₗ : 1 / 2 ≤ g := by
    by_contra! h
    nlinarith [mul_self_lt_mul_self hg.le h]
  have hInv : g⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ hg]
    linarith
  have hFactor : (y - g⁻¹) * (g * (1 + g*y)) = -(1-x*y^2) := by
    rw [← hg₂]
    field_simp [ne_of_gt hg]
    ring
  have hDen : 0 < g * (1 + g*y) := by positivity
  have hDenLe : g ≤ g * (1 + g*y) := by nlinarith [mul_nonneg hg.le hY.le]
  have h := congrArg abs hFactor
  rw [abs_mul, abs_of_pos hDen, abs_neg] at h
  change |y - g⁻¹| ≤ _
  calc
    _ = |1-x*y^2| / (g * (1 + g*y)) := (eq_div_iff hDen.ne').2 h
    _ ≤ |1-x*y^2| / g := div_le_div_of_nonneg_left (abs_nonneg _) hg hDenLe
    _ ≤ (1 / 2 : ℝ)^(2^k) * 2 := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hResidual hInv (inv_nonneg.mpr hg.le) (by positivity)
    _ = _ := mul_comm _ _

/-- A logarithmic number of iterations suffices for a prescribed dyadic precision. -/
theorem inverseSqrtNewton_dyadic_error (x : ℝ) (hLo : (1 / 2 : ℝ) ≤ x) (hHi : x ≤ 3 / 2) (p : ℕ) :
    |inverseSqrtNewton x ((p+1).log2 + 1) - (Real.sqrt x)⁻¹| ≤ (1 / 2 : ℝ)^p := by
  refine (inverseSqrtNewton_error x hLo hHi _).trans ?_
  have hPow : p+1 ≤ 2^((p+1).log2+1) := (show p+1 < 2^((p+1).log2+1) from Nat.lt_log2_self).le
  have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hPow
  calc
    _ ≤ 2 * (1 / 2 : ℝ)^(p+1) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by rw [pow_succ]; ring

end QMA1D

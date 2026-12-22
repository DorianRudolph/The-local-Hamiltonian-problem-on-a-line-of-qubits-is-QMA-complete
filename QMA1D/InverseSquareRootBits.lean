import QMA1D.InverseSquareRootNewton
import QMA1D.RationalArithmeticBits

/-! Polynomial operand bounds for rational inverse-square-root approximation. -/

namespace QMA1D

theorem inverseSqrtNewton_ratCast (x : ℚ) (k : ℕ) :
    ((inverseSqrtNewton x k : ℚ) : ℝ) = inverseSqrtNewton (x : ℝ) k := by
  induction k with
  | zero => simp [inverseSqrtNewton]
  | succ k ih => simp only [inverseSqrtNewton, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_pow,
      Rat.cast_ofNat, ih]

theorem inverseSqrtNewton_ratFitsBits {x : ℚ} {b : ℕ} (hx : RatFitsBits b x) (k : ℕ) :
    RatFitsBits ((b+5)*4^k) (inverseSqrtNewton x k) := by
  have hOne : RatFitsBits 2 (1 : ℚ) := by unfold RatFitsBits; decide
  have hThree : RatFitsBits 2 (3 : ℚ) := by unfold RatFitsBits; decide
  have hTwoInv : RatFitsBits 2 ((2 : ℚ)⁻¹) := by
    norm_num [RatFitsBits, Rat.inv_natCast_num, Rat.inv_natCast_den]
  induction k with
  | zero =>
    rw [inverseSqrtNewton]
    exact ratFitsBits_mono (by simp) hOne
  | succ k ih =>
    let m := (b+5)*4^k
    have hm : b+5 ≤ m := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    have hy : RatFitsBits m (inverseSqrtNewton x k) := ih
    rw [inverseSqrtNewton, div_eq_mul_inv, pow_two]
    refine ratFitsBits_mono ?_ (ratFitsBits_mul (ratFitsBits_mul hy
      (ratFitsBits_sub hThree (ratFitsBits_mul hx (ratFitsBits_mul hy hy)))) hTwoInv)
    rw [pow_succ, ← Nat.mul_assoc]
    change m+(2+(b+(m+m))+1)+2 ≤ m*4
    omega

/-- Achieving `p` binary places in the inverse square root uses rationals with at
most `4 (b+5) (p+1)^2` magnitude bits. -/
theorem inverseSqrtNewton_rat_dyadic_error {x : ℚ} (hLo : (1 / 2 : ℝ) ≤ x) (hHi : (x : ℝ) ≤ 3 / 2)
    {b : ℕ} (hx : RatFitsBits b x) (p : ℕ) :
    let y := inverseSqrtNewton x ((p+1).log2+1)
    |(y : ℝ) - (Real.sqrt x)⁻¹| ≤ (1 / 2 : ℝ)^p ∧ RatFitsBits (4*(b+5)*(p+1)^2) y := by
  intro y
  constructor
  · dsimp only [y]
    rw [inverseSqrtNewton_ratCast]
    exact inverseSqrtNewton_dyadic_error _ hLo hHi p
  · refine ratFitsBits_mono ?_ (inverseSqrtNewton_ratFitsBits hx _)
    have hK : 2^((p+1).log2+1) ≤ 2*(p+1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ ((Nat.le_log2 (by omega : p+1 ≠ 0)).mp le_rfl)
    have hK₂ : (2^((p+1).log2+1))^2 ≤ (2*(p+1))^2 := Nat.pow_le_pow_left hK _
    have hId : 4^((p+1).log2+1) = (2^((p+1).log2+1))^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; rfl
    rw [hId]
    calc
      _ ≤ (b+5) * (2*(p+1))^2 := Nat.mul_le_mul_left _ hK₂
      _ = _ := by ring

end QMA1D

import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic

/-! A common-denominator evaluation of the finite Neumann series with linear operand lengths. -/

namespace QMA1D

open Matrix

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Store the integer matrix and the next power of the common denominator. -/
def integerNeumannState (Q : Matrix ι ι ℤ) (d : ℕ) : ℕ → Matrix ι ι ℤ × ℤ
  | 0 => (0, 1)
  | k + 1 =>
    let (S, D) := integerNeumannState Q d k
    (D • (1 : Matrix ι ι ℤ) + Q * S, (d : ℤ) * D)

theorem integerNeumannState_den (Q : Matrix ι ι ℤ) (d k : ℕ) :
    (integerNeumannState Q d k).2 = (d : ℤ)^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (d : ℤ) * (integerNeumannState Q d k).2 = _
    rw [ih, pow_succ']

private def rationalNeumannState (Q : Matrix ι ι ℚ) : ℕ → Matrix ι ι ℚ
  | 0 => 0
  | k + 1 => 1 + Q * rationalNeumannState Q k

private theorem rationalNeumannState_eq_sum (Q : Matrix ι ι ℚ) (k : ℕ) :
    rationalNeumannState Q k = ∑ j ∈ Finset.range k, Q^j := by
  induction k with
  | zero => simp [rationalNeumannState]
  | succ k ih =>
    rw [rationalNeumannState, ih, Finset.sum_range_succ', Matrix.mul_sum]
    simp only [pow_succ', pow_zero, add_comm]

/-- The recurrence evaluates exactly the first `k` powers of the rational matrix `Q/d`. -/
theorem integerNeumannState_correct (Q : Matrix ι ι ℤ) {d : ℕ} (hd : 0 < d) (k : ℕ) :
    (d : ℚ) • ((integerNeumannState Q d k).1.map (Int.castRingHom ℚ)) =
      (d : ℚ)^k • ∑ j ∈ Finset.range k, (((d : ℚ)⁻¹) • (Q.map (Int.castRingHom ℚ)))^j := by
  let R := ((d : ℚ)⁻¹) • (Q.map (Int.castRingHom ℚ))
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hR : Q.map (Int.castRingHom ℚ) = (d : ℚ) • R := by
    dsimp only [R]
    rw [smul_smul, mul_inv_cancel₀ hdQ, one_smul]
  change _ = (d : ℚ)^k • ∑ j ∈ Finset.range k, R^j
  rw [← rationalNeumannState_eq_sum]
  induction k with
  | zero => simp [integerNeumannState, rationalNeumannState]
  | succ k ih =>
    let S := (integerNeumannState Q d k).1
    change (d : ℚ) • (((integerNeumannState Q d k).2 • (1 : Matrix ι ι ℤ) + Q * S).map
      (Int.castRingHom ℚ)) = _
    rw [integerNeumannState_den, Matrix.map_add _ (map_add _), Matrix.map_mul,
      Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _)]
    change (d : ℚ) • (((↑((d : ℤ)^k) : ℚ) • (1 : Matrix ι ι ℚ)) + Q.map (Int.castRingHom ℚ) *
      S.map (Int.castRingHom ℚ)) = _
    push_cast
    rw [rationalNeumannState, smul_add, smul_add, smul_smul, ← pow_succ', ← Matrix.mul_smul, ih, hR,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, pow_succ]

/-- Matrix entries in the common-denominator recurrence grow at most geometrically in
the iteration count. Consequently their binary lengths grow linearly. -/
theorem integerNeumannState_entry_bound (Q : Matrix ι ι ℤ) (d M : ℕ)
    (hQ : ∀ i j, (Q i j).natAbs ≤ M) (k : ℕ) :
    ∀ i j, ((integerNeumannState Q d k).1 i j).natAbs ≤ (1+d+Fintype.card ι*M)^k := by
  let B := 1+d+Fintype.card ι*M
  induction k with
  | zero => simp [integerNeumannState]
  | succ k ih =>
    intro i j
    let S := (integerNeumannState Q d k).1
    have hOne : ((1 : Matrix ι ι ℤ) i j).natAbs ≤ 1 := by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    have hDen : d^k ≤ B^k := Nat.pow_le_pow_left (by dsimp only [B]; omega) _
    have hSum : (∑ l, Q i l * S l j).natAbs ≤ Fintype.card ι * (M * B^k) := by
      refine (Int.natAbs_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _ : ι, M * B^k := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [Int.natAbs_mul]
          exact Nat.mul_le_mul (hQ i l) (ih l j)
        _ = _ := by simp
    change ((integerNeumannState Q d k).2 * (1 : Matrix ι ι ℤ) i j + ∑ l, Q i l * S l j).natAbs ≤ B^(k+1)
    rw [integerNeumannState_den]
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    calc
      _ ≤ B^k * 1 + Fintype.card ι * (M * B^k) := Nat.add_le_add (Nat.mul_le_mul hDen hOne) hSum
      _ = (1 + Fintype.card ι * M) * B^k := by ring
      _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_right _ (by dsimp only [B]; omega)

/-- A fixed bound `2^p` on the denominator, size and matrix entries gives a linear
bound in the number of iterations on the required integer magnitudes. -/
theorem integerNeumannState_operand_bits (Q : Matrix ι ι ℤ) (d p k : ℕ)
    (hd : d ≤ 2^p) (hN : Fintype.card ι ≤ 2^p) (hQ : ∀ i j, (Q i j).natAbs ≤ 2^p) :
    (integerNeumannState Q d k).2.natAbs ≤ 2^(p*k) ∧
    ∀ i j, ((integerNeumannState Q d k).1 i j).natAbs ≤ 2^((2*p+2)*k) := by
  constructor
  · rw [integerNeumannState_den, Int.natAbs_pow, Int.natAbs_natCast, pow_mul]
    exact Nat.pow_le_pow_left hd _
  · intro i j
    refine (integerNeumannState_entry_bound Q d (2^p) hQ k i j).trans ?_
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    have hP : 1 ≤ (2 : ℕ)^p := Nat.one_le_two_pow
    have hPP : 2^p ≤ (2 : ℕ)^(2*p) := Nat.pow_le_pow_right (by decide) (by omega)
    have hprod : Fintype.card ι*2^p ≤ (2 : ℕ)^(2*p) := by
      rw [two_mul, pow_add]
      exact Nat.mul_le_mul_right _ hN
    rw [pow_add]
    omega

end

end QMA1D

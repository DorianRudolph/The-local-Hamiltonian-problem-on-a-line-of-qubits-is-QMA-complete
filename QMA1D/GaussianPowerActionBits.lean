import QMA1D.GaussianNeumannBits

/-! Operand sizes for repeated fixed-dimensional Gaussian integer products. -/

namespace QMA1D

open Matrix

theorem gaussianPowerAction_operand_bits {n m : ℕ} (A : Matrix (Fin n) (Fin n) GaussianInt)
    (B : Matrix (Fin n) (Fin m) GaussianInt) (p q : ℕ) (hn : n≤2^p)
    (hA : ∀ i j, gaussianIntegerMagnitude (A i j)≤2^p)
    (hB : ∀ i j, gaussianIntegerMagnitude (B i j)≤2^q) (k : ℕ) :
    ∀ i j, gaussianIntegerMagnitude (eagerMatrixPowerAction A B k i j)≤2^(q+2*p*k) := by
  induction k with
  | zero =>
    simpa only [eagerMatrixPowerAction,mul_zero,add_zero] using hB
  | succ k ih =>
    intro i j
    rw [eagerMatrixPowerAction,eagerFiniteMatrix_apply,Matrix.mul_apply]
    refine (gaussianIntegerMagnitude_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin n, 2^p*2^(q+2*p*k) := Finset.sum_le_sum fun l _ =>
        (gaussianIntegerMagnitude_mul_le _ _).trans (Nat.mul_le_mul (hA i l) (ih l j))
      _ = n*(2^p*2^(q+2*p*k)) := by simp
      _ ≤ (2^p)*(2^p*2^(q+2*p*k)) := Nat.mul_le_mul_right _ hn
      _ = _ := by
        rw [← pow_add,← pow_add]
        congr 1
        ring

end QMA1D

import QMA1D.RationalArithmeticBits
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Fixed-dimensional exact linear solves have linearly bounded operand lengths. -/

namespace QMA1D

open Matrix

theorem ratFitsBits_finset_product {ι : Type*} (s : Finset ι) (f : ι → ℚ) (p : ℕ)
    (h : ∀ i ∈ s, RatFitsBits p (f i)) : RatFitsBits (1 + s.card*p) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.card_empty, zero_mul, add_zero, Finset.prod_empty]; unfold RatFitsBits; decide
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.prod_insert hi]
    have hProd := ratFitsBits_mul (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [Nat.add_mul, one_mul]
    convert hProd using 1
    omega

theorem ratFitsBits_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (p : ℕ)
    (h : ∀ i ∈ s, RatFitsBits p (f i)) : RatFitsBits (1 + s.card*(p+1)) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.card_empty, zero_mul, add_zero, Finset.sum_empty]; unfold RatFitsBits; decide
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.sum_insert hi]
    have hSum := ratFitsBits_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [Nat.add_mul, one_mul]
    convert hSum using 1
    omega

def rationalDeterminantBits (n p : ℕ) : ℕ := 1 + n.factorial*(n*p+2)

theorem ratFitsBits_det {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℚ) (p : ℕ)
    (hA : ∀ i j, RatFitsBits p (A i j)) : RatFitsBits (rationalDeterminantBits (Fintype.card ι) p) A.det := by
  classical
  have hTerm (σ : Equiv.Perm ι) : RatFitsBits (1 + Fintype.card ι*p)
      (Equiv.Perm.sign σ • ∏ i, A (σ i) i) := by
    have hProd := ratFitsBits_finset_product Finset.univ (fun i => A (σ i) i) p (fun i _ => hA (σ i) i)
    rw [Finset.card_univ] at hProd
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · simpa only [h, one_smul] using hProd
    · rw [h, Units.neg_smul, one_smul]
      exact ratFitsBits_neg hProd
  rw [Matrix.det_apply]
  have hSum := ratFitsBits_finset_sum Finset.univ _ _ (fun σ _ => hTerm σ)
  rw [Finset.card_univ, Fintype.card_perm] at hSum
  convert hSum using 1
  unfold rationalDeterminantBits
  rw [show 1 + Fintype.card ι * p + 1 = Fintype.card ι*p+2 by omega]

/-- Each entry of the exact rational inverse has a uniform linear bit bound for fixed dimension. -/
theorem ratFitsBits_matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℚ) (p : ℕ)
    (hp : 1 ≤ p) (hA : ∀ i j, RatFitsBits p (A i j)) (hDet : A.det ≠ 0) (i j : ι) :
    RatFitsBits (2 * rationalDeterminantBits (Fintype.card ι) p) (A⁻¹ i j) := by
  have hEntry (u v : ι) : RatFitsBits p (A.updateRow j (Pi.single i 1) u v) := by
    have hOne : RatFitsBits 1 (1 : ℚ) := by unfold RatFitsBits; decide
    have hZero : RatFitsBits 1 (0 : ℚ) := by unfold RatFitsBits; decide
    by_cases hu : u = j
    · subst u
      rw [Matrix.updateRow_self]
      by_cases hv : v = i
      · subst v; rw [Pi.single_eq_same]; exact ratFitsBits_mono hp hOne
      · rw [Pi.single_eq_of_ne hv]; exact ratFitsBits_mono hp hZero
    · rw [Matrix.updateRow_ne hu]
      exact hA u v
  have hD := ratFitsBits_det A p hA
  have hC := ratFitsBits_det (A.updateRow j (Pi.single i 1)) p hEntry
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply, two_mul]
  exact ratFitsBits_mul (ratFitsBits_inv hD hDet) hC

end QMA1D

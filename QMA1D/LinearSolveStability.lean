import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Perturbing the entries of an invertible interpolation system preserves its inverse bounds. -/

namespace QMA1D

open scoped Ring

section

variable {R : Type*} [NormedRing R] [CompleteSpace R]

/-- The resolvent identity bounds the change in the inverse, also for noncommuting matrices. -/
theorem ringInverse_stability {A B : R} (hA : IsUnit A)
    (hNear : ‖A⁻¹ʳ‖ * ‖A-B‖ ≤ (1/2 : ℝ)) :
    IsUnit B ∧ ‖B⁻¹ʳ‖ ≤ 2*‖A⁻¹ʳ‖ ∧ ‖B⁻¹ʳ - A⁻¹ʳ‖ ≤ 2*‖A⁻¹ʳ‖^2*‖A-B‖ := by
  let X := A⁻¹ʳ * (A-B)
  have hX : ‖X‖ < 1 := (norm_mul_le _ _).trans_lt (hNear.trans_lt (by norm_num))
  have hAXB : A * (1-X) = B := by
    change A * (1 - A⁻¹ʳ * (A-B)) = B
    rw [mul_sub, mul_one, ← mul_assoc, Ring.mul_inverse_cancel _ hA, one_mul, sub_sub_cancel]
  have hB : IsUnit B := hAXB ▸ hA.mul (isUnit_one_sub_of_norm_lt_one hX)
  have hDiff : B⁻¹ʳ - A⁻¹ʳ = A⁻¹ʳ * (A-B) * B⁻¹ʳ := by
    symm
    rw [mul_sub, sub_mul, Ring.inverse_mul_cancel _ hA, one_mul, mul_assoc A⁻¹ʳ B B⁻¹ʳ,
      Ring.mul_inverse_cancel _ hB, mul_one]
  have hDiffNorm : ‖B⁻¹ʳ - A⁻¹ʳ‖ ≤ (‖A⁻¹ʳ‖ * ‖A-B‖) * ‖B⁻¹ʳ‖ := by
    rw [hDiff]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  have hNorm : ‖B⁻¹ʳ‖ ≤ 2 * ‖A⁻¹ʳ‖ := by
    have hTri : ‖B⁻¹ʳ‖ ≤ ‖B⁻¹ʳ - A⁻¹ʳ‖ + ‖A⁻¹ʳ‖ := by
      calc
        _ = ‖(B⁻¹ʳ - A⁻¹ʳ) + A⁻¹ʳ‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    have h := hTri.trans
      (add_le_add (hDiffNorm.trans (mul_le_mul_of_nonneg_right hNear (norm_nonneg _))) (le_refl ‖A⁻¹ʳ‖))
    linarith
  refine ⟨hB, hNorm, hDiffNorm.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hNorm (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)

end

open scoped Matrix.Norms.L2Operator

/-- A stable interpolation system can be solved from an approximate matrix and right-hand
side with explicit amplification of the two input errors. -/
theorem matrix_solve_stability {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A B : Matrix ι ι ℂ} (hA : IsUnit A) (hNear : ‖A⁻¹‖ * ‖A-B‖ ≤ (1/2 : ℝ))
    (u v : Matrix ι κ ℂ) :
    IsUnit B ∧ ‖B⁻¹ * v - A⁻¹ * u‖ ≤ 2*‖A⁻¹‖*(‖v-u‖ + ‖A⁻¹‖*‖A-B‖*‖u‖) := by
  have hAinv : A⁻¹ʳ = A⁻¹ := (Matrix.inv_eq_left_inv (Ring.inverse_mul_cancel _ hA)).symm
  have hNear' : ‖A⁻¹ʳ‖ * ‖A-B‖ ≤ (1/2 : ℝ) := by
    rw [hAinv]
    exact hNear
  obtain ⟨hB, hBN, hInv⟩ := ringInverse_stability hA hNear'
  have hBinv : B⁻¹ʳ = B⁻¹ := (Matrix.inv_eq_left_inv (Ring.inverse_mul_cancel _ hB)).symm
  rw [hBinv, hAinv] at hBN hInv
  refine ⟨hB, ?_⟩
  have hD : B⁻¹ * v - A⁻¹ * u = B⁻¹ * (v-u) + (B⁻¹ - A⁻¹) * u := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    abel
  calc
    _ = ‖B⁻¹ * (v-u) + (B⁻¹ - A⁻¹) * u‖ := congrArg norm hD
    _ ≤ ‖B⁻¹ * (v-u)‖ + ‖(B⁻¹ - A⁻¹) * u‖ := norm_add_le _ _
    _ ≤ (2*‖A⁻¹‖)*‖v-u‖ + (2*‖A⁻¹‖^2*‖A-B‖)*‖u‖ := by
      exact add_le_add ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hBN (norm_nonneg _)))
        ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hInv (norm_nonneg _)))
    _ = _ := by ring

end QMA1D

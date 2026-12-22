import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The finite Neumann-series error used to evaluate a response inverse to a prescribed precision. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- Truncating the normalized geometric series gives a remainder equal to the last power
times the inverse. -/
theorem inverseNeumann_remainder {α : Type*} [Fintype α] [DecidableEq α]
    (D : Matrix α α ℂ) (hD : IsUnit D) (b : ℂ) (n : ℕ) :
    let T := 1 - b⁻¹ • D
    D⁻¹ - b⁻¹ • (∑ j ∈ Finset.range n, T^j) = T^n * D⁻¹ := by
  intro T
  let S := ∑ j ∈ Finset.range n, T^j
  have hD₁ : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det D).1 hD)
  have hT : 1 - T = b⁻¹ • D := by dsimp only [T]; exact sub_sub_cancel _ _
  have hG : S * (1 - T) = 1 - T^n := geom_sum_mul_neg T n
  have hS : b⁻¹ • S = (1 - T^n) * D⁻¹ := by
    calc
      _ = (S * (1 - T)) * D⁻¹ := by
        rw [hT, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hD₁, Matrix.mul_one]
      _ = _ := congrArg (· * D⁻¹) hG
  change D⁻¹ - b⁻¹ • S = _
  rw [hS, Matrix.sub_mul, Matrix.one_mul, sub_sub_cancel]

/-- A contraction bound on the normalized operator gives geometric decay of the inverse
approximation error after each sparse matrix multiplication. -/
theorem inverseNeumann_error {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (D : Matrix α α ℂ) (hD : IsUnit D) (b : ℂ)
    {q : ℝ} (hq : ‖1 - b⁻¹ • D‖ ≤ q) (n : ℕ) :
    let T := 1 - b⁻¹ • D
    ‖D⁻¹ - b⁻¹ • (∑ j ∈ Finset.range n, T^j)‖ ≤ q^n * ‖D⁻¹‖ := by
  intro T
  rw [inverseNeumann_remainder D hD b n]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  refine mul_le_mul_of_nonneg_right ((norm_pow_le T n).trans ?_) (norm_nonneg _)
  exact pow_le_pow_left₀ (norm_nonneg _) hq _

/-- Per-step evaluation error in a contractive iteration increases the total error by at most
the evaluation tolerance divided by one minus the contraction factor. -/
theorem inexactContraction_error (err : ℕ → ℝ) {q η : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (hη : 0 ≤ η) (hStep : ∀ n : ℕ, err (n + 1) ≤ q * err n + η) (n : ℕ) :
    err n ≤ q^n * err 0 + η / (1 - q) := by
  have hDen : 0 < 1 - q := sub_pos.mpr hq₁
  induction n with
  | zero =>
    simp only [pow_zero, one_mul]
    exact le_add_of_nonneg_right (div_nonneg hη hDen.le)
  | succ n ih =>
    calc
      _ ≤ q * err n + η := hStep n
      _ ≤ q * (q^n * err 0 + η / (1 - q)) + η :=
        add_le_add (mul_le_mul_of_nonneg_left ih hq) (le_refl η)
      _ = _ := by
        rw [pow_succ']
        field_simp <;> ring

end

end QMA1D

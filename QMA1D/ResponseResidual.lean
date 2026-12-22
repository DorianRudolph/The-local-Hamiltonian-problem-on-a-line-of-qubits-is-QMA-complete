import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! The inverse-action residual and the transfer from dyadic physical inputs. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- The Hermitian response estimator from an approximate inverse-action matrix. -/
def responseGramEstimator {ι κ : Type*} [Fintype ι]
    (D : Matrix ι ι ℂ) (B X : Matrix ι κ ℂ) : Matrix κ κ ℂ :=
  Bᴴ * X + Xᴴ * B - Xᴴ * D * X

/-- The estimator's error is quadratic in the inverse-action residual. -/
theorem responseGram_residual {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (hD : D.IsHermitian) (hInv : IsUnit D.det) (B X : Matrix ι κ ℂ) :
    Bᴴ * D⁻¹ * B - responseGramEstimator D B X =
      (B - D * X)ᴴ * D⁻¹ * (B - D * X) := by
  have hBX : Bᴴ * D⁻¹ * (D * X) = Bᴴ * X := by
    rw [Matrix.mul_assoc Bᴴ, ← Matrix.mul_assoc D⁻¹ D, Matrix.nonsing_inv_mul D hInv, Matrix.one_mul]
  have hX : Xᴴ * D * D⁻¹ = Xᴴ := by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv D hInv, Matrix.mul_one]
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hD.eq, Matrix.sub_mul, hX, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_sub, hBX, ← Matrix.mul_assoc Xᴴ D X]
  unfold responseGramEstimator
  abel

theorem responseGram_residual_norm {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (D : Matrix ι ι ℂ) (hD : D.IsHermitian) (hInv : IsUnit D.det) (B X : Matrix ι κ ℂ) :
    ‖Bᴴ * D⁻¹ * B - responseGramEstimator D B X‖ ≤ ‖D⁻¹‖ * ‖B - D * X‖ ^ 2 := by
  rw [responseGram_residual D hD hInv B X]
  calc
    _ ≤ ‖(B - D * X)ᴴ * D⁻¹‖ * ‖B - D * X‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖(B - D * X)ᴴ‖ * ‖D⁻¹‖) * ‖B - D * X‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = _ := by rw [Matrix.l2_opNorm_conjTranspose]; ring

/-- The exact inverse difference for the physical and dyadic matrices. -/
theorem responseInverse_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D D₀ : Matrix ι ι ℂ) (hD : IsUnit D.det) (hD₀ : IsUnit D₀.det) :
    D⁻¹ - D₀⁻¹ = D⁻¹ * (D₀ - D) * D₀⁻¹ := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul D hD, Matrix.one_mul,
    Matrix.mul_assoc D⁻¹ D₀, Matrix.mul_nonsing_inv D₀ hD₀, Matrix.mul_one]

/-- Stability of the Gram response under perturbations of its operator and source columns. -/
theorem responseGram_input_error {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (D D₀ : Matrix ι ι ℂ) (hD : IsUnit D.det) (hD₀ : IsUnit D₀.det) (B B₀ : Matrix ι κ ℂ) :
    ‖Bᴴ * D⁻¹ * B - B₀ᴴ * D₀⁻¹ * B₀‖ ≤
      (‖B‖ + ‖B₀‖) * ‖D⁻¹‖ * ‖B - B₀‖ +
        ‖B₀‖ ^ 2 * ‖D⁻¹‖ * ‖D₀⁻¹‖ * ‖D - D₀‖ := by
  have hInv : ‖D⁻¹ - D₀⁻¹‖ ≤ ‖D⁻¹‖ * ‖D - D₀‖ * ‖D₀⁻¹‖ := by
    rw [responseInverse_sub D D₀ hD hD₀, norm_sub_rev D D₀]
    exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
  have hGram :
      Bᴴ * D⁻¹ * B - B₀ᴴ * D₀⁻¹ * B₀ =
        ((B - B₀)ᴴ * D⁻¹ * B + B₀ᴴ * D⁻¹ * (B - B₀)) +
        B₀ᴴ * (D⁻¹ - D₀⁻¹) * B₀ := by
    simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have normTriple (A : Matrix κ ι ℂ) (E : Matrix ι ι ℂ) (V : Matrix ι κ ℂ) :
      ‖A * E * V‖ ≤ ‖A‖ * ‖E‖ * ‖V‖ :=
    (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
  rw [hGram]
  calc
    _ ≤ ‖(B - B₀)ᴴ * D⁻¹ * B‖ + ‖B₀ᴴ * D⁻¹ * (B - B₀)‖ +
          ‖B₀ᴴ * (D⁻¹ - D₀⁻¹) * B₀‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
    _ ≤ ‖(B - B₀)ᴴ‖ * ‖D⁻¹‖ * ‖B‖ + ‖B₀ᴴ‖ * ‖D⁻¹‖ * ‖B - B₀‖ +
          ‖B₀ᴴ‖ * (‖D⁻¹‖ * ‖D - D₀‖ * ‖D₀⁻¹‖) * ‖B₀‖ := by
      exact add_le_add (add_le_add (normTriple _ _ _) (normTriple _ _ _))
        ((normTriple _ _ _).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hInv (norm_nonneg _)) (norm_nonneg _)))
    _ = _ := by simp only [Matrix.l2_opNorm_conjTranspose]; ring

end
end QMA1D

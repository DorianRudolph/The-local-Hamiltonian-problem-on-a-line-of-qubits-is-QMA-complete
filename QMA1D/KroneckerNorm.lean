import QMA1D.MatrixOperatorNorm
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Operator-norm bounds for operators acting on separate site factors. -/

namespace QMA1D

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {ι κ ρ μ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ] [Fintype μ]

private theorem operatorNorm_vector_sq_le [DecidableEq κ]
    (A : Matrix ι κ ℂ) (v : κ → ℂ) : vecNormSq (A.mulVec v) ≤ opNorm A ^ 2 * vecNormSq v := by
  have h := opNorm_mulVec_le A v
  have hs := (sq_le_sq₀ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans h)).mpr h
  rwa [Real.sq_sqrt (vecNormSq_nonneg _), mul_pow, Real.sq_sqrt (vecNormSq_nonneg _)] at hs

private theorem vecNormSq_product {X Y : Type*} [Fintype X] [Fintype Y] (v : X × Y → ℂ) :
    vecNormSq v = ∑ x, vecNormSq (fun y => v (x, y)) := by
  simp only [vecNormSq_sum_normSq, Fintype.sum_prod_type]

private theorem vecNormSq_product_right {X Y : Type*} [Fintype X] [Fintype Y] (v : X × Y → ℂ) :
    vecNormSq v = ∑ y, vecNormSq (fun x => v (x, y)) := by
  simp only [vecNormSq_sum_normSq, Fintype.sum_prod_type]
  exact Finset.sum_comm

omit [Fintype ρ] [Fintype μ] in
theorem operatorNorm_one_kronecker_le {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    [Nonempty κ] [DecidableEq κ] (A : Matrix ι κ ℂ) :
    opNorm ((1 : Matrix σ σ ℂ) ⊗ₖ A) ≤ opNorm A := by
  apply opNorm_le_of_unit_bound
  intro v hv
  have hrow (r : σ) (i : ι) : (((1 : Matrix σ σ ℂ) ⊗ₖ A).mulVec v) (r, i) =
      A.mulVec (fun j => v (r, j)) i := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, ite_mul]
  rw [Real.sqrt_le_iff]
  refine ⟨operatorNorm_nonneg _, ?_⟩
  rw [vecNormSq_product (((1 : Matrix σ σ ℂ) ⊗ₖ A).mulVec v)]
  simp only [hrow]
  rw [← mul_one (opNorm A ^ 2), ← hv, vecNormSq_product v, Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ => operatorNorm_vector_sq_le A (fun j => v (r, j))

omit [Fintype ρ] [Fintype μ] in
theorem operatorNorm_kronecker_one_le {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    [Nonempty κ] [DecidableEq κ] (A : Matrix ι κ ℂ) :
    opNorm (A ⊗ₖ (1 : Matrix σ σ ℂ)) ≤ opNorm A := by
  apply opNorm_le_of_unit_bound
  intro v hv
  have hcol (i : ι) (r : σ) : ((A ⊗ₖ (1 : Matrix σ σ ℂ)).mulVec v) (i, r) =
      A.mulVec (fun j => v (j, r)) i := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, mul_ite, ite_mul]
  rw [Real.sqrt_le_iff]
  refine ⟨operatorNorm_nonneg _, ?_⟩
  rw [vecNormSq_product_right ((A ⊗ₖ (1 : Matrix σ σ ℂ)).mulVec v)]
  simp only [hcol]
  rw [← mul_one (opNorm A ^ 2), ← hv, vecNormSq_product_right v, Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ => operatorNorm_vector_sq_le A (fun j => v (j, r))

theorem operatorNorm_kronecker_le [DecidableEq κ] [DecidableEq ρ] [DecidableEq μ]
    [Nonempty κ] [Nonempty ρ] [Nonempty μ] (A : Matrix ι κ ℂ) (B : Matrix ρ μ ℂ) :
    opNorm (A ⊗ₖ B) ≤ opNorm A * opNorm B := by
  have h := Matrix.mul_kronecker_mul A (1 : Matrix κ κ ℂ) (1 : Matrix ρ ρ ℂ) B
  rw [Matrix.mul_one, Matrix.one_mul] at h
  rw [h]
  exact (operatorNorm_mul_le _ _).trans (mul_le_mul (operatorNorm_kronecker_one_le A)
    (operatorNorm_one_kronecker_le B) (operatorNorm_nonneg _) (operatorNorm_nonneg _))

omit [Fintype ρ] [Fintype μ] in
theorem operatorNorm_mul_isometric_proj_eq [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (P : Matrix ι ι ℂ) (W : Matrix ι κ ℂ) (hW : Wᴴ * W = 1) :
    opNorm (P * (W * Wᴴ)) = opNorm (P * W) := by
  have hWle : opNorm W ≤ 1 := by
    apply opNorm_le_of_unit_bound
    intro v hv
    have h : rayleigh (Wᴴ * W) v = vecNormSq (W.mulVec v) := by
      unfold rayleigh vecNormSq
      rw [← Matrix.mulVec_mulVec, innerVec_conjTranspose_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [← h, hW, rayleigh, Matrix.one_mulVec, ← vecNormSq, hv, Real.sqrt_one]
  have hWh : opNorm Wᴴ ≤ 1 := by
    rw [operatorNorm_eq_l2, Matrix.l2_opNorm_conjTranspose, ← operatorNorm_eq_l2]
    exact hWle
  rw [← Matrix.mul_assoc]
  apply le_antisymm
  · exact (operatorNorm_mul_le _ _).trans (mul_le_of_le_one_right (operatorNorm_nonneg _) hWh)
  · have heq : (P * W * Wᴴ) * W = P * W := by rw [Matrix.mul_assoc, hW, Matrix.mul_one]
    calc
      _ = opNorm ((P * W * Wᴴ) * W) := congrArg opNorm heq.symm
      _ ≤ _ := (operatorNorm_mul_le _ _).trans (mul_le_of_le_one_right (operatorNorm_nonneg _) hWle)

end
end QMA1D

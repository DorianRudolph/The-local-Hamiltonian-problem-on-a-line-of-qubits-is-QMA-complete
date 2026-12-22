import QMA1D.OperatorNorm
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Identification of the variational norm with the Euclidean operator norm. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

private theorem euclidean_norm_eq_sqrt_vecNormSq {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    ‖(EuclideanSpace.equiv ι ℂ).symm v‖ = Real.sqrt (vecNormSq v) := by
  rw [EuclideanSpace.norm_eq, vecNormSq_sum_normSq]
  simp only [Complex.sq_norm]
  rfl

theorem operatorNorm_eq_l2 {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [Nonempty κ] (A : Matrix ι κ ℂ) : opNorm A = ‖A‖ := by
  apply le_antisymm
  · apply opNorm_le_of_unit_bound
    intro v hv
    have h := Matrix.l2_opNorm_mulVec A ((EuclideanSpace.equiv κ ℂ).symm v)
    rw [euclidean_norm_eq_sqrt_vecNormSq, euclidean_norm_eq_sqrt_vecNormSq] at h
    change Real.sqrt (vecNormSq (A.mulVec v)) ≤ ‖A‖ * Real.sqrt (vecNormSq v) at h
    simpa only [hv, Real.sqrt_one, mul_one] using h
  · rw [Matrix.l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ (operatorNorm_nonneg A)
    intro x
    change ‖(EuclideanSpace.equiv ι ℂ).symm (A.mulVec x)‖ ≤ opNorm A * ‖x‖
    nth_rw 2 [← (EuclideanSpace.equiv κ ℂ).symm_apply_apply x]
    rw [euclidean_norm_eq_sqrt_vecNormSq, euclidean_norm_eq_sqrt_vecNormSq]
    exact opNorm_mulVec_le A x

theorem matrix_entry_norm_le_operatorNorm {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι κ ℂ) (i : ι) (j : κ) : ‖A i j‖ ≤ opNorm A := by
  let e : κ → ℂ := Pi.single j 1
  have he : vecNormSq e = 1 := by
    rw [vecNormSq_sum_normSq, Finset.sum_eq_single j]
    · simp [e]
    · intro k _ hkj
      simp [e, hkj]
    · simp
  calc
    _ = Real.sqrt (Complex.normSq (A i j)) := by rw [← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)]
    _ ≤ Real.sqrt (vecNormSq (A.mulVec e)) := by
      apply Real.sqrt_le_sqrt
      rw [vecNormSq_sum_normSq]
      simp only [e, Matrix.mulVec_single_one, Matrix.col_apply]
      exact Finset.single_le_sum (fun p _ => Complex.normSq_nonneg (A p j)) (Finset.mem_univ i)
    _ ≤ _ := by simpa only [he, Real.sqrt_one, mul_one] using opNorm_mulVec_le A e

end QMA1D

import QMA1D.ResponseSources
import QMA1D.SiteProductSupport

/-! A norm enclosure for the two copies of the rounded ground-basis encoding. -/

namespace QMA1D

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

private theorem response_kronecker_norm_le {m n p q : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    [DecidableEq n] [DecidableEq p] [DecidableEq q]
    [Nonempty n] [Nonempty p] [Nonempty q]
    (A : Matrix m n ℂ) (B : Matrix p q ℂ) :
    ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  simpa only [operatorNorm_eq_l2] using operatorNorm_kronecker_le A B

private theorem response_kronecker_copies_sub {m n p q : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    [DecidableEq n] [DecidableEq p] [DecidableEq m] [DecidableEq q]
    [Nonempty n] [Nonempty m] [Nonempty p] [Nonempty q]
    (A B : Matrix m n ℂ) (F : Matrix p q ℂ) (hF : ‖F‖ ≤ 1) :
    ‖A ⊗ₖ (F ⊗ₖ A) - B ⊗ₖ (F ⊗ₖ B)‖ ≤ (‖A‖ + ‖B‖) * ‖A - B‖ := by
  have hExpand : A ⊗ₖ (F ⊗ₖ A) - B ⊗ₖ (F ⊗ₖ B) =
      (A - B) ⊗ₖ (F ⊗ₖ A) + B ⊗ₖ (F ⊗ₖ (A - B)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply]
    ring
  have hOne (C : Matrix m n ℂ) : ‖F ⊗ₖ C‖ ≤ ‖C‖ :=
    (response_kronecker_norm_le F C).trans (mul_le_of_le_one_left (norm_nonneg _) hF)
  rw [hExpand]
  calc
    _ ≤ ‖(A - B) ⊗ₖ (F ⊗ₖ A)‖ + ‖B ⊗ₖ (F ⊗ₖ (A - B))‖ := norm_add_le _ _
    _ ≤ ‖A - B‖ * ‖A‖ + ‖B‖ * ‖A - B‖ :=
      add_le_add
        ((response_kronecker_norm_le _ _).trans (mul_le_mul_of_nonneg_left (hOne A) (norm_nonneg _)))
        ((response_kronecker_norm_le _ _).trans (mul_le_mul_of_nonneg_left (hOne (A - B)) (norm_nonneg _)))
    _ = _ := by ring

/-- A perturbation of the core basis affects only the two outer factors of the source map. -/
theorem responseSource_difference (W V : Matrix (SpinConfig 2 3) (Fin 2) ℂ) :
    ‖responseSource W - responseSource V‖ ≤ (‖W‖ + ‖V‖) * ‖W - V‖ := by
  have hMed : Nonempty ResponseMediatorExcited := ⟨responseSingleFlip 0⟩
  have hF : ‖responseFlipMatrix‖ ≤ 1 := by
    rw [← operatorNorm_eq_l2]
    exact operatorNorm_isometry_le_one _ responseFlipMatrix_isometry
  have hDiff : responseSource W - responseSource V =
      Matrix.reindex responseExcitedTripletEquiv.symm responseSourceColumnEquiv.symm
        (W ⊗ₖ (responseFlipMatrix ⊗ₖ W) - V ⊗ₖ (responseFlipMatrix ⊗ₖ V)) := rfl
  rw [hDiff, ← operatorNorm_eq_l2, operatorNorm_reindex, operatorNorm_eq_l2]
  exact response_kronecker_copies_sub W V responseFlipMatrix hF

end
end QMA1D

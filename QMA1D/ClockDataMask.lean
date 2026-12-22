import QMA1D.ClockPathUnitaryCoordinates

/-! Classical tests on a data basis give orthogonal projections on its amplitudes. -/

namespace QMA1D

open Matrix

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def clockDataMask (test : ι → Bool) : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  LinearMap.toContinuousLinearMap
    (Matrix.diagonal (fun i => if test i then (1:ℂ) else 0)).toEuclideanLin

theorem clockDataMask_apply (test : ι → Bool) (x : EuclideanSpace ℂ ι) (i : ι) :
    (clockDataMask test x) i=if test i then x i else 0 := by
  change ((Matrix.diagonal fun i => if test i then (1:ℂ) else 0).mulVec (WithLp.ofLp x)) i=_
  rw [Matrix.mulVec_diagonal]
  split <;> simp [*]

theorem clockDataMask_idempotent (test : ι → Bool) (x : EuclideanSpace ℂ ι) :
    clockDataMask test (clockDataMask test x)=clockDataMask test x := by
  ext i
  rw [clockDataMask_apply,clockDataMask_apply]
  split <;> simp

theorem clockDataMask_complement (test : ι → Bool) (x : EuclideanSpace ℂ ι) :
    x-clockDataMask test x=clockDataMask (fun i => !test i) x := by
  ext i
  simp only [PiLp.sub_apply,clockDataMask_apply]
  cases h : test i <;> simp [h]

theorem clockDataMask_norm_sq (test : ι → Bool) (x : EuclideanSpace ℂ ι) :
    ‖clockDataMask test x‖^2 = ∑ i, if test i then Complex.normSq (x i) else 0 := by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [clockDataMask_apply]
  split <;> simp [Complex.sq_norm]

theorem clockDataMask_norm_map_le (test : ι → Bool) (x : EuclideanSpace ℂ ι) :
    ‖clockDataMask test x‖≤‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [clockDataMask_norm_sq,EuclideanSpace.norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  split
  · rw [Complex.sq_norm]
  · exact sq_nonneg _

theorem clockDataMask_norm_le (test : ι → Bool) : ‖clockDataMask test‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  simpa only [one_mul] using clockDataMask_norm_map_le test

def clockDataMaskInBasis {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ) (test : κ → Bool) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  S.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
   ((clockDataMask test).comp S.toContinuousLinearEquiv.toContinuousLinearMap)

theorem clockDataMaskInBasis_norm_map {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ) (test : κ → Bool) (x : EuclideanSpace ℂ ι) :
    ‖clockDataMaskInBasis S test x‖=‖clockDataMask test (S x)‖ :=
  S.symm.norm_map _

theorem clockDataMaskInBasis_norm_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ) (test : κ → Bool) :
    ‖clockDataMaskInBasis S test‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw [clockDataMaskInBasis_norm_map,one_mul,← S.norm_map x]
  exact clockDataMask_norm_map_le _ _

end
end QMA1D

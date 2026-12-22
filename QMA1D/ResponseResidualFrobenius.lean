import QMA1D.ResponseCalibration

/-! A sum of integer squared components certifies the response residual norm. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

/-- The Euclidean operator norm is bounded by the square root of the sum of the
squared entry norms. -/
theorem response_operatorNorm_frobenius {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Nonempty n] (A : Matrix m n ℂ) :
    ‖A‖ ≤ Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) := by
  rw [← operatorNorm_eq_l2]
  apply opNorm_le_of_unit_bound
  intro v hv
  apply Real.sqrt_le_sqrt
  rw [vecNormSq_sum_normSq] at hv ⊢
  simp only [← Complex.sq_norm] at hv ⊢
  refine Finset.sum_le_sum fun i _ => ?_
  have hNorm : ‖(A.mulVec v) i‖ ≤ ∑ j, ‖A i j‖ * ‖v j‖ := by
    change ‖∑ j, A i j * v j‖ ≤ _
    simpa only [norm_mul] using norm_sum_le Finset.univ (fun j => A i j * v j)
  calc
    _ ≤ (∑ j, ‖A i j‖ * ‖v j‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hNorm
    _ ≤ (∑ j, ‖A i j‖ ^ 2) * (∑ j, ‖v j‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by rw [hv, mul_one]

/-- The exact squared Frobenius norm numerator of the Gaussian-integer residual. -/
def responseIntegerFrobeniusSq {m n : Type*} [Fintype m] [Fintype n]
    (R : Matrix m n GaussianInt) : ℤ :=
  ∑ i, ∑ j, ((R i j).re ^ 2 + (R i j).im ^ 2)

private theorem response_frobenius_cast {m n : Type*} [Fintype m] [Fintype n]
    (R : Matrix m n GaussianInt) :
    (∑ i, ∑ j, ‖(R.map GaussianInt.toComplex) i j‖ ^ 2) = (responseIntegerFrobeniusSq R : ℝ) := by
  unfold responseIntegerFrobeniusSq
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.map_apply, Complex.sq_norm, GaussianInt.toComplex_def₂, Complex.normSq_apply]
  ring

/-- The squared numerator check (2^{544}) at squared denominator (2^{636})
implies the witness residual requirement (2^{-46}). -/
theorem responseResidualNorm_of_integer_frobenius {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Nonempty n] (R : Matrix m n GaussianInt)
    (hR : responseIntegerFrobeniusSq R ≤ (2 : ℤ)^544) :
    ‖((2 : ℂ)^318)⁻¹ • R.map GaussianInt.toComplex‖ ≤ 1 / (2 : ℝ)^46 := by
  have hInt : (responseIntegerFrobeniusSq R : ℝ) ≤ (2 : ℝ)^544 := by exact_mod_cast hR
  have hh : ‖R.map GaussianInt.toComplex‖ ≤ (2 : ℝ)^272 := by
    refine (response_operatorNorm_frobenius _).trans ?_
    rw [response_frobenius_cast]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rwa [← pow_mul]
  have hTwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [norm_smul, norm_inv, norm_pow, hTwo]
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by norm_num)

end QMA1D

import QMA1D.ResponseStencil
import QMA1D.ResponseNumericalSource
import QMA1D.ResponseResidualFrobenius
import QMA1D.ResponsePhysicalChart

/-! Integer arithmetic for the response residual and Gram estimator in witness coordinates. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- The dyadic operator numerator at denominator (2^{256}). -/
def responseNumericalOperatorNumerator : Matrix (Fin 65472) (Fin 65472) GaussianInt :=
  (2 : GaussianInt)^256 • responseIntegerStencil + (responseCertificateShiftNum : GaussianInt) • 1

/-- The integer residual at denominator (2^{318}) for a witness stored at denominator (2^{62}). -/
def responseWitnessResidualNumerator (X : Matrix (Fin 65472) (Fin 24) GaussianInt) :
    Matrix (Fin 65472) (Fin 24) GaussianInt :=
  (2 : GaussianInt)^62 • responseNumericalSourceNumerator - responseNumericalOperatorNumerator * X

/-- The integer Gram estimate at denominator (2^{380}). -/
def responseWitnessGramNumerator (X : Matrix (Fin 65472) (Fin 24) GaussianInt) :
    Matrix (Fin 24) (Fin 24) GaussianInt :=
  (2 : GaussianInt)^62 • (responseNumericalSourceNumeratorᴴ * X + Xᴴ * responseNumericalSourceNumerator) -
    Xᴴ * responseNumericalOperatorNumerator * X

noncomputable section

/-- Interpret the numerical witness as a complex matrix on the physical response space. -/
def responseNumericalWitness (X : Matrix (Fin 65472) (Fin 24) GaussianInt) :
    Matrix ResponseExcitedState (Fin 24) ℂ :=
  ((2 : ℂ)^62)⁻¹ • (X.map GaussianInt.toComplex).submatrix responseCertificateRowEquiv (fun j => j)

private theorem response_two_pow_nonzero (n : ℕ) : (2 : ℂ)^n ≠ 0 :=
  pow_ne_zero _ (by norm_num)

private theorem response_inv_pow_add (m n : ℕ) :
    ((2 : ℂ)^m)⁻¹ * ((2 : ℂ)^n)⁻¹ = ((2 : ℂ)^(m + n))⁻¹ := by
  rw [← mul_inv, pow_add]

private theorem response_inv_pow_cancel (m n : ℕ) :
    ((2 : ℂ)^(m + n))⁻¹ * (2 : ℂ)^n = ((2 : ℂ)^m)⁻¹ := by
  rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (response_two_pow_nonzero n), mul_one]

private theorem responseNumericalWitness_reindex (X : Matrix (Fin 65472) (Fin 24) GaussianInt) :
    (responseNumericalWitness X).submatrix responseCertificateRowEquiv.symm (fun j => j) =
      ((2 : ℂ)^62)⁻¹ • X.map GaussianInt.toComplex := by
  apply Matrix.ext
  intro i j
  simp only [responseNumericalWitness, Matrix.submatrix_apply, Matrix.smul_apply,
    Equiv.apply_symm_apply]

private theorem responseNumericalOperator_reindex :
    (responseDyadicHamiltonian responseCalibrationEnergy).submatrix responseCertificateRowEquiv.symm
      responseCertificateRowEquiv.symm =
      ((2 : ℂ)^256)⁻¹ • responseNumericalOperatorNumerator.map GaussianInt.toComplex := by
  let f := GaussianInt.toComplex
  rw [responseDyadicHamiltonian_reindex_stencil, responseNumericalOperatorNumerator,
    Matrix.map_add f (map_add f), Matrix.map_smul' f _ _ (map_mul f),
    Matrix.map_smul' f _ _ (map_mul f), Matrix.map_one f (map_zero f) (map_one f),
    smul_add, smul_smul, smul_smul]
  simp only [map_pow, map_ofNat, map_intCast, inv_mul_cancel₀ (response_two_pow_nonzero 256), one_smul,
    div_eq_mul_inv, mul_comm ((2 : ℂ)^256)⁻¹]
  rfl

private theorem response_residual_reindex {m m' n : Type*} [Fintype m] [Fintype m']
    (e : m' ≃ m) (D : Matrix m m ℂ) (B X : Matrix m n ℂ) :
    (B - D * X).submatrix e (fun j => j) =
      B.submatrix e (fun j => j) - D.submatrix e e * X.submatrix e (fun j => j) := by
  rw [Matrix.submatrix_mul_equiv]
  rfl

private theorem response_residual_scaled {m n : Type*} [Fintype m]
    (D : Matrix m m GaussianInt) (B X : Matrix m n GaussianInt) :
    ((2 : ℂ)^256)⁻¹ • B.map GaussianInt.toComplex -
      (((2 : ℂ)^256)⁻¹ • D.map GaussianInt.toComplex) *
        (((2 : ℂ)^62)⁻¹ • X.map GaussianInt.toComplex) =
    ((2 : ℂ)^318)⁻¹ • ((2 : GaussianInt)^62 • B - D * X).map GaussianInt.toComplex := by
  let f := GaussianInt.toComplex
  rw [Matrix.map_sub f (map_sub f), Matrix.map_smul' f _ _ (map_mul f),
    Matrix.map_mul (f := f), Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul, smul_smul]
  simp only [map_pow, map_ofNat, response_inv_pow_add 256 62, response_inv_pow_cancel 256 62]
  rfl

theorem responseWitnessResidualNumerator_correct (X : Matrix (Fin 65472) (Fin 24) GaussianInt) :
    Matrix.submatrix (responseDyadicSource -
        responseDyadicHamiltonian responseCalibrationEnergy * responseNumericalWitness X)
      responseCertificateRowEquiv.symm (fun j => j) =
      ((2 : ℂ)^318)⁻¹ • (responseWitnessResidualNumerator X).map GaussianInt.toComplex := by
  rw [response_residual_reindex, responseNumericalOperator_reindex, responseDyadicSource_reindex_numerical,
    responseNumericalWitness_reindex]
  exact response_residual_scaled _ _ _

private theorem response_estimator_reindex {m m' n : Type*} [Fintype m] [Fintype m']
    (e : m' ≃ m) (D : Matrix m m ℂ) (B X : Matrix m n ℂ) :
    responseGramEstimator D B X =
      responseGramEstimator (D.submatrix e e) (B.submatrix e (fun j => j)) (X.submatrix e (fun j => j)) := by
  simp only [responseGramEstimator, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  rfl

private theorem response_estimator_scale_terms {m n : Type*} [Fintype m]
    (s t : ℂ) (hs : star s = s) (ht : star t = t) (D : Matrix m m ℂ) (B X : Matrix m n ℂ) :
    responseGramEstimator (s • D) (s • B) (t • X) =
      (s * t) • (Bᴴ * X + Xᴴ * B) - (s * t * t) • (Xᴴ * D * X) := by
  simp only [responseGramEstimator, Matrix.conjTranspose_smul, hs, ht, Matrix.smul_mul, Matrix.mul_smul]
  module

private theorem response_gram_scaled {m n : Type*} [Fintype m]
    (D : Matrix m m GaussianInt) (B X : Matrix m n GaussianInt) :
    responseGramEstimator (((2 : ℂ)^256)⁻¹ • D.map GaussianInt.toComplex)
      (((2 : ℂ)^256)⁻¹ • B.map GaussianInt.toComplex)
      (((2 : ℂ)^62)⁻¹ • X.map GaussianInt.toComplex) =
    ((2 : ℂ)^380)⁻¹ •
      ((2 : GaussianInt)^62 • (Bᴴ * X + Xᴴ * B) - Xᴴ * D * X).map GaussianInt.toComplex := by
  let f := GaussianInt.toComplex
  have hStar : ∀ z, f (star z) = star (f z) := GaussianInt.toComplex_star
  rw [response_estimator_scale_terms _ _ (by simp) (by simp), Matrix.map_sub f (map_sub f),
    Matrix.map_smul' f _ _ (map_mul f), Matrix.map_add f (map_add f)]
  simp only [Matrix.map_mul (f := f), Matrix.conjTranspose_map f hStar, map_pow, map_ofNat,
    smul_sub, smul_smul, response_inv_pow_add 256 62, response_inv_pow_add 318 62,
    response_inv_pow_cancel 318 62]
  rfl

theorem responseWitnessGramNumerator_correct (X : Matrix (Fin 65472) (Fin 24) GaussianInt) :
    responseGramEstimator (responseDyadicHamiltonian responseCalibrationEnergy)
      responseDyadicSource (responseNumericalWitness X) =
      ((2 : ℂ)^380)⁻¹ • (responseWitnessGramNumerator X).map GaussianInt.toComplex := by
  rw [response_estimator_reindex responseCertificateRowEquiv.symm, responseNumericalOperator_reindex,
    responseDyadicSource_reindex_numerical, responseNumericalWitness_reindex]
  exact response_gram_scaled _ _ _

/-- The physical chart follows from two exact integer checks on the numerical witness. -/
theorem certifiedPhysicalResponseChart_of_integer_witness (X : Matrix (Fin 65472) (Fin 24) GaussianInt)
    (hResidual : responseIntegerFrobeniusSq (responseWitnessResidualNumerator X) ≤ (2 : ℤ)^544)
    (hGram : responseWitnessGramNumerator X = responseGramNumerator)
    (t : Fin 9 → ℝ) (ht : ‖t‖ ≤ responseChartTargetScale) :
    (∃! x, responseChartBox x ∧ responseQuadratic (responseGramForms responsePhysicalGram) x = t) ∧
      ∀ x, responseChartBox x → IsUnit (responseJacobian responseFree
        (responseGramForms responsePhysicalGram) x) := by
  refine certifiedPhysicalResponseChart_of_witness (responseNumericalWitness X) ?_ ?_ t ht
  · rw [responseWitnessGramNumerator_correct, hGram]
    apply Matrix.ext
    intro i j
    simp [responseGramApproximation, div_eq_mul_inv, mul_comm]
  · have hNorm := responseResidualNorm_of_integer_frobenius _ hResidual
    rw [← responseWitnessResidualNumerator_correct] at hNorm
    let R := responseDyadicSource -
      responseDyadicHamiltonian responseCalibrationEnergy * responseNumericalWitness X
    have hReindex : ‖R.submatrix responseCertificateRowEquiv.symm (fun j => j)‖ = ‖R‖ := by
      change ‖Matrix.reindex responseCertificateRowEquiv (Equiv.refl (Fin 24)) R‖ = ‖R‖
      rw [← operatorNorm_eq_l2, operatorNorm_reindex, operatorNorm_eq_l2]
    change ‖R‖ ≤ _
    rw [← hReindex]
    exact hNorm

end
end QMA1D

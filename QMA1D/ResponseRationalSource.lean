import QMA1D.ResponseRationalCoreBasis
import QMA1D.ResponseCanonicalChart
import QMA1D.ResponseRowOrder

/-! Computing the mediator source columns from the rational polar-basis approximation. -/

namespace QMA1D

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def responseRationalSourceFromBasis (W : Matrix (Fin 8) (Fin 2) GaussianRat) :
    Matrix (Fin 65472) (Fin 24) GaussianRat :=
  fun i j =>
    let v := responseExcitedTripletEquiv (responseCertificateRowEquiv.symm i)
    let c := responseSourceColumnEquiv j
    if v.2.1 = responseSingleFlip c.2.1 then
      W (responseSpinNumbering 3 v.1) c.1 * W (responseSpinNumbering 3 v.2.2) c.2.2
    else 0

def responseRationalSource (bits : ℕ) : Matrix (Fin 65472) (Fin 24) GaussianRat :=
  responseRationalSourceFromBasis (responseRationalCoreBasis bits)

private theorem responseRationalSource_exact (p : ℕ) :
    (responseRationalSource p).map gaussianRatComplex =
      (responseSource (responseSourceBasisReindex ((responseRationalCoreBasis p).map gaussianRatComplex))).submatrix
        responseCertificateRowEquiv.symm (fun j => j) := by
  apply Matrix.ext
  intro i j
  have hOrder (v : SpinConfig 2 3) : responseSpinNumbering 3 v = responseCoreBasis.symm v := by
    rw [← responseSpinNumbering_core (responseCoreBasis.symm v), Equiv.apply_symm_apply]
  change gaussianRatComplex (responseRationalSource p i j) = _
  simp only [responseRationalSource,responseRationalSourceFromBasis,Matrix.map_apply,responseSource,Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, responseFlipMatrix, responseSourceBasisReindex, Equiv.refl_apply]
  split_ifs with h
  · simp only [map_mul, one_mul, hOrder]
  · simp only [map_zero, zero_mul, mul_zero]

private theorem sourceBasisReindex_norm (V : Matrix (Fin 8) (Fin 2) ℂ) :
    ‖responseSourceBasisReindex V‖ = ‖V‖ := by
  change ‖Matrix.reindex responseCoreBasis (Equiv.refl (Fin 2)) V‖ = ‖V‖
  rw [← operatorNorm_eq_l2, operatorNorm_reindex, operatorNorm_eq_l2]

theorem responseRationalSource_error (p : ℕ) :
    ‖(responseRationalSource p).map gaussianRatComplex -
      responseCanonicalSource.submatrix responseCertificateRowEquiv.symm (fun j => j)‖ ≤
      3 * (1/(2 : ℝ)^p) := by
  let W := responseSourceBasisReindex responseCanonicalCoreBasis
  let V := responseSourceBasisReindex ((responseRationalCoreBasis p).map gaussianRatComplex)
  have hCoreNorm : ‖responseCanonicalCoreBasis‖ = 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self responseCanonicalCoreBasis
    rw [responseCanonicalCoreBasis_spec.1, norm_one] at h
    nlinarith [norm_nonneg responseCanonicalCoreBasis]
  have hNormW : ‖W‖ = 1 := (sourceBasisReindex_norm _).trans hCoreNorm
  have hDiff : ‖V-W‖ ≤ 1/(2 : ℝ)^p := by
    change ‖responseSourceBasisReindex
      ((responseRationalCoreBasis p).map gaussianRatComplex-responseCanonicalCoreBasis)‖ ≤ _
    rw [sourceBasisReindex_norm]
    exact responseRationalCoreBasis_error p
  have hNormV : ‖V‖ ≤ 2 := by
    have h := norm_add_le (V-W) W
    rw [sub_add_cancel,hNormW] at h
    have hd : 1/(2 : ℝ)^p ≤ 1 := by
      exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
    exact h.trans ((add_le_add (hDiff.trans hd) (le_refl 1)).trans_eq (by norm_num))
  rw [responseRationalSource_exact]
  change ‖Matrix.reindex responseCertificateRowEquiv (Equiv.refl (Fin 24)) (responseSource V - responseSource W)‖ ≤ _
  rw [← operatorNorm_eq_l2, operatorNorm_reindex, operatorNorm_eq_l2]
  exact (responseSource_difference V W).trans
    (mul_le_mul ((add_le_add hNormV hNormW.le).trans (by norm_num)) hDiff (norm_nonneg _) (by norm_num))

end QMA1D

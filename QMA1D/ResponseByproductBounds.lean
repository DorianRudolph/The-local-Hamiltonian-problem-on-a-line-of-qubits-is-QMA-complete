import QMA1D.ResponsePhysicalPairInteraction
import QMA1D.ResponsePauliDecomposition

/-! Uniform bounds for the second-order two-core response and its compensating one-core terms. -/

namespace QMA1D

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

/-- The normalized source columns make the mixed source no larger than the physical field. -/
theorem responseMixedSource_calibrated_norm_le (x : Fin 6 → ℂ) :
    ‖responseMixedSource responseCalibratedSource x‖ ≤ responseL1 (responseRealCoordinates x) := by
  let J := responsePairExcitedCode
  let W := referencePairGroundCode
  let V := referenceMediatorFieldLift (0 : Fin 1) x
  have hJ : ‖J‖ ≤ 1 :=
    (operatorNorm_eq_l2 J).symm.trans_le (operatorNorm_isometry_le_one J responsePairExcitedCode_isometry)
  have hW : ‖W‖ ≤ 1 :=
    (operatorNorm_eq_l2 W).symm.trans_le (operatorNorm_isometry_le_one W referencePairGroundCode_isometry)
  have hV : ‖V‖ ≤ ‖responseMediatorFields x‖ := by
    change ‖liftSite (ι := ReferenceBlockState (m := 1)) (Sum.inr 0) (responseMediatorFields x)‖ ≤ _
    simpa only [operatorNorm_eq_l2] using
      liftSite_norm_le (ι := ReferenceBlockState (m := 1)) (Sum.inr 0) (responseMediatorFields x)
  rw [← referencePairField_source]
  change ‖Jᴴ * (V * W)‖ ≤ _
  calc
    _ ≤ ‖Jᴴ‖ * ‖V * W‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖V * W‖ := by rw [Matrix.l2_opNorm_conjTranspose]; exact mul_le_of_le_one_left (norm_nonneg _) hJ
    _ ≤ ‖V‖ * ‖W‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖V‖ := mul_le_of_le_one_right (norm_nonneg _) hW
    _ ≤ _ := hV.trans (responseMediatorFields_norm_le x)

theorem responseLocalSecondOrder_norm_le (x : Fin 6 → ℂ) (hx : responseChartBox (responseRealCoordinates x)) :
    ‖responseLocalSecondOrder x‖ ≤ 64 := by
  let S := responseMixedSource responseCalibratedSource x
  let D := responseExcitedHamiltonian
  have hS : ‖S‖ ≤ 2 :=
    (responseMixedSource_calibrated_norm_le x).trans (responseChartBox_amplitude _ hx).1.le
  have hD : ‖D⁻¹‖ ≤ 16 := responseExcitedHamiltonian_inverse.2.trans (by norm_num)
  change ‖-(Sᴴ * D⁻¹ * S)‖ ≤ _
  rw [norm_neg]
  calc
    _ ≤ ‖Sᴴ * D⁻¹‖ * ‖S‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Sᴴ‖ * ‖D⁻¹‖) * ‖S‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (2 * 16 : ℝ) * 2 := by rw [Matrix.l2_opNorm_conjTranspose]; gcongr
    _ = _ := by norm_num

private theorem responseSinglePauli_isometry (a : Fin 4) :
    (responseSinglePauli a)ᴴ * responseSinglePauli a = 1 := by
  rw [responseSinglePauli_values]
  fin_cases a <;> ext i j : 1 <;> fin_cases i <;> fin_cases j <;>
    norm_num [pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply, Complex.star_def, Complex.I_sq]

private theorem responsePauliProduct_isometry (p : ResponsePauliPair) :
    (responsePauliProduct p)ᴴ * responsePauliProduct p = 1 := by
  rcases p with ⟨a, b⟩
  rw [responsePauliProduct_matrix, Matrix.conjTranspose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    responseSinglePauli_isometry, responseSinglePauli_isometry, Matrix.one_kronecker_one,
    Matrix.submatrix_one_equiv]

theorem responsePauliProduct_opNorm_le_one (p : ResponsePauliPair) : opNorm (responsePauliProduct p)≤1 :=
  operatorNorm_isometry_le_one _ (responsePauliProduct_isometry p)

private theorem responsePauliProductCoordinate_bound (A : Matrix (Fin 4) (Fin 4) ℂ) (p : ResponsePauliPair) :
    |(responsePauliProductCoordinate A p).re| ≤ ‖A‖ := by
  let P := responsePauliProduct p
  let B := P * A
  have hP : ‖P‖ ≤ 1 :=
    (operatorNorm_eq_l2 P).symm.trans_le (operatorNorm_isometry_le_one P (responsePauliProduct_isometry p))
  have hB : ‖B‖ ≤ ‖A‖ := (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hP)
  have hTrace : ‖B.trace‖ ≤ 4 * ‖B‖ := by
    calc
      _ ≤ ∑ j : Fin 4, ‖B j j‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin 4, ‖B‖ := Finset.sum_le_sum fun j _ =>
        (matrix_entry_norm_le_operatorNorm B j j).trans_eq (operatorNorm_eq_l2 B)
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ ‖responsePauliProductCoordinate A p‖ := Complex.abs_re_le_norm _
    _ = ‖B.trace‖ / 4 := by
      rw [responsePauliProductCoordinate_eq_trace, norm_div]
      norm_num [B, P]
    _ ≤ ‖A‖ := by linarith

private theorem responseSinglePauli_norm_le_one (a : Fin 4) : ‖responseSinglePauli a‖ ≤ 1 :=
  (operatorNorm_eq_l2 _).symm.trans_le (operatorNorm_isometry_le_one _ (responseSinglePauli_isometry a))

theorem responsePauliLeft_norm_le (A : Matrix (Fin 4) (Fin 4) ℂ) : ‖responsePauliLeft A‖ ≤ 3 * ‖A‖ := by
  unfold responsePauliLeft
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 3, ‖A‖ := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) (responseSinglePauli_norm_le_one _)).trans
        (responsePauliProductCoordinate_bound A _)
    _ = _ := by simp [nsmul_eq_mul]

theorem responsePauliRight_norm_le (A : Matrix (Fin 4) (Fin 4) ℂ) : ‖responsePauliRight A‖ ≤ 3 * ‖A‖ := by
  unfold responsePauliRight
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 3, ‖A‖ := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) (responseSinglePauli_norm_le_one _)).trans
        (responsePauliProductCoordinate_bound A _)
    _ = _ := by simp [nsmul_eq_mul]

end

end QMA1D

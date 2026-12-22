import QMA1D.ReferenceCanonicalFieldProgram
import QMA1D.LinearSolveStability
import QMA1D.SitePenaltyBounds
import Mathlib.Tactic.NoncommRing

/-! Continuity bounds for the rational three-control calibration matrix. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

noncomputable section

attribute [local irreducible] referenceCoreControl referenceCanonicalCore responseRationalCoreBasis

theorem referenceCoreControl_norm_le_one (a : PauliAxis) : ‖referenceCoreControl a‖≤1 := by
  let e := spinBasis 2 3
  let i : Fin 3 := if coreControlRight a then 2 else 0
  have h : referenceCoreControl a=embedSite i (pauliMat a) := by
    unfold referenceCoreControl
    change Matrix.reindex e.symm e.symm (Matrix.reindex e e (embedSite i (pauliMat a)))=_
    exact (Matrix.reindex e e).symm_apply_apply _
  rw [h,← liftSite_eq_embedSite,← operatorNorm_eq_l2]
  have hp : opNorm (pauliMat a)≤1 := (operatorNorm_eq_l2 _).trans_le (responsePauli_norm_le_one _)
  exact (liftSite_norm_le (ι := fun _ : Fin 3 => Fin 2) i (pauliMat a)).trans hp

theorem referenceRationalBasis_norm_difference (p : ℕ) :
    ‖responseSourceBasisReindex ((responseRationalCoreBasis p).map gaussianRatComplex)-referenceCanonicalCore‖≤
      1/(2 : ℝ)^p := by
  unfold referenceCanonicalCore
  let e := responseCoreBasis
  let f := Equiv.refl (Fin 2)
  change ‖Matrix.reindex e f ((responseRationalCoreBasis p).map gaussianRatComplex)-
    Matrix.reindex e f responseCanonicalCoreBasis‖≤_
  change ‖Matrix.reindexLinearEquiv ℂ ℂ e f ((responseRationalCoreBasis p).map gaussianRatComplex)-
    Matrix.reindexLinearEquiv ℂ ℂ e f responseCanonicalCoreBasis‖≤_
  rw [← map_sub,Matrix.coe_reindexLinearEquiv,← operatorNorm_eq_l2,operatorNorm_reindex,operatorNorm_eq_l2]
  exact responseRationalCoreBasis_error p

theorem referenceCoreCompression_difference (R S : Matrix (SpinConfig 2 3) (Fin 2) ℂ)
    (hR : ‖R‖≤2) (hS : ‖S‖≤1) (a : PauliAxis) :
    ‖matrixPullback R (referenceCoreControl a)-matrixPullback S (referenceCoreControl a)‖≤3*‖R-S‖ := by
  let A := referenceCoreControl a
  change ‖Rᴴ*A*R-Sᴴ*A*S‖≤_
  have hB : Rᴴ*A*R-Sᴴ*A*S=(R-S)ᴴ*A*R+Sᴴ*A*(R-S) := by
    rw [Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_sub]
    abel
  rw [hB]
  have hA : ‖A‖≤1 := referenceCoreControl_norm_le_one a
  have h₁ : ‖(R-S)ᴴ*A*R‖≤2*‖R-S‖ := by
    calc
      _ ≤ ‖(R-S)ᴴ*A‖*‖R‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖(R-S)ᴴ‖*‖A‖*‖R‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ ‖R-S‖*1*2 := by rw [Matrix.l2_opNorm_conjTranspose]; gcongr
      _ = _ := by ring
  have h₂ : ‖Sᴴ*A*(R-S)‖≤‖R-S‖ := by
    calc
      _ ≤ ‖Sᴴ*A‖*‖R-S‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖Sᴴ‖*‖A‖*‖R-S‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ 1*1*‖R-S‖ := by rw [Matrix.l2_opNorm_conjTranspose]; gcongr
      _ = _ := by ring
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem referenceRationalFieldMatrix_error (p : ℕ) (a b : PauliAxis) :
    |(referenceRationalFieldMatrix (responseRationalCoreBasis p) a b : ℝ)-referenceCanonicalFieldMatrix a b|≤
      3*(1/(2 : ℝ)^p) := by
  let R := responseSourceBasisReindex ((responseRationalCoreBasis p).map gaussianRatComplex)
  let S := referenceCanonicalCore
  have hN : ‖S‖≤1 := (operatorNorm_eq_l2 S).symm.trans_le
    (operatorNorm_isometry_le_one S referenceCanonicalCore_isometry)
  have he := referenceRationalBasis_norm_difference p
  have hR : ‖R‖≤2 := by
    have hTri := norm_add_le (R-S) S
    rw [sub_add_cancel] at hTri
    have hε : 1/(2 : ℝ)^p≤1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
    exact hTri.trans ((add_le_add (he.trans hε) hN).trans_eq (by norm_num))
  rw [referenceRationalFieldMatrix_exact,referenceCanonicalFieldMatrix,Matrix.of_apply]
  have hEq : (corePauliCoordinate a (matrixPullback R (referenceCoreControl b))).re -
      (corePauliCoordinate a (matrixPullback S (referenceCoreControl b))).re =
      (corePauliCoordinate a (matrixPullback R (referenceCoreControl b) -
        matrixPullback S (referenceCoreControl b))).re := by
    rw [map_sub,Complex.sub_re]
  change |(corePauliCoordinate a (matrixPullback R (referenceCoreControl b))).re -
    (corePauliCoordinate a (matrixPullback S (referenceCoreControl b))).re|≤_
  rw [hEq]
  exact (response_core_pauli_coordinate_bound _ a).trans
    ((referenceCoreCompression_difference R S hR hN b).trans (mul_le_mul_of_nonneg_left he (by norm_num)))

end
end QMA1D

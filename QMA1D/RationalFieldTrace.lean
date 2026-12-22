import QMA1D.ReferenceRationalByproductFields

/-! Read the scalar on the encoded core using the same rational compression as the fields. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def referenceRationalFieldTrace (W : Matrix (Fin 8) (Fin 2) GaussianRat) (f : PauliAxis → ℚ) : ℚ :=
  ∑ a : PauliAxis, f a*(referenceRationalControlCompression W a).trace.re/2

noncomputable section

private theorem trace_half_norm_bound (A : Matrix (Fin 2) (Fin 2) ℂ) : |(A.trace/2).re|≤‖A‖ := by
  have h (i : Fin 2) : ‖A i i‖≤‖A‖ :=
    (matrix_entry_norm_le_operatorNorm A i i).trans_eq (operatorNorm_eq_l2 A)
  simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_two]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_div,show ‖(2 : ℂ)‖=2 by norm_num]
  exact (div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add (h 0) (h 1))) (by norm_num)).trans_eq (by ring)

private theorem trace_half_difference (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    |(A.trace/2).re-(B.trace/2).re|≤‖A-B‖ := by
  rw [← Complex.sub_re,← sub_div,← Matrix.trace_sub]
  exact trace_half_norm_bound (A-B)

private theorem referenceFieldTrace_exact (f : PauliAxis → ℝ) :
    ((matrixPullback referenceCanonicalCore (∑ a, (f a : ℂ) • referenceCoreControl a)).trace/2).re=
      ∑ a, f a*((matrixPullback referenceCanonicalCore (referenceCoreControl a)).trace/2).re := by
  simp only [map_sum,map_smul,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,Finset.sum_div,
    Complex.re_sum,mul_div_assoc,Complex.re_ofReal_mul]

theorem referenceRationalCompressedTrace_error (p : ℕ) (a : PauliAxis) :
    |(↑(referenceRationalControlCompression (responseRationalCoreBasis p) a).trace.re/2 : ℝ)-
      ((matrixPullback referenceCanonicalCore (referenceCoreControl a)).trace/2).re|≤3/(2 : ℝ)^p := by
  let R := responseSourceBasisReindex ((responseRationalCoreBasis p).map gaussianRatComplex)
  let S := referenceCanonicalCore
  have hN : ‖S‖≤1 := (operatorNorm_eq_l2 S).symm.trans_le
    (operatorNorm_isometry_le_one S referenceCanonicalCore_isometry)
  have hErr : ‖R-S‖≤1/(2 : ℝ)^p := referenceRationalBasis_norm_difference p
  have hR : ‖R‖≤2 := by
    have h := norm_add_le (R-S) S
    rw [sub_add_cancel] at h
    exact h.trans ((add_le_add (hErr.trans (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)))
      hN).trans_eq (by norm_num))
  have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A.trace.re)
    (referenceRationalControlCompression_exact (responseRationalCoreBasis p) a)
  have hMap (A : Matrix (Fin 2) (Fin 2) GaussianRat) :
      (A.map gaussianRatComplex).trace=gaussianRatComplex A.trace := by
    simp only [Matrix.trace,Matrix.diag,Matrix.map_apply,map_sum]
  rw [hMap] at h
  change (gaussianRatComplex (referenceRationalControlCompression (responseRationalCoreBasis p) a).trace).re=_ at h
  rw [gaussianRatComplex_re] at h
  rw [h,show (matrixPullback R (referenceCoreControl a)).trace.re/2=
    ((matrixPullback R (referenceCoreControl a)).trace/2).re by rw [Complex.div_re]; norm_num; ring]
  exact (trace_half_difference _ _).trans ((referenceCoreCompression_difference R S hR hN a).trans
    ((mul_le_mul_of_nonneg_left hErr (by norm_num)).trans_eq (by ring)))

/-- The trace of the compiled fields has linear error in the field and basis precisions. -/
theorem referenceRationalFieldTrace_error (p : ℕ) (f : PauliAxis → ℚ) (g : PauliAxis → ℝ)
    {B ε : ℝ} (hB : 0≤B) (hF : ∀ a, |(f a : ℝ)|≤B)
    (hE : ∀ a, |(f a : ℝ)-g a|≤ε) :
    |(referenceRationalFieldTrace (responseRationalCoreBasis p) f : ℝ)-
      ((matrixPullback referenceCanonicalCore (∑ a, (g a : ℂ) • referenceCoreControl a)).trace/2).re|≤
      3*(ε+B*(3/(2 : ℝ)^p)) := by
  let R := responseRationalCoreBasis p
  let u (a : PauliAxis) : ℝ := ↑(referenceRationalControlCompression R a).trace.re/2
  let v (a : PauliAxis) : ℝ := ((matrixPullback referenceCanonicalCore (referenceCoreControl a)).trace/2).re
  have hv (a : PauliAxis) : |v a|≤1 := by
    unfold v
    refine (trace_half_norm_bound _).trans ?_
    let S := referenceCanonicalCore
    let A := referenceCoreControl a
    have hS : ‖S‖≤1 := (operatorNorm_eq_l2 S).symm.trans_le
      (operatorNorm_isometry_le_one S referenceCanonicalCore_isometry)
    have hSH : ‖Sᴴ‖≤1 := (Matrix.l2_opNorm_conjTranspose S).trans_le hS
    rw [matrixPullback_eq_mul]
    calc
      _ ≤ ‖Sᴴ*A‖*‖S‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖Sᴴ‖*‖A‖*‖S‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ 1*1*1 := by gcongr; exact referenceCoreControl_norm_le_one a
      _ = _ := by norm_num
  simp only [referenceRationalFieldTrace,Rat.cast_sum,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,
    referenceFieldTrace_exact,mul_div_assoc,← Finset.sum_sub_distrib]
  have hSum : |∑ a : PauliAxis, ((f a : ℝ)*u a-g a*v a)|≤
      ∑ a : PauliAxis, |(f a : ℝ)*u a-g a*v a| := by
    simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun a : PauliAxis => (f a : ℝ)*u a-g a*v a)
  refine hSum.trans ?_
  have hOne (a : PauliAxis) : |(f a : ℝ)*u a-g a*v a|≤ε+B*(3/(2 : ℝ)^p) := by
    rw [show (f a : ℝ)*u a-g a*v a=((f a : ℝ)-g a)*v a+(f a : ℝ)*(u a-v a) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (hv a)).trans (hE a))
      (mul_le_mul (hF a) (referenceRationalCompressedTrace_error p a) (abs_nonneg _) hB)
  exact (Finset.sum_le_sum fun a _ => hOne a).trans_eq (by rw [coreSumPauliAxes]; ring)

end
end QMA1D

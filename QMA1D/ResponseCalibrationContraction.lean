import QMA1D.ResponseCanonicalChartComplete
import QMA1D.ResponseIterationGuarantee

/-! Uniform contraction of the canonical response program on the chart box. -/

namespace QMA1D

open Matrix

set_option exponentiation.threshold 2048
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

noncomputable section

theorem responseChartInverse_row_bound (i : Fin 9) :
    (∑ a, |responseChartInverse i a|) ≤ (2 : ℝ)^52 := by
  have h (z : ℤ) : |(z : ℝ)/2^64| = ((abs z : ℤ) : ℝ)/2^64 := by
    rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2^64),Int.cast_abs]
  simp only [responseChartInverse,h,← Finset.sum_div,← Int.cast_sum]
  calc
    _ ≤ (((2 : ℤ)^116 : ℤ) : ℝ)/2^64 :=
      div_le_div_of_nonneg_right (by exact_mod_cast responseInverseNumerator_bound i) (by positivity)
    _ = _ := by norm_num

private theorem response_chart_mixed_exact (i : Fin 9) (j k : Fin 12) :
    responseMix responseChartInverse responseChartRounded i j k =
      (responseMixedNumerator i j k : ℝ)/2^446 := by
  simp only [responseMix,responseChartInverse,responseChartRounded,responseMixedNumerator_sum,
    div_mul_div_comm,← Finset.sum_div,← Int.cast_mul,← Int.cast_sum,← pow_add]

private theorem response_chart_mixed_row (i : Fin 9) :
    (∑ j : Fin 9, ∑ k : Fin 9,
      |responseMix responseChartInverse responseChartRounded i (responseFree j) (responseFree k)|) ≤ 11000 := by
  have h (z : ℤ) : |(z : ℝ)/2^446| = ((abs z : ℤ) : ℝ)/2^446 := by
    rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2^446),Int.cast_abs]
  simp only [response_chart_mixed_exact,h,← Finset.sum_div,← Int.cast_sum]
  calc
    _ ≤ ((((11000 : ℤ)*2^446 : ℤ) : ℝ))/2^446 :=
      div_le_div_of_nonneg_right (by exact_mod_cast responseMixedNumerator_bound i) (by positivity)
    _ = _ := by norm_num

private theorem response_chart_defect_row (i : Fin 9) :
    (∑ j, |(1-responseJacobian responseFree (responseMix responseChartInverse responseChartRounded)
      responseChartCenter) i j|) ≤ 1/2^40 := by
  have hDefect (j : Fin 9) :
      (1-responseJacobian responseFree (responseMix responseChartInverse responseChartRounded)
        responseChartCenter) i j = (responseDefectNumerator i j : ℝ)/2^470 := by
    have hJ : responseJacobian responseFree (responseMix responseChartInverse responseChartRounded)
        responseChartCenter i j =
        ((2 * ∑ k, responseMixedNumerator i (responseFree j) k * responseCenterNumerator k : ℤ) : ℝ)/2^470 := by
      simp only [responseJacobian,response_chart_mixed_exact,responseChartCenter,div_mul_div_comm,
        ← Finset.sum_div,← Int.cast_mul,← Int.cast_sum,← pow_add]
      norm_num [mul_div_assoc]
    have hOne : (1 : Matrix (Fin 9) (Fin 9) ℝ) i j = (if i=j then 2^470 else 0)/2^470 := by
      by_cases h : i=j <;> simp [Matrix.one_apply,h]
    rw [Matrix.sub_apply,hOne,hJ,← sub_div]
    by_cases h : i=j <;> norm_num [responseDefectNumerator,h]
  have h (z : ℤ) : |(z : ℝ)/2^470| = ((abs z : ℤ) : ℝ)/2^470 := by
    rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2^470),Int.cast_abs]
  simp only [hDefect,h,← Finset.sum_div,← Int.cast_sum]
  calc
    _ ≤ (((2 : ℤ)^430 : ℤ) : ℝ)/2^470 :=
      div_le_div_of_nonneg_right (by exact_mod_cast responseDefectNumerator_bound i) (by positivity)
    _ = _ := by norm_num

def canonicalResponseMixed : Fin 9 → Matrix (Fin 12) (Fin 12) ℝ :=
  responseMix responseChartInverse (responseGramForms responseCanonicalGram)

def canonicalResponseMap (t : Fin 9 → ℝ) (x : Fin 9 → ℝ) : Fin 9 → ℝ :=
  x + responseChartInverse *ᵥ (t - responseQuadratic (responseGramForms responseCanonicalGram)
    (responseChartCenter + responseInsert responseFree x))

private theorem canonicalResponseMixed_enclosure (i : Fin 9) (j k : Fin 12) :
    |canonicalResponseMixed i j k-responseMix responseChartInverse responseChartRounded i j k| ≤
      1/2^32 := by
  have hC (a : Fin 9) : |responseGramForms responseCanonicalGram a j k-responseChartRounded a j k| ≤
      responseChartError := by
    rw [← responseGramForms_approximation]
    exact (responseGramForms_error _ _ a j k).trans responseCanonicalGram_enclosure
  simp only [canonicalResponseMixed,responseMix,← Finset.sum_sub_distrib,← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ a, |responseChartInverse i a| * responseChartError := by
      apply Finset.sum_le_sum
      intro a _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hC a) (abs_nonneg _)
    _ ≤ (2 : ℝ)^52 * responseChartError := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (responseChartInverse_row_bound i) (by norm_num [responseChartError])
    _ = _ := by norm_num [responseChartError]

private theorem bounded_response_linear_rows (K R : Fin 9 → Matrix (Fin 12) (Fin 12) ℝ)
    (hNear : ∀ i j k, |K i j k-R i j k| ≤ 1/2^32) (i : Fin 9)
    (hRow : (∑ j, |(1-responseJacobian responseFree R responseChartCenter) i j|) ≤ 1/2^40) :
    (∑ j, |(1-responseJacobian responseFree K responseChartCenter) i j|) ≤ 1/16 := by
  have hDelta (j : Fin 9) :
      |responseJacobian responseFree R responseChartCenter i j -
        responseJacobian responseFree K responseChartCenter i j| ≤ 1/2^26 := by
    rw [abs_sub_comm]
    simp only [responseJacobian,← mul_sub,← Finset.sum_sub_distrib,← sub_mul,
      abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)).trans
    calc
      _ ≤ 2 * ∑ _ : Fin 12, (1/2^32 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul]
        have hK : |responseChartCenter k| ≤ 1 := by
          rw [← Real.norm_eq_abs]
          exact (norm_le_pi_norm _ _).trans (responseChart_center_norm.trans (by norm_num))
        exact (mul_le_of_le_one_right (abs_nonneg _) hK).trans (hNear i _ k)
      _ ≤ _ := by norm_num [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hSplit (j : Fin 9) :
      (1-responseJacobian responseFree K responseChartCenter) i j =
        (1-responseJacobian responseFree R responseChartCenter) i j +
        (responseJacobian responseFree R responseChartCenter i j -
          responseJacobian responseFree K responseChartCenter i j) := by
    simp only [Matrix.sub_apply]
    ring
  calc
    _ ≤ ∑ j : Fin 9, (|(1-responseJacobian responseFree R responseChartCenter) i j| + 1/2^26) := by
      apply Finset.sum_le_sum
      intro j _
      rw [hSplit]
      exact (abs_add_le _ _).trans (add_le_add_right (hDelta j) _)
    _ ≤ 1/2^40 + 9 * (1/2^26 : ℝ) := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin,Nat.cast_ofNat]
      exact add_le_add_left hRow _
    _ ≤ _ := by norm_num

private theorem bounded_response_quadratic_rows (K R : Fin 9 → Matrix (Fin 12) (Fin 12) ℝ)
    (hNear : ∀ i j k, |K i j k-R i j k| ≤ 1/2^32) (i : Fin 9)
    (hRow : (∑ j : Fin 9, ∑ k : Fin 9, |R i (responseFree j) (responseFree k)|) ≤ 11000) :
    (∑ j : Fin 9, ∑ k : Fin 9, |responseRestrict responseFree K i j k|) ≤ 12000 := by
  calc
    _ ≤ ∑ j : Fin 9, ∑ k : Fin 9, (|R i (responseFree j) (responseFree k)| + 1/2^32) := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      let a := K i (responseFree j) (responseFree k)
      let b := R i (responseFree j) (responseFree k)
      change |a| ≤ |b|+1/2^32
      rw [show a=b+(a-b) by ring]
      exact (abs_add_le _ _).trans (add_le_add_right (hNear i _ _) _)
    _ ≤ 11000 + 9*9*(1/2^32 : ℝ) := by
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin,Nat.cast_ofNat]
      rw [mul_assoc,add_le_add_iff_right]
      exact hRow
    _ ≤ _ := by norm_num

theorem canonicalResponseMap_contraction (t x y : Fin 9 → ℝ)
    (hx : ‖x‖ ≤ responseChartRadius) (hy : ‖y‖ ≤ responseChartRadius) :
    ‖canonicalResponseMap t x-canonicalResponseMap t y‖ ≤ (1/2)*‖x-y‖ := by
  let C := responseGramForms responseCanonicalGram
  let K := canonicalResponseMixed
  let Y := responseChartInverse
  let A := 1-responseJacobian responseFree K responseChartCenter
  let g := Y *ᵥ t - responseQuadratic K responseChartCenter
  have hSymm (a j k) : K a j k = K a k j := by
    simp only [K,canonicalResponseMixed,responseMix,responseGramForms_symmetric _ responseCanonicalGram_hermitian]
  have hEq (u : Fin 9 → ℝ) : canonicalResponseMap t u = responseFixedPointMap g A (responseRestrict responseFree K) u := by
    change u + Y *ᵥ (t-responseQuadratic C (responseChartCenter+responseInsert responseFree u)) = _
    rw [Matrix.mulVec_sub,← responseQuadratic_mix]
    change u + (Y*ᵥt - responseQuadratic K (responseChartCenter+responseInsert responseFree u)) = _
    rw [responseQuadratic_add_insert responseFree K hSymm responseChartCenter u]
    simp only [responseFixedPointMap,g,A,Matrix.sub_mulVec,Matrix.one_mulVec]
    abel
  rw [hEq x,hEq y]
  have hA := fun i => bounded_response_linear_rows canonicalResponseMixed _
    canonicalResponseMixed_enclosure i (response_chart_defect_row i)
  have hB := fun i => bounded_response_quadratic_rows canonicalResponseMixed _
    canonicalResponseMixed_enclosure i (response_chart_mixed_row i)
  refine (responseFixedPointMap_lipschitz_on_box g A (responseRestrict responseFree K)
    (by norm_num) (by norm_num) hA hB hx hy).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num [responseChartRadius]) (norm_nonneg _)

end
end QMA1D

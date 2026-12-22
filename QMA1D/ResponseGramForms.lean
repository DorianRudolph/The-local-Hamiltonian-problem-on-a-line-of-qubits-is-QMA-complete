import QMA1D.ResponseChart
import QMA1D.ResponseDerivative
import QMA1D.ResponseResidual
import QMA1D.MatrixOperatorNorm

/-! The exact transfer from a Hermitian Gram response to the real quadratic forms. -/

namespace QMA1D

open Matrix Complex
open scoped Matrix.Norms.L2Operator

set_option exponentiation.threshold 1024

noncomputable section

/-- The dyadic (24 × 24) estimator before taking Pauli coefficients. -/
def responseGramApproximation : Matrix (Fin 24) (Fin 24) ℂ :=
  fun i j => (responseGramNumerator i j : ℂ) / 2 ^ 380

/-- A quarter of the Pauli trace of one of the (4 × 4) source blocks. -/
def responseGramPauliForm (G : Matrix (Fin 24) (Fin 24) ℂ)
    (a : Fin 9) (j k : Fin 6) : ℂ :=
  (∑ u : Fin 4, (responsePauliTraceCoefficient a u : ℂ) *
    G (responseGramIndex j (responsePauliTraceColumn a u)) (responseGramIndex k u)) / 4

/-- Realification in the order of six real displacements followed by six imaginary ones. -/
def responseGramForms (G : Matrix (Fin 24) (Fin 24) ℂ) (a : Fin 9) :
    Matrix (Fin 12) (Fin 12) ℝ :=
  fun j k =>
    let z := responseGramPauliForm G a
      ⟨j.val % 6, Nat.mod_lt _ (by decide)⟩ ⟨k.val % 6, Nat.mod_lt _ (by decide)⟩
    if j.val < 6 then
      if k.val < 6 then z.re else -z.im
    else if k.val < 6 then z.im else z.re

private theorem responsePauliTraceColumn_involutive (a : Fin 9) :
    Function.Involutive (responsePauliTraceColumn a) := by
  intro u
  fin_cases a <;> fin_cases u <;> decide

private theorem responsePauliTraceCoefficient_star (a : Fin 9) (u : Fin 4) :
    star (responsePauliTraceCoefficient a u) =
      responsePauliTraceCoefficient a (responsePauliTraceColumn a u) := by
  fin_cases a <;> fin_cases u <;> decide

private theorem responsePauliTraceCoefficient_norm (a : Fin 9) (u : Fin 4) :
    ‖(responsePauliTraceCoefficient a u : ℂ)‖ = 1 := by
  have h : responsePauliTraceCoefficient a u = 1 ∨ responsePauliTraceCoefficient a u = -1 ∨
      responsePauliTraceCoefficient a u = ⟨0, 1⟩ ∨ responsePauliTraceCoefficient a u = ⟨0, -1⟩ := by
    fin_cases a <;> fin_cases u <;> decide
  rcases h with h | h | h | h <;> rw [h] <;> norm_num
    [GaussianInt.toComplex_one, GaussianInt.toComplex_neg, GaussianInt.toComplex_def']

private theorem responseGramPauliForm_conj (G : Matrix (Fin 24) (Fin 24) ℂ)
    (hG : G.IsHermitian) (a : Fin 9) (j k : Fin 6) :
    star (responseGramPauliForm G a j k) = responseGramPauliForm G a k j := by
  let e := (responsePauliTraceColumn_involutive a).toPerm (responsePauliTraceColumn a)
  have hc (u : Fin 4) : star (responsePauliTraceCoefficient a u : ℂ) =
      (responsePauliTraceCoefficient a (e u) : ℂ) := by
    change star (responsePauliTraceCoefficient a u : ℂ) =
      (responsePauliTraceCoefficient a (responsePauliTraceColumn a u) : ℂ)
    rw [← responsePauliTraceCoefficient_star]
    exact (GaussianInt.toComplex_star _).symm
  have he (u : Fin 4) : responsePauliTraceColumn a (e u) = u :=
    responsePauliTraceColumn_involutive a u
  have heEq (u : Fin 4) : e u = responsePauliTraceColumn a u := rfl
  simp only [responseGramPauliForm, star_div₀, star_ofNat, star_sum, star_mul', hc, hG.apply]
  congr 1
  have hSum := Equiv.sum_comp e (fun u =>
    (responsePauliTraceCoefficient a u : ℂ) *
      G (responseGramIndex k (responsePauliTraceColumn a u)) (responseGramIndex j u))
  simp only [he] at hSum
  simpa only [heEq] using hSum

theorem responseGramForms_symmetric (G : Matrix (Fin 24) (Fin 24) ℂ)
    (hG : G.IsHermitian) (a : Fin 9) (j k : Fin 12) :
    responseGramForms G a j k = responseGramForms G a k j := by
  unfold responseGramForms
  by_cases hj : j.val < 6 <;> by_cases hk : k.val < 6 <;>
    simp only [hj, hk, ite_true, ite_false] <;>
    rw [← responseGramPauliForm_conj G hG] <;> simp

private theorem responseGramPauliForm_approximation (a : Fin 9) (j k : Fin 6) :
    responseGramPauliForm responseGramApproximation a j k =
      (responseTraceNumerator a j k : ℂ) / 2 ^ 382 := by
  rw [responseTraceNumerator_eq_fromGram]
  have h4 : (4 : ℂ) = 2 ^ (2 : ℕ) := by norm_num
  simp only [responseGramPauliForm, responseGramApproximation, responseTraceFromGram,
    ← mul_div_assoc, ← Finset.sum_div, div_div, h4, ← pow_add]
  change _ = GaussianInt.toComplex (∑ _, _) / _
  rw [map_sum]
  simp only [map_mul]

theorem responseGramForms_approximation :
    responseGramForms responseGramApproximation = responseChartRounded := by
  funext a
  ext j k
  have hd : (((2 : ℝ) ^ 382 : ℝ) : ℂ) = (2 : ℂ) ^ 382 := by
    norm_cast
  simp only [responseGramForms, responseChartRounded, responseFormNumerator, responseRealify,
    responseGramPauliForm_approximation, ← hd, Complex.div_ofReal_re, Complex.div_ofReal_im,
    ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
  split_ifs <;> push_cast <;> ring

private theorem responseGramPauliForm_error (G H : Matrix (Fin 24) (Fin 24) ℂ)
    (a : Fin 9) (j k : Fin 6) :
    ‖responseGramPauliForm G a j k - responseGramPauliForm H a j k‖ ≤ ‖G - H‖ := by
  simp only [responseGramPauliForm, ← sub_div, ← Finset.sum_sub_distrib, ← mul_sub, norm_div]
  norm_num only [Complex.norm_ofNat]
  calc
    _ ≤ (∑ u : Fin 4, ‖(responsePauliTraceCoefficient a u : ℂ) *
          ((G - H) (responseGramIndex j (responsePauliTraceColumn a u)) (responseGramIndex k u))‖) / 4 := by
      exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by norm_num)
    _ ≤ (∑ _ : Fin 4, ‖G - H‖) / 4 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      refine Finset.sum_le_sum fun u _ => ?_
      rw [norm_mul, responsePauliTraceCoefficient_norm, one_mul]
      exact (matrix_entry_norm_le_operatorNorm _ _ _).trans_eq (operatorNorm_eq_l2 _)
    _ = _ := by simp [nsmul_eq_mul]

theorem responseGramForms_error (G H : Matrix (Fin 24) (Fin 24) ℂ)
    (a : Fin 9) (j k : Fin 12) :
    |responseGramForms G a j k - responseGramForms H a j k| ≤ ‖G - H‖ := by
  have h (v w : Fin 6) := responseGramPauliForm_error G H a v w
  unfold responseGramForms
  split_ifs
  · rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (h _ _)
  · rw [neg_sub_neg, abs_sub_comm, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (h _ _)
  · rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (h _ _)
  · rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (h _ _)

/-- It suffices to enclose the physical Gram matrix in operator norm. -/
theorem certifiedResponseGramChart (G : Matrix (Fin 24) (Fin 24) ℂ)
    (hG : G.IsHermitian) (hEnclosure : ‖G - responseGramApproximation‖ ≤ responseChartError)
    (t : Fin 9 → ℝ) (ht : ‖t‖ ≤ responseChartTargetScale) :
    (∃! x, responseChartBox x ∧ responseQuadratic (responseGramForms G) x = t) ∧
      ∀ x, responseChartBox x → IsUnit (responseJacobian responseFree (responseGramForms G) x) :=
  certifiedResponseChart (responseGramForms G) (responseGramForms_symmetric G hG)
    (fun i j k => by rw [← responseGramForms_approximation]; exact
      (responseGramForms_error G responseGramApproximation i j k).trans hEnclosure) t ht

theorem responseGramChart_hasFDerivAt (G : Matrix (Fin 24) (Fin 24) ℂ) (hG : G.IsHermitian)
    (x : Fin 9 → ℝ) :
    HasFDerivAt
      (fun z => responseQuadratic (responseGramForms G) (responseChartCenter + responseInsert responseFree z))
      (responseJacobianLinear responseFree (responseGramForms G)
        (responseChartCenter + responseInsert responseFree x)) x :=
  responseChart_hasFDerivAt responseFree (responseGramForms G) (responseGramForms_symmetric G hG)
    responseChartCenter x

/-- The physical chart follows from identifying the exact estimator and bounding its
inverse-action residual and dyadic input errors. -/
theorem certifiedResponseInverseActionChart {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D D₀ : Matrix ι ι ℂ) (B B₀ X : Matrix ι (Fin 24) ℂ)
    (hD : D.IsHermitian) (hD₀ : D₀.IsHermitian) (hiD : IsUnit D.det) (hiD₀ : IsUnit D₀.det)
    (hEstimator : responseGramEstimator D₀ B₀ X = responseGramApproximation)
    (hError : ((‖B‖ + ‖B₀‖) * ‖D⁻¹‖ * ‖B - B₀‖ +
      ‖B₀‖ ^ 2 * ‖D⁻¹‖ * ‖D₀⁻¹‖ * ‖D - D₀‖) +
        ‖D₀⁻¹‖ * ‖B₀ - D₀ * X‖ ^ 2 ≤ responseChartError)
    (t : Fin 9 → ℝ) (ht : ‖t‖ ≤ responseChartTargetScale) :
    (∃! x, responseChartBox x ∧ responseQuadratic (responseGramForms (Bᴴ * D⁻¹ * B)) x = t) ∧
      ∀ x, responseChartBox x → IsUnit (responseJacobian responseFree
        (responseGramForms (Bᴴ * D⁻¹ * B)) x) := by
  have hGram : (Bᴴ * D⁻¹ * B).IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul B hD.inv
  refine certifiedResponseGramChart _ hGram ?_ t ht
  rw [← hEstimator]
  have hh :
      Bᴴ * D⁻¹ * B - responseGramEstimator D₀ B₀ X =
        (Bᴴ * D⁻¹ * B - B₀ᴴ * D₀⁻¹ * B₀) +
          (B₀ᴴ * D₀⁻¹ * B₀ - responseGramEstimator D₀ B₀ X) := by abel
  rw [hh]
  exact (norm_add_le _ _).trans ((add_le_add (responseGram_input_error D D₀ hiD hiD₀ B B₀)
    (responseGram_residual_norm D₀ hD₀ hiD₀ B₀ X)).trans hError)

end
end QMA1D

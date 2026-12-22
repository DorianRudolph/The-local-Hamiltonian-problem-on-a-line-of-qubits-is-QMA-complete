import QMA1D.ResponseRealCoordinates
import QMA1D.ResponseCalibratedSource

/-! The local quadratic response measured by the verified Gram matrix. -/

namespace QMA1D

open Matrix

noncomputable section

private def responseSourceChannel {ι : Type*} (B : Matrix ι (Fin 24) ℂ) (j : Fin 6) :
    Matrix ι (Fin 4) ℂ := Matrix.of fun r u => B r (responseGramIndex j u)

/-- Combine the six channels using the complex physical field coefficients. -/
def responseMixedSource {ι : Type*} (B : Matrix ι (Fin 24) ℂ) (x : Fin 6 → ℂ) :
    Matrix ι (Fin 4) ℂ := ∑ j : Fin 6, x j • responseSourceChannel B j

theorem responseMixedSource_apply {ι : Type*} (B : Matrix ι (Fin 24) ℂ) (x : Fin 6 → ℂ)
    (r : ι) (u : Fin 4) : responseMixedSource B x r u = ∑ j : Fin 6, x j * B r (responseGramIndex j u) := by
  simp only [responseMixedSource, responseSourceChannel, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply]

private theorem responseMixedSource_gram_entry {ι : Type*} [Fintype ι]
    (B : Matrix ι (Fin 24) ℂ) (R : Matrix ι ι ℂ) (x : Fin 6 → ℂ) (u v : Fin 4) :
    ((responseMixedSource B x)ᴴ * R * responseMixedSource B x) u v =
      ∑ j : Fin 6, ∑ k : Fin 6,
        star (x j) * (Bᴴ * R * B) (responseGramIndex j u) (responseGramIndex k v) * x k := by
  simp only [responseMixedSource, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
  rw [Matrix.sum_mul, Matrix.sum_mul]
  simp only [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have h : (responseSourceChannel B j)ᴴ * R * responseSourceChannel B k =
      (Bᴴ * R * B).submatrix (responseGramIndex j) (responseGramIndex k) := by
    ext i l : 1
    simp only [responseSourceChannel, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.submatrix_apply]
  rw [h, Matrix.submatrix_apply]
  ring

/-- One quarter of the trace against the selected two-core Pauli matrix. -/
def responseInteractionTrace (A : Matrix (Fin 4) (Fin 4) ℂ) (a : Fin 9) : ℂ :=
  (∑ u : Fin 4, (responsePauliTraceCoefficient a u : ℂ) * A (responsePauliTraceColumn a u) u) / 4

private theorem responseMixedSource_trace {ι : Type*} [Fintype ι]
    (B : Matrix ι (Fin 24) ℂ) (R : Matrix ι ι ℂ) (x : Fin 6 → ℂ) (a : Fin 9) :
    responseInteractionTrace ((responseMixedSource B x)ᴴ * R * responseMixedSource B x) a =
      ∑ j : Fin 6, ∑ k : Fin 6, star (x j) * responseGramPauliForm (Bᴴ * R * B) a j k * x k := by
  let c (u : Fin 4) := (responsePauliTraceCoefficient a u : ℂ)
  let g (j k : Fin 6) (u : Fin 4) :=
    (Bᴴ * R * B) (responseGramIndex j (responsePauliTraceColumn a u)) (responseGramIndex k u)
  let f (u : Fin 4) (j k : Fin 6) := c u * (star (x j) * g j k u * x k)
  unfold responseInteractionTrace
  simp_rw [responseMixedSource_gram_entry, Finset.mul_sum]
  change (∑ u, ∑ j, ∑ k, f u j k) / 4 = _
  rw [Finset.sum_comm]
  simp_rw [show ∀ j : Fin 6, (∑ u, ∑ k, f u j k) = ∑ k, ∑ u, f u j k from
    fun j => Finset.sum_comm]
  simp only [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have h (u : Fin 4) : f u j k = star (x j) * (c u * g j k u) * x k := by
    unfold f
    ring
  rw [← Finset.sum_div]
  simp only [h, ← Finset.sum_mul, ← Finset.mul_sum]
  change (star (x j) * (∑ u : Fin 4, c u * g j k u) * x k) / 4 =
    star (x j) * ((∑ u : Fin 4, c u * g j k u) / 4) * x k
  ring

/-- The chart's nine coordinates are the Pauli coefficients of the local inverse response. -/
theorem responseMixedSource_quadratic {ι : Type*} [Fintype ι]
    (B : Matrix ι (Fin 24) ℂ) (R : Matrix ι ι ℂ) (x : Fin 6 → ℂ) (a : Fin 9) :
    responseQuadratic (responseGramForms (Bᴴ * R * B)) (responseRealCoordinates x) a =
      (responseInteractionTrace ((responseMixedSource B x)ᴴ * R * responseMixedSource B x) a).re := by
  rw [responseMixedSource_trace, responseQuadratic_gram_complex]

/-- The local second-order contribution uses the negative of the inverse response. -/
def responseLocalSecondOrder (x : Fin 6 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  -((responseMixedSource responseCalibratedSource x)ᴴ * responseExcitedHamiltonian⁻¹ *
    responseMixedSource responseCalibratedSource x)

theorem responseLocalSecondOrder_quadratic (x : Fin 6 → ℂ) (a : Fin 9) :
    (responseInteractionTrace (responseLocalSecondOrder x) a).re =
      -responseQuadratic (responseGramForms responsePhysicalGram) (responseRealCoordinates x) a := by
  rw [responsePhysicalGram, responseMixedSource_quadratic]
  simp only [responseLocalSecondOrder, responseInteractionTrace, Matrix.neg_apply, mul_neg,
    Finset.sum_neg_distrib, neg_div, Complex.neg_re]

end

end QMA1D

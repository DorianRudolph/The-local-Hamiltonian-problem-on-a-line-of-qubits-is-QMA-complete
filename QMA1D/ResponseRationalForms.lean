import QMA1D.ResponseSparseRationalGram

/-! Exact rational Pauli coefficients of the computed mediator Gram matrix. -/

namespace QMA1D

open Matrix

def responseRationalPauliForm (G : Matrix (Fin 24) (Fin 24) GaussianRat)
    (a : Fin 9) (j k : Fin 6) : GaussianRat :=
  gaussianRatScale (1/4) (∑ u : Fin 4, gaussianIntRat (responsePauliTraceCoefficient a u) *
    G (responseGramIndex j (responsePauliTraceColumn a u)) (responseGramIndex k u))

def responseRationalForms (G : Matrix (Fin 24) (Fin 24) GaussianRat)
    (a : Fin 9) (j k : Fin 12) : ℚ :=
  let z := responseRationalPauliForm G a
    ⟨j.val%6, Nat.mod_lt _ (by decide)⟩ ⟨k.val%6, Nat.mod_lt _ (by decide)⟩
  if j.val < 6 then
    if k.val < 6 then z.re else -z.im
  else if k.val < 6 then z.im else z.re

private theorem responseRationalPauliForm_exact (G : Matrix (Fin 24) (Fin 24) GaussianRat)
    (a : Fin 9) (j k : Fin 6) :
    gaussianRatComplex (responseRationalPauliForm G a j k) =
      responseGramPauliForm (G.map gaussianRatComplex) a j k := by
  simp only [responseRationalPauliForm, responseGramPauliForm, gaussianRatComplex_scale, map_sum,
    map_mul, gaussianRatComplex_of_gaussianInt, Matrix.map_apply, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  simp only [one_mul,div_eq_mul_inv]
  exact mul_comm _ _

theorem responseRationalForms_exact (G : Matrix (Fin 24) (Fin 24) GaussianRat)
    (a : Fin 9) (j k : Fin 12) :
    (responseRationalForms G a j k : ℝ) = responseGramForms (G.map gaussianRatComplex) a j k := by
  unfold responseRationalForms responseGramForms
  split_ifs <;> simp only [Rat.cast_neg, ← gaussianRatComplex_re, ← gaussianRatComplex_im,
    responseRationalPauliForm_exact]

def responseComputedForms (p : ℕ) (a : Fin 9) (j k : Fin 12) : ℚ :=
  responseRationalForms (responseSparseRationalGram responseInverseScale p) a j k

theorem responseComputedForms_error (p : ℕ) (a : Fin 9) (j k : Fin 12) :
    |responseGramForms responseCanonicalGram a j k-(responseComputedForms p a j k : ℝ)| ≤
      1/(2 : ℝ)^p := by
  rw [responseComputedForms,responseSparseRationalGram_eq _ _ (by decide),responseRationalForms_exact]
  exact (responseGramForms_error _ _ a j k).trans
    (responseRationalGram_error responseInverseScale p (by decide) (responseDyadicStencil_norm_le_scale _))

end QMA1D

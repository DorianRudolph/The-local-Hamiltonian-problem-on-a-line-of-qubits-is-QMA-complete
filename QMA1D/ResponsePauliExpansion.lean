import QMA1D.ResponseMixedSource

/-! The two-qubit Pauli expansion in the certificate's logical product coordinates. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

set_option maxHeartbeats 800000

private def responsePauliInteger (a : Fin 4) : Matrix (Fin 2) (Fin 2) GaussianInt :=
  (![1, !![0, 1; 1, 0], !![0, ⟨0, -1⟩; ⟨0, 1⟩, 0], !![1, 0; 0, -1]] :
    Fin 4 → Matrix (Fin 2) (Fin 2) GaussianInt) a

abbrev ResponsePauliPair := Fin 4 × Fin 4

private def responsePauliProductInteger (a : ResponsePauliPair) (u v : Fin 4) : GaussianInt :=
  let e : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
  responsePauliInteger a.1 (e.symm u).1 (e.symm v).1 *
    responsePauliInteger a.2 (e.symm u).2 (e.symm v).2

/-- A tensor product from the Pauli basis, with identity indexed by zero. -/
def responsePauliProduct (a : ResponsePauliPair) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun u v => (responsePauliProductInteger a u v : ℂ)

/-- The two nonidentity axes selected by a coordinate of the response chart. -/
def responseChartPauliPair (a : Fin 9) : ResponsePauliPair :=
  (⟨a.val / 3 + 1, by have := a.isLt; omega⟩, ⟨a.val % 3 + 1, by omega⟩)

private theorem responsePauliProductInteger_chart (a : Fin 9) (u v : Fin 4) :
    responsePauliProductInteger (responseChartPauliPair a) u v =
      if v = responsePauliTraceColumn a u then responsePauliTraceCoefficient a u else 0 :=
  (by decide +kernel : ∀ (a : Fin 9) (u v : Fin 4),
    responsePauliProductInteger (responseChartPauliPair a) u v =
      if v = responsePauliTraceColumn a u then responsePauliTraceCoefficient a u else 0) a u v

private theorem responsePauliProductInteger_duality (i j k l : Fin 4) :
    (∑ a : ResponsePauliPair, responsePauliProductInteger a i j * responsePauliProductInteger a k l) =
      if i = l ∧ j = k then 4 else 0 :=
  (by decide +kernel : ∀ (i j k l : Fin 4),
    (∑ a : ResponsePauliPair, responsePauliProductInteger a i j * responsePauliProductInteger a k l) =
      if i = l ∧ j = k then 4 else 0) i j k l

theorem responsePauliProduct_duality (i j k l : Fin 4) :
    (∑ a : ResponsePauliPair, responsePauliProduct a i j * responsePauliProduct a k l) =
      if i = l ∧ j = k then 4 else 0 := by
  have h := responsePauliProductInteger_duality i j k l
  by_cases hEq : i = l ∧ j = k
  · rw [ite_eq_left hEq] at h ⊢
    simpa only [map_sum, map_mul, responsePauliProduct, Matrix.of_apply, map_ofNat] using congrArg GaussianInt.toComplex h
  · rw [ite_eq_right hEq] at h ⊢
    simpa only [map_sum, map_mul, responsePauliProduct, Matrix.of_apply, map_zero] using congrArg GaussianInt.toComplex h

theorem responsePauliProduct_isHermitian (a : ResponsePauliPair) : (responsePauliProduct a).IsHermitian := by
  have h (u v : Fin 4) : star (responsePauliProductInteger a v u) = responsePauliProductInteger a u v :=
    (by decide +kernel : ∀ (a : ResponsePauliPair) (u v : Fin 4),
      star (responsePauliProductInteger a v u) = responsePauliProductInteger a u v) a u v
  apply Matrix.ext
  intro u v
  change star ((responsePauliProductInteger a v u : GaussianInt) : ℂ) = (responsePauliProductInteger a u v : ℂ)
  exact (GaussianInt.toComplex_star _).symm.trans (congrArg GaussianInt.toComplex (h u v))

/-- The coefficient of a Pauli product is its trace pairing divided by four. -/
def responsePauliProductCoordinate (A : Matrix (Fin 4) (Fin 4) ℂ) (a : ResponsePauliPair) : ℂ :=
  (∑ p : ResponsePauliPair, responsePauliProduct a p.1 p.2 * A p.2 p.1) / 4

theorem responsePauliProductCoordinate_eq_trace (A : Matrix (Fin 4) (Fin 4) ℂ) (a : ResponsePauliPair) :
    responsePauliProductCoordinate A a = (responsePauliProduct a * A).trace / 4 := by
  simp only [responsePauliProductCoordinate, Fintype.sum_prod_type, Matrix.trace, Matrix.diag, Matrix.mul_apply]

theorem responsePauliProductCoordinate_chart (A : Matrix (Fin 4) (Fin 4) ℂ) (a : Fin 9) :
    responsePauliProductCoordinate A (responseChartPauliPair a) = responseInteractionTrace A a := by
  simp only [responsePauliProductCoordinate, Fintype.sum_prod_type, responsePauliProduct, Matrix.of_apply,
    responsePauliProductInteger_chart, responseInteractionTrace]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [apply_ite GaussianInt.toComplex, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem responsePauliProductCoordinate_real {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.IsHermitian)
    (a : ResponsePauliPair) : ((responsePauliProductCoordinate A a).re : ℂ) = responsePauliProductCoordinate A a := by
  have hTrace : star (responsePauliProduct a * A).trace = (responsePauliProduct a * A).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq,
      (responsePauliProduct_isHermitian a).eq, Matrix.trace_mul_comm]
  have hC : star (responsePauliProductCoordinate A a) = responsePauliProductCoordinate A a := by
    rw [responsePauliProductCoordinate_eq_trace, star_div₀, hTrace, star_ofNat]
  apply Complex.ext
  · simp
  · simpa only [Complex.ofReal_im] using (Complex.conj_eq_iff_im.mp hC).symm

/-- The sixteen Pauli products reconstruct every two-qubit operator from its trace coordinates. -/
theorem responsePauliProduct_expansion (A : Matrix (Fin 4) (Fin 4) ℂ) :
    (∑ a : ResponsePauliPair, responsePauliProductCoordinate A a • responsePauliProduct a) = A := by
  ext i j : 1
  calc
    _ = (∑ a : ResponsePauliPair, ∑ p : ResponsePauliPair,
        responsePauliProduct a p.1 p.2 * A p.2 p.1 * responsePauliProduct a i j) / 4 := by
      simp only [responsePauliProductCoordinate, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
    _ = (∑ p : ResponsePauliPair, (∑ a : ResponsePauliPair,
        responsePauliProduct a i j * responsePauliProduct a p.1 p.2) * A p.2 p.1) / 4 := by
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    _ = _ := by
      have h (p : ResponsePauliPair) : i = p.2 ∧ j = p.1 ↔ p = (j, i) := by
        rcases p with ⟨k, l⟩
        simp only [Prod.mk.injEq]
        tauto
      simp only [responsePauliProduct_duality, h, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring

/-- A Hermitian response has real Pauli coefficients in the same expansion. -/
theorem responsePauliProduct_expansion_real (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.IsHermitian) :
    (∑ a : ResponsePauliPair, ((responsePauliProductCoordinate A a).re : ℂ) • responsePauliProduct a) = A := by
  simp only [responsePauliProductCoordinate_real hA, responsePauliProduct_expansion]

/-- The identity and the three Pauli operators, in the order used by the chart. -/
def responseSinglePauli (a : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  (responsePauliInteger a).map GaussianInt.toComplex

theorem responseSinglePauli_values :
    responseSinglePauli = ![1, pauliX, pauliY, pauliZ] := by
  funext a
  ext i j : 1
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [responseSinglePauli, responsePauliInteger, Matrix.map_apply, Matrix.one_apply,
      pauliX, pauliY, pauliZ, GaussianInt.toComplex]

theorem responsePauliProduct_matrix (a b : Fin 4) :
    responsePauliProduct (a, b) =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (responseSinglePauli a ⊗ₖ responseSinglePauli b) := by
  ext i j : 1
  simp only [responsePauliProduct, responsePauliProductInteger, Matrix.of_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, responseSinglePauli, Matrix.map_apply, map_mul]


end

end QMA1D

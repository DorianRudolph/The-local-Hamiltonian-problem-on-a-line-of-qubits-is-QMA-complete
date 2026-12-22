import QMA1D.ResponseGramForms

/-! Identification of the chart's real quadratic forms with the complex controls. -/

namespace QMA1D

open Matrix

/-- Put the six real coordinates before the six imaginary coordinates. -/
def responseRealCoordinates (x : Fin 6 → ℂ) : Fin 12 → ℝ :=
  fun i => Fin.addCases (motive := fun _ => ℝ) (fun j => (x j).re) (fun j => (x j).im) i

/-- The chart's real quadratic form represents the real part of the corresponding
complex Gram form on the mediator fields. -/
theorem responseQuadratic_gram_complex (G : Matrix (Fin 24) (Fin 24) ℂ)
    (x : Fin 6 → ℂ) (a : Fin 9) :
    responseQuadratic (responseGramForms G) (responseRealCoordinates x) a =
      (∑ j : Fin 6, ∑ k : Fin 6, star (x j) * responseGramPauliForm G a j k * x k).re := by
  have hLow (j : Fin 6) : (Fin.castAdd 6 j).val < 6 := j.isLt
  have hHigh (j : Fin 6) : ¬ (Fin.natAdd 6 j).val < 6 := by simp
  have hLowIndex (j : Fin 6) :
      (⟨(Fin.castAdd 6 j).val % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = j :=
    Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have hHighIndex (j : Fin 6) :
      (⟨(Fin.natAdd 6 j).val % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = j := by
    apply Fin.ext
    change (6 + j.val) % 6 = j.val
    have := j.isLt
    omega
  simp only [responseQuadratic, Fin.sum_univ_add (a := 6) (b := 6), responseRealCoordinates,
    Fin.addCases_left, Fin.addCases_right, responseGramForms, hLow, hHigh, hLowIndex, hHighIndex,
    ite_true, ite_false, ← Finset.sum_add_distrib, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

end QMA1D

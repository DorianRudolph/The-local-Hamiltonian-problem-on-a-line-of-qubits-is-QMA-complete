import QMA1D.ResponsePauliExpansion
import QMA1D.ResponseFieldBounds

/-! Program the nine second-order two-core interactions using the physical inverse chart. -/

namespace QMA1D

open Matrix

noncomputable section

theorem responseLocalSecondOrder_isHermitian (x : Fin 6 → ℂ) : (responseLocalSecondOrder x).IsHermitian := by
  unfold responseLocalSecondOrder
  exact (Matrix.isHermitian_conjTranspose_mul_mul _ responseExcitedHamiltonian_isHermitian.inv).neg

/-- A solution of the physical chart at the negative target programs the desired two-core
Pauli products, including the sign of the second-order term. -/
theorem responseLocalSecondOrder_program
    (hChart : ∀ t : Fin 9 → ℝ, ‖t‖ ≤ responseChartTargetScale →
      ∃ v, responseChartBox v ∧ responseQuadratic (responseGramForms responsePhysicalGram) v = t)
    (J : Fin 9 → ℝ) (hJ : ‖J‖ ≤ 1) :
    ∃ x : Fin 6 → ℂ, responseChartBox (responseRealCoordinates x) ∧
      ∀ a : Fin 9, responsePauliProductCoordinate (responseLocalSecondOrder x) (responseChartPauliPair a) =
        (responseChartTargetScale * J a : ℝ) := by
  let t := (-responseChartTargetScale) • J
  have hPos : 0 ≤ responseChartTargetScale := by norm_num [responseChartTargetScale]
  have ht : ‖t‖ ≤ responseChartTargetScale := by
    dsimp only [t]
    rw [norm_smul, norm_neg, Real.norm_of_nonneg hPos]
    exact mul_le_of_le_one_right hPos hJ
  obtain ⟨v, hBox, hEq⟩ := hChart t ht
  let x := responseComplexCoordinates v
  have hx : responseRealCoordinates x = v := responseRealCoordinates_complex v
  refine ⟨x, hx.symm ▸ hBox, ?_⟩
  intro a
  have hRe : (responsePauliProductCoordinate (responseLocalSecondOrder x) (responseChartPauliPair a)).re =
      responseChartTargetScale * J a := by
    rw [responsePauliProductCoordinate_chart, responseLocalSecondOrder_quadratic, hx, hEq]
    simp only [t, Pi.smul_apply, smul_eq_mul, neg_mul, neg_neg]
  exact (responsePauliProductCoordinate_real (responseLocalSecondOrder_isHermitian x) _).symm.trans
    (congrArg Complex.ofReal hRe)

end

end QMA1D

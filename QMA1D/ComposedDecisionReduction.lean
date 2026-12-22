import QMA1D.PartIIReduction
import QMA1D.PathNormalization

/-! Compose the energy reductions and compute the final qubit count and promise separation. -/

namespace QMA1D

theorem partII_nonempty_reduction_from_chart
    (hChart : ∀ t : Fin 9 → ℝ, ‖t‖ ≤ responseChartTargetScale →
      ∃ v, responseChartBox v ∧ responseQuadratic (responseGramForms responsePhysicalGram) v = t) :
    ∃ cstar : ℚ, 0 < cstar ∧ ∀ {n : ℕ}, 0 < n → ∀ K : XYZChain n,
      K.scalar = 0 → (∀ e a, |K.exchange e a| ≤ 1) → (∀ i a, |K.field i a| ≤ 1) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
        ∃ (H : XYZChain (referenceChainLength (n - 1))) (ω : ℚ),
          PartIIOutputSpec (Emin K.toMatrix) ((cstar : ℝ) * δ^2 / (n : ℝ)^6) δ H ω := by
  obtain ⟨cstar, hcstar, hRed⟩ := partII_reduction_from_chart hChart
  refine ⟨cstar, hcstar, ?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ m =>
    intro K hS hE hF δ hδ hδ₁
    simpa only [Nat.succ_sub_one, Nat.cast_succ] using hRed K hS hE hF hδ hδ₁

theorem composedReduction_qubit_count (inp : HNNInput) :
    referenceChainLength (nPath inp.n - 1) = 54977 * inp.n - 54896 := by
  have hn : 1 ≤ nPath inp.n := by
    unfold nPath
    have := inp.hn
    omega
  rw [referenceChainLength_paper, Nat.sub_add_cancel hn, (thm_main_part1 inp).1]
  have := inp.hn
  omega

/-- Compose the two decision reductions at a specified positive normalization bound. -/
theorem composed_decision_reduction_from_chart
    (hChart : ∀ t : Fin 9 → ℝ, ‖t‖ ≤ responseChartTargetScale →
      ∃ v, responseChartBox v ∧ responseQuadratic (responseGramForms responsePhysicalGram) v = t) :
    ∃ cstar : ℚ, 0 < cstar ∧ ∀ (inp : HNNInput) (B : ℝ), 1 ≤ B →
      (∀ i a, |(buildPathChain inp).exchange i a| ≤ B) →
      (∀ i a, |(buildPathChain inp).field i a| ≤ B) →
      let n := nPath inp.n
      let δ := inp.δ / (2 * B)
      let α := (cstar : ℝ) * δ^2 / (n : ℝ)^6
      ∃ (H : XYZChain (referenceChainLength (n - 1))) (ω : ℚ) (T : ℚ × ℚ),
        PartIIOutputSpec (Emin (normalizedPathInput inp B).toMatrix) α δ H ω ∧
        (Emin inp.totalHamiltonian ≤ inp.a → Emin H.toMatrix ≤ (T.1 : ℝ)) ∧
        (inp.b ≤ Emin inp.totalHamiltonian → (T.2 : ℝ) ≤ Emin H.toMatrix) ∧
        (cstar : ℝ) * inp.δ^3 / (16 * B^3 * (n : ℝ)^6) ≤ (T.2 : ℝ) - (T.1 : ℝ) := by
  obtain ⟨cstar, hcstar, hReduce⟩ := partII_nonempty_reduction_from_chart hChart
  refine ⟨cstar, hcstar, ?_⟩
  intro inp B hB hExchange hField n δ α
  have hn : 0 < n := by
    dsimp only [n, nPath]
    have := inp.hn
    omega
  have hB₀ : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hδ : 0 < δ := div_pos inp.hδ_pos (by positivity)
  have hδ₁ : δ ≤ 1 := by
    change inp.δ / (2 * B) ≤ 1
    apply (div_le_iff₀ (by positivity : 0 < 2 * B)).2
    have h := inp.hδ_le
    change inp.δ ≤ 1 at h
    linarith
  have hα : 0 < α := by dsimp only [α]; positivity
  let K := normalizedPathInput inp B
  let a := (normalizedPathThresholds inp B).1
  let b := (normalizedPathThresholds inp B).2
  have hGap : b - a = δ := normalizedPathThresholds_gap inp B
  have hab : a < b := sub_pos.mp (hGap.symm ▸ hδ)
  obtain ⟨hS, hE, hF⟩ := normalizedPathInput_bounds inp hB hExchange hField
  obtain ⟨H, ω, hOutput⟩ := hReduce hn K hS hE hF hδ hδ₁
  have hD : PartIIOutputSpec (Emin K.toMatrix) α (b - a) H ω := by
    rw [hGap]
    exact hOutput
  obtain ⟨T, hYes, hNo, hT⟩ := hD.decision_thresholds hα hab
  have hPreserve := normalizedPathThresholds_preserve inp hB₀
  refine ⟨H, ω, T, hOutput, fun h => hYes (hPreserve.1 h), fun h => hNo (hPreserve.2 h), ?_⟩
  have hGapScale : α * (b - a) / 2 = (cstar : ℝ) * inp.δ^3 / (16 * B^3 * (n : ℝ)^6) := by
    rw [hGap]
    dsimp only [α, δ]
    ring
  rwa [← hGapScale]

end QMA1D

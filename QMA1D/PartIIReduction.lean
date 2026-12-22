import QMA1D.PartIIFieldProgram
import QMA1D.ReferenceSourceXYZ

/-! The finite-dimensional Part II reduction, from the checked local chart to the physical output. -/

namespace QMA1D

theorem referenceChainLength_paper (m : ℕ) : referenceChainLength m = 13 * (m + 1) - 10 := by
  unfold referenceChainLength
  omega

theorem referenceChainBondCount_paper (m : ℕ) :
    referenceChainLength m - 1 = 13 * (m + 1) - 11 := by
  unfold referenceChainLength
  omega

/-- A surjective local response chart suffices for the paper's fixed-exchange energy and band bounds. -/
theorem partII_reduction_from_chart
    (hChart : ∀ t : Fin 9 → ℝ, ‖t‖ ≤ responseChartTargetScale →
      ∃ v, responseChartBox v ∧ responseQuadratic (responseGramForms responsePhysicalGram) v = t) :
    ∃ cstar : ℚ, 0 < cstar ∧ ∀ {m : ℕ} (K : XYZChain (m + 1)),
      K.scalar = 0 → (∀ e a, |K.exchange e a| ≤ 1) → (∀ i a, |K.field i a| ≤ 1) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
        ∃ (H : XYZChain (referenceChainLength m)) (ω : ℚ),
          PartIIOutputSpec (Emin K.toMatrix) ((cstar : ℝ) * δ^2 / (m + 1 : ℝ)^6) δ H ω := by
  obtain ⟨M, hM, hProgram⟩ := partII_field_program_from_chart hChart
  obtain ⟨cstar, hcstar, hOutput⟩ := partII_output_of_field_program M hM
  refine ⟨cstar, hcstar, ?_⟩
  intro m K hScalar hExchange hField δ hδ hδ₁
  obtain ⟨P⟩ := hProgram (referenceXYZInteractions K) (referenceXYZInteractions_norm_le K hExchange)
    (referenceXYZLocalTerms K) (referenceXYZLocalTerms_isHermitian K) (referenceXYZLocalTerms_norm_le K hField)
  obtain ⟨H, ω, hH⟩ := hOutput P hδ hδ₁
  rw [referenceLogicalHamiltonian_xyz_energy K hScalar] at hH
  exact ⟨H, ω, hH⟩

end QMA1D

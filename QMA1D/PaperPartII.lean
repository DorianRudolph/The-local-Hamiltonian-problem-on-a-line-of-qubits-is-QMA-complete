import QMA1D.ResponseChartComplete
import QMA1D.ComposedLongitudinal

/-! The finite-dimensional Part II statement with its physical chart proved by the certificates. -/

namespace QMA1D

/-- Every normalized scalarless input has the paper's fixed-exchange output, energy estimate,
and isolated band. The input length is positive. -/
theorem thm_main_part2 :
    ∃ cstar : ℚ, 0 < cstar ∧ ∀ {n : ℕ}, 0 < n → ∀ K : XYZChain n,
      K.scalar = 0 → (∀ e a, |K.exchange e a| ≤ 1) → (∀ i a, |K.field i a| ≤ 1) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
        referenceChainLength (n - 1) = 13 * n - 10 ∧
        ∃ (H : XYZChain (referenceChainLength (n - 1))) (ω : ℚ),
          PartIIOutputSpec (Emin K.toMatrix) ((cstar : ℝ) * δ^2 / (n : ℝ)^6) δ H ω := by
  obtain ⟨cstar, hcstar, hRed⟩ := partII_nonempty_reduction_from_chart
    (fun t ht => (certifiedPhysicalResponseChart t ht).1.exists)
  refine ⟨cstar, hcstar, ?_⟩
  intro n hn K hS hE hF δ hδ hδ₁
  have hn' : 1 ≤ n := hn
  refine ⟨?_, hRed hn K hS hE hF hδ hδ₁⟩
  rw [referenceChainLength_paper, Nat.sub_add_cancel hn']

/-- For a fixed background, the instance-dependent longitudinal fields change only the
prescribed physical core Z coefficients. -/
theorem thm_longitudinal_fields :
    ∃ cstar : ℚ, 0 < cstar ∧ ∀ {m : ℕ} (Hbg : XYZChain (m + 1)), Hbg.scalar = 0 →
      (∀ e a, |Hbg.exchange e a| ≤ 1) → (∀ i a, |Hbg.field i a| ≤ 1) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
        ∃ build : (Fin (m + 1) → ℝ) → XYZChain (referenceChainLength m),
          (∀ u, (∀ i, |u i| ≤ 1) → ∃ ω : ℚ,
            PartIIOutputSpec (Emin (xyzAddLongitudinal Hbg u).toMatrix)
              ((cstar : ℝ) * δ^2 / (m + 1 : ℝ)^6) δ (build u) ω) ∧
          (∀ u v q a, (∀ i, q ≠ referenceLongitudinalSite i ∨ a ≠ .Z) →
            (build u).field q a = (build v).field q a) :=
  partII_longitudinal_reduction_from_chart (fun t ht => (certifiedPhysicalResponseChart t ht).1.exists)

/-- Composing the physical reductions preserves the decision promises with a uniform
inverse-polynomial separation and a fixed set of variable longitudinal addresses. -/
theorem thm_composed_fixed_support :
    ∃ κ : ℝ, 0 < κ ∧ ∃ d : ℕ, ∀ (base : HNNInput) {m : ℕ}, nPath base.n = m+1 →
      ∃ build : HNNInstanceFamily base → XYZChain (referenceChainLength m),
        (∀ x, ∃ (T : ℚ × ℚ),
          (∀ e a, (build x).exchange e a = fixedPhysicalExchange e.val a) ∧
          (∀ i, Real.sqrt (∑ a, ((build x).field i a)^2) < 2) ∧
          (Emin x.val.totalHamiltonian ≤ x.val.a → Emin (build x).toMatrix ≤ (T.1 : ℝ)) ∧
          (x.val.b ≤ Emin x.val.totalHamiltonian → (T.2 : ℝ) ≤ Emin (build x).toMatrix) ∧
          κ / ((x.val.n : ℝ) / x.val.δ)^d ≤ (T.2 : ℝ) - (T.1 : ℝ)) ∧
        (∀ x y q a, (∀ i, q ≠ referenceLongitudinalSite i ∨ a ≠ .Z) →
          (build x).field q a = (build y).field q a) :=
  composed_longitudinal_margin_from_chart (fun t ht => (certifiedPhysicalResponseChart t ht).1.exists)

end QMA1D

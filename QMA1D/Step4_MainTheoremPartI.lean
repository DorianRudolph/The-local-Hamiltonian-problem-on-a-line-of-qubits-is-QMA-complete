import QMA1D.PathReduction

/-! The first reduction of AI-12, with explicit rounded XYZ coefficients. -/

namespace QMA1D

/-- The rounded physical XYZ-plus-fields chain built from an eight-state chain. -/
noncomputable def buildPathChain (inp : HNNInput) : XYZChain (nPath inp.n) :=
  QMA1D.exists_pathReductionXYZ.choose inp

/-- The rounded chain uses the same exchange coefficients for a fixed size and promise gap. -/
theorem buildPathChain_couplings_indep (inp₁ inp₂ : HNNInput)
    (hn : inp₁.n = inp₂.n) (hδ : inp₁.δ = inp₂.δ) :
    ∀ j a, (buildPathChain inp₁).exchange (Fin.cast (by rw [hn]) j) a =
           (buildPathChain inp₂).exchange j a :=
  (QMA1D.exists_pathReductionXYZ.choose_spec.2.1 inp₁ inp₂ hn hδ).1

/-- Only the scalar and the selected mediator Z fields can depend on the input bonds. -/
theorem buildPathChain_fields_indep (inp₁ inp₂ : HNNInput)
    (hn : inp₁.n = inp₂.n) (hδ : inp₁.δ = inp₂.δ) :
    ∀ q a, ¬ QMA1D.pathReadoutAddress (le_trans (by decide : 1 ≤ 2) inp₂.hn) q a →
      (buildPathChain inp₁).field (Fin.cast (by rw [hn]) q) a = (buildPathChain inp₂).field q a :=
  (QMA1D.exists_pathReductionXYZ.choose_spec.2.1 inp₁ inp₂ hn hδ).2

theorem buildPathChain_dyadic (inp : HNNInput) :
    ∃ bits H, buildPathChain inp = QMA1D.xyzChainRound bits H :=
  QMA1D.exists_pathReductionXYZ.choose_spec.2.2.1 inp

/-- All rounded coefficients have a common polynomial bound in the length and inverse gap. -/
theorem buildPathChain_polynomial_coefficients :
    ∃ C : ℝ, 0 < C ∧ ∃ q : ℕ, ∀ inp : HNNInput,
      let bound := C * ((inp.n : ℝ) / inp.δ)^q
      |(buildPathChain inp).scalar| ≤ bound ∧
      (∀ e a, |(buildPathChain inp).exchange e a| ≤ bound) ∧
      (∀ i a, |(buildPathChain inp).field i a| ≤ bound) :=
  QMA1D.exists_pathReductionXYZ.choose_spec.2.2.2

/-- The rounded energy interval in the first reduction of AI-12. -/
theorem pathChain_rounded_bounds (inp : HNNInput) :
    Emin inp.totalHamiltonian - 6 * (inp.δ / 64) ≤ Emin (buildPathChain inp).toMatrix ∧
      Emin (buildPathChain inp).toMatrix ≤ Emin inp.totalHamiltonian + 4 * (inp.δ / 64) :=
  QMA1D.exists_pathReductionXYZ.choose_spec.1 inp

/-- The former symmetric error estimate follows from the AI-12 interval. -/
theorem pathChain_five_eta_bound (inp : HNNInput) :
    let H := buildPathChain inp
    let η := inp.δ / 32
    haveI : NeZero (2 ^ nPath inp.n) := ⟨by positivity⟩
    haveI : NeZero (8 ^ inp.n) := ⟨by positivity⟩
    |Emin H.toMatrix - Emin inp.totalHamiltonian| ≤ 5 * η := by
  change |Emin (buildPathChain inp).toMatrix - Emin inp.totalHamiltonian| ≤ 5 * (inp.δ / 32)
  obtain ⟨hLo, hHi⟩ := pathChain_rounded_bounds inp
  have hδ : 0 < inp.δ := inp.hδ_pos
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Part I reduces an eight-state nearest-neighbor chain to the rounded
XYZ-plus-fields chain on `4229 * n - 4222` qubits within the stated energy budget. -/
theorem thm_main_part1 (inp : HNNInput) :
    let H := buildPathChain inp
    haveI : NeZero (2 ^ nPath inp.n) := ⟨by positivity⟩
    haveI : NeZero (8 ^ inp.n) := ⟨by positivity⟩
    nPath inp.n = 4229 * inp.n - 4222 ∧
    |Emin H.toMatrix - Emin inp.totalHamiltonian| < inp.δ / 4 := by
  refine ⟨nPath_eq inp.n (by have := inp.hn; omega), ?_⟩
  have hBudget := pathChain_five_eta_bound inp
  have hδ : 0 < inp.δ := inp.hδ_pos
  linarith

end QMA1D

import QMA1D.ComposedDecisionReduction

/-! Uniform rounding of the first normalization and the composed inverse-polynomial promise. -/

namespace QMA1D

private theorem exists_pow_two_ge (x : ℝ) : ∃ k : ℕ, x ≤ (2 : ℝ)^k := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt x (by norm_num : (1 : ℝ) < 2)
  exact ⟨k, hk.le⟩

theorem exists_pow_two_in_interval {x : ℝ} (hx : 1 ≤ x) :
    ∃ k : ℕ, x ≤ (2 : ℝ)^k ∧ (2 : ℝ)^k ≤ 2*x := by
  classical
  let k := Nat.find (exists_pow_two_ge x)
  refine ⟨k, Nat.find_spec (exists_pow_two_ge x), ?_⟩
  cases hk : k with
  | zero =>
    rw [pow_zero]
    linarith
  | succ j =>
    have hlt : j < Nat.find (exists_pow_two_ge x) := by
      change j < k
      rw [hk]
      exact Nat.lt_succ_self j
    have hj : (2 : ℝ)^j < x := lt_of_not_ge (Nat.find_min (exists_pow_two_ge x) hlt)
    rw [pow_succ]
    linarith

theorem exists_pathNormalization_polynomial :
    ∃ C : ℝ, 0 < C ∧ ∃ q : ℕ, ∀ inp : HNNInput, ∃ k : ℕ,
      let B := (2 : ℝ)^k
      1 ≤ B ∧ B ≤ C * ((inp.n : ℝ) / inp.δ)^q ∧
      (∀ j a, |(buildPathChain inp).exchange j a| ≤ B) ∧
      (∀ j a, |(buildPathChain inp).field j a| ≤ B) := by
  obtain ⟨C, hC, q, hCoeffs⟩ := buildPathChain_polynomial_coefficients
  let A := max 1 C
  have hA : 1 ≤ A := le_max_left _ _
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  refine ⟨2*A, by positivity, q, fun inp => ?_⟩
  let X := (inp.n : ℝ) / inp.δ
  have hδ : 0 < inp.δ := inp.hδ_pos
  have hδ₁ : inp.δ ≤ 1 := inp.hδ_le
  have hn' : 1 ≤ inp.n := by have := inp.hn; omega
  have hn : (1 : ℝ) ≤ inp.n := by exact_mod_cast hn'
  have hX : 1 ≤ X := (le_div_iff₀ hδ).2 (by linarith)
  have hAX : 1 ≤ A * X^q := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hX)
  obtain ⟨k, hk, hk'⟩ := exists_pow_two_in_interval hAX
  obtain ⟨_, hExchange, hField⟩ := hCoeffs inp
  have hBound : C * X^q ≤ (2 : ℝ)^k :=
    (mul_le_mul_of_nonneg_right (le_max_right 1 C) (pow_nonneg (zero_le_one.trans hX) _)).trans hk
  refine ⟨k, hAX.trans hk, ?_, fun j a => (hExchange j a).trans hBound, fun j a => (hField j a).trans hBound⟩
  exact hk'.trans_eq (by ring)

theorem composedPromiseGrowth (inp : HNNInput) {B C c : ℝ} {q : ℕ}
    (hB : 1 ≤ B) (hC : 0 < C) (hc : 0 < c) (hBound : B ≤ C * ((inp.n : ℝ) / inp.δ)^q) :
    (c / (16 * C^3 * (4229 : ℝ)^6)) / ((inp.n : ℝ) / inp.δ)^(3*q + 9) ≤
      c * inp.δ^3 / (16 * B^3 * (nPath inp.n : ℝ)^6) := by
  let X := (inp.n : ℝ) / inp.δ
  have hδ : 0 < inp.δ := inp.hδ_pos
  have hδ₁ : inp.δ ≤ 1 := inp.hδ_le
  have hn' : 1 ≤ inp.n := by have := inp.hn; omega
  have hn : (1 : ℝ) ≤ inp.n := by exact_mod_cast hn'
  have hn₀ : 0 < (inp.n : ℝ) := zero_lt_one.trans_le hn
  have hX : 0 < X := div_pos hn₀ hδ
  have hnX : (inp.n : ℝ) ≤ X := (le_div_iff₀ hδ).2 (mul_le_of_le_one_right hn₀.le hδ₁)
  have hδX : 1 / X ≤ inp.δ := (div_le_iff₀ hX).2 (by dsimp only [X]; field_simp [ne_of_gt hδ]; linarith)
  have hN' : nPath inp.n ≤ 4229 * inp.n := by rw [(thm_main_part1 inp).1]; omega
  have hN : (nPath inp.n : ℝ) ≤ 4229 * (inp.n : ℝ) := by exact_mod_cast hN'
  have hN₀ : 0 < (nPath inp.n : ℝ) := by
    have : 0 < nPath inp.n := by unfold nPath; have := inp.hn; omega
    exact_mod_cast this
  have hNX : (nPath inp.n : ℝ) ≤ 4229 * X := hN.trans (mul_le_mul_of_nonneg_left hnX (by norm_num))
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hDen : 16 * B^3 * (nPath inp.n : ℝ)^6 ≤ 16 * (C * X^q)^3 * (4229 * X)^6 := by gcongr
  calc
    _ = c * (1 / X)^3 / (16 * (C * X^q)^3 * (4229 * X)^6) := by
      change (c / (16 * C^3 * (4229 : ℝ)^6)) / X^(3*q + 9) = _
      rw [pow_add, Nat.mul_comm 3 q, pow_mul, one_div_pow, mul_pow, mul_pow]
      field_simp [ne_of_gt hC, ne_of_gt hX]
    _ ≤ c * inp.δ^3 / (16 * (C * X^q)^3 * (4229 * X)^6) := by gcongr
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hDen

/-- Composing the two reductions gives a promise bounded below by a uniform inverse polynomial. -/
theorem composed_polynomial_margin_from_chart
    (hChart : ∀ t : Fin 9 → ℝ, ‖t‖ ≤ responseChartTargetScale →
      ∃ v, responseChartBox v ∧ responseQuadratic (responseGramForms responsePhysicalGram) v = t) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ d : ℕ, ∀ inp : HNNInput,
      ∃ (H : XYZChain (referenceChainLength (nPath inp.n - 1))) (T : ℚ × ℚ),
        (∀ e a, H.exchange e a = fixedPhysicalExchange e.val a) ∧
        (∀ i, Real.sqrt (∑ a, (H.field i a)^2) < 2) ∧
        (Emin inp.totalHamiltonian ≤ inp.a → Emin H.toMatrix ≤ (T.1 : ℝ)) ∧
        (inp.b ≤ Emin inp.totalHamiltonian → (T.2 : ℝ) ≤ Emin H.toMatrix) ∧
        κ / ((inp.n : ℝ) / inp.δ)^d ≤ (T.2 : ℝ) - (T.1 : ℝ) := by
  obtain ⟨C, hC, q, hNorm⟩ := exists_pathNormalization_polynomial
  obtain ⟨cstar, hcstar, hComp⟩ := composed_decision_reduction_from_chart hChart
  have hc : 0 < (cstar : ℝ) := by exact_mod_cast hcstar
  refine ⟨(cstar : ℝ) / (16 * C^3 * (4229 : ℝ)^6), by positivity, 3*q + 9, fun inp => ?_⟩
  obtain ⟨k, hB, hBound, hE, hF⟩ := hNorm inp
  obtain ⟨H, ω, T, hSpec, hYes, hNo, hGap⟩ := hComp inp ((2 : ℝ)^k) hB hE hF
  exact ⟨H, T, hSpec.exchange_word, hSpec.local_field_length, hYes, hNo,
    (composedPromiseGrowth inp hB hC hc hBound).trans hGap⟩

end QMA1D

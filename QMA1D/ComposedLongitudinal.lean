import QMA1D.ComposedPolynomialMargin
import QMA1D.LongitudinalBackground

/-! Fixed-background decision reductions for each source length and promise gap. -/

namespace QMA1D

noncomputable section

/-- Source instances sharing the same length and promise gap as a representative. -/
def HNNInstanceFamily (base : HNNInput) := {inp : HNNInput // inp.n = base.n ∧ inp.δ = base.δ}

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
/-- The composed decision reduction gives one output family at each source length and gap.
Its variable field addresses are contained in the longitudinal core coordinates. -/
theorem composed_longitudinal_margin_from_chart
    (hChart : ∀ t : Fin 9 → ℝ, ‖t‖ ≤ responseChartTargetScale →
      ∃ v, responseChartBox v ∧ responseQuadratic (responseGramForms responsePhysicalGram) v = t) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ d : ℕ, ∀ (base : HNNInput) {m : ℕ}, nPath base.n = m+1 →
      ∃ build : HNNInstanceFamily base → XYZChain (referenceChainLength m),
        (∀ x, ∃ (T : ℚ × ℚ),
          (∀ e a, (build x).exchange e a = fixedPhysicalExchange e.val a) ∧
          (∀ i, Real.sqrt (∑ a, ((build x).field i a)^2) < 2) ∧
          (Emin x.val.totalHamiltonian ≤ x.val.a → Emin (build x).toMatrix ≤ (T.1 : ℝ)) ∧
          (x.val.b ≤ Emin x.val.totalHamiltonian → (T.2 : ℝ) ≤ Emin (build x).toMatrix) ∧
          κ / ((x.val.n : ℝ) / x.val.δ)^d ≤ (T.2 : ℝ) - (T.1 : ℝ)) ∧
        (∀ x y q a, (∀ i, q ≠ referenceLongitudinalSite i ∨ a ≠ .Z) →
          (build x).field q a = (build y).field q a) := by
  classical
  obtain ⟨cstar, hcstar, hReduce⟩ := partII_longitudinal_reduction_from_chart hChart
  obtain ⟨C, hC, q, hCoeffs⟩ := buildPathChain_polynomial_coefficients
  let A := max 1 C
  have hA : 1 ≤ A := le_max_left _ _
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hc : 0 < (cstar : ℝ) := by exact_mod_cast hcstar
  refine ⟨(cstar : ℝ) / (16 * (2*A)^3 * (4229 : ℝ)^6), by positivity, 3*q+9, ?_⟩
  intro base m hSize
  let X := (base.n : ℝ) / base.δ
  have hδ₀ : 0 < base.δ := base.hδ_pos
  have hδ₀₁ : base.δ ≤ 1 := base.hδ_le
  have hn' : 1 ≤ base.n := by have := base.hn; omega
  have hn : (1 : ℝ) ≤ base.n := by exact_mod_cast hn'
  have hX : 1 ≤ X := (le_div_iff₀ hδ₀).2 (by linarith)
  have hAX : 1 ≤ A * X^q := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hX)
  obtain ⟨k, hk, hk'⟩ := exists_pow_two_in_interval hAX
  let B := (2 : ℝ)^k
  have hB : 1 ≤ B := hAX.trans hk
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hBX : B ≤ (2*A) * X^q := hk'.trans_eq (by ring)
  have hCx : C * X^q ≤ B :=
    (mul_le_mul_of_nonneg_right (le_max_right 1 C) (pow_nonneg (zero_le_one.trans hX) _)).trans hk
  let baseIndex : HNNInstanceFamily base := ⟨base, rfl, rfl⟩
  let G (x : HNNInstanceFamily base) : XYZChain (m+1) :=
    xyzChainCast ((congrArg nPath x.property.1).trans hSize) (normalizedPathInput x.val B)
  have hG (x : HNNInstanceFamily base) : (G x).scalar = 0 ∧
      (∀ e a, |(G x).exchange e a| ≤ 1) ∧ (∀ i a, |(G x).field i a| ≤ 1) := by
    obtain ⟨_, hE, hF⟩ := hCoeffs x.val
    have hX' : ((x.val.n : ℝ) / x.val.δ) = X := by simp only [X, x.property.1, x.property.2]
    change (∀ e a, |(buildPathChain x.val).exchange e a| ≤ C * ((x.val.n : ℝ)/x.val.δ)^q) at hE
    change (∀ i a, |(buildPathChain x.val).field i a| ≤ C * ((x.val.n : ℝ)/x.val.δ)^q) at hF
    rw [hX'] at hE hF
    obtain ⟨hS, he, hf⟩ := normalizedPathInput_bounds x.val hB
      (fun e a => (hE e a).trans hCx) (fun i a => (hF i a).trans hCx)
    exact ⟨(xyzChainCast_scalar _ _).trans hS, fun e a => by simp only [G, xyzChainCast_exchange]; exact he _ a,
      fun i a => by simp only [G, xyzChainCast_field]; exact hf _ a⟩
  let p (i : Fin (m+1)) := pathReadoutAddress hn' (Fin.cast hSize.symm i) .Z
  have hEqualExchange (x : HNNInstanceFamily base) : (G baseIndex).exchange = (G x).exchange := by
    funext j a
    simp only [G, xyzChainCast_exchange]
    change (1 / B) * (buildPathChain base).exchange _ a = (1 / B) * (buildPathChain x.val).exchange _ a
    congr 1
    symm
    simpa only [Fin.cast_cast] using (buildPathChain_couplings_indep x.val base x.property.1 x.property.2
      (Fin.cast (congrArg (· - 1) hSize.symm) j) a)
  have hEqualField (x : HNNInstanceFamily base) (i : Fin (m+1)) (a : PauliAxis) (ha : ¬(p i ∧ a = .Z)) :
      (G baseIndex).field i a = (G x).field i a := by
    have hRead : ¬pathReadoutAddress hn' (Fin.cast hSize.symm i) a := by
      rintro ⟨e, j, h⟩
      have ha' : a = .Z := congrArg Prod.snd h
      subst a
      exact ha ⟨⟨e, j, h⟩, rfl⟩
    simp only [G, xyzChainCast_field]
    change (1 / B) * (buildPathChain base).field _ a = (1 / B) * (buildPathChain x.val).field _ a
    congr 1
    symm
    simpa only [Fin.cast_cast] using (buildPathChain_fields_indep x.val base x.property.1 x.property.2
      (Fin.cast hSize.symm i) a hRead)
  let δ := base.δ / (2 * B)
  have hδ : 0 < δ := div_pos hδ₀ (by positivity)
  have hδ₁ : δ ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2 * B)).mpr (by linarith)
  let Hbg := longitudinalBackground p (G baseIndex)
  let u (x : HNNInstanceFamily base) := longitudinalCoordinates p (G x)
  have hRep (x : HNNInstanceFamily base) : xyzAddLongitudinal Hbg (u x) = G x :=
    xyzAddLongitudinal_background p _ _ ((hG baseIndex).1.trans (hG x).1.symm) (hEqualExchange x) (hEqualField x)
  obtain ⟨F, hSpec, hSupport⟩ := hReduce Hbg (hG baseIndex).1 (hG baseIndex).2.1
    (longitudinalBackground_coefficients p _ (hG baseIndex).2.2) hδ hδ₁
  refine ⟨fun x => F (u x), ?_, fun x y q a hs => hSupport (u x) (u y) q a hs⟩
  intro x
  obtain ⟨ω, hOutput⟩ := hSpec (u x) (longitudinalCoordinates_bound p _ (hG x).2.2)
  rw [hRep] at hOutput
  dsimp only [G] at hOutput
  rw [xyzChainCast_energy] at hOutput
  let α := (cstar : ℝ) * δ^2 / (m+1 : ℝ)^6
  let a := (normalizedPathThresholds x.val B).1
  let b := (normalizedPathThresholds x.val B).2
  have hGap : b - a = δ := (normalizedPathThresholds_gap x.val B).trans (by rw [x.property.2])
  have hab : a < b := sub_pos.mp (hGap.symm ▸ hδ)
  have hα : 0 < α := by dsimp only [α]; positivity
  have hSpec' : PartIIOutputSpec (Emin (normalizedPathInput x.val B).toMatrix) α (b-a) (F (u x)) ω := by
    rw [hGap]
    exact hOutput
  obtain ⟨T, hYes, hNo, hMargin⟩ := hSpec'.decision_thresholds hα hab
  have hPreserve := normalizedPathThresholds_preserve x.val hB₀
  refine ⟨T, hOutput.exchange_word, hOutput.local_field_length,
    fun h => hYes (hPreserve.1 h), fun h => hNo (hPreserve.2 h), ?_⟩
  have hLength : (nPath x.val.n : ℝ) = (m+1 : ℝ) := by exact_mod_cast (congrArg nPath x.property.1).trans hSize
  have hMarginEq : α * (b-a) / 2 = (cstar : ℝ) * x.val.δ^3 / (16 * B^3 * (nPath x.val.n : ℝ)^6) := by
    rw [hGap, hLength, x.property.2]
    dsimp only [α, δ]
    have hm : (m + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hB₀.ne', hm] <;> ring
  have hBX' : B ≤ (2*A) * ((x.val.n : ℝ) / x.val.δ)^q := by
    rw [x.property.1, x.property.2]
    exact hBX
  rw [hMarginEq] at hMargin
  exact (composedPromiseGrowth x.val hB (by positivity : 0 < 2*A) hc hBX').trans hMargin

end

end QMA1D

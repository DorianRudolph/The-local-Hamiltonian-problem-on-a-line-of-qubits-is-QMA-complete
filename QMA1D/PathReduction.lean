import QMA1D.PathXYZRounded
import QMA1D.PathFieldSupport
import QMA1D.PathPhysicalNorm

/-! A common dyadic scale and rounding rule for inputs of the same size and promise gap. -/

namespace QMA1D

noncomputable section

private theorem dyadic_step_incompatible {x : ℝ} {a b : ℕ}
    (hab : a < b) (ha : (1 / 2 : ℝ) ^ a ≤ x) (hb : x / 2 < (1 / 2 : ℝ) ^ b) : False := by
  have hp : (1 / 2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ (a + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hab)
  rw [pow_succ] at hp
  linarith

private theorem dyadic_choice_unique {x d : ℝ} {a b : ℕ}
    (ha₁ : x / (2 * d) < (1 / 2 : ℝ) ^ a) (ha₂ : (1 / 2 : ℝ) ^ a ≤ x / d)
    (hb₁ : x / (2 * d) < (1 / 2 : ℝ) ^ b) (hb₂ : (1 / 2 : ℝ) ^ b ≤ x / d) : a = b := by
  have hs : x / (2 * d) = (x / d) / 2 := by rw [div_div, mul_comm d 2]
  rw [hs] at ha₁ hb₁
  exact le_antisymm (le_of_not_gt (fun h => dyadic_step_incompatible h hb₂ ha₁))
    (le_of_not_gt (fun h => dyadic_step_incompatible h ha₂ hb₁))

private def pathXYZFromDyadics {n : ℕ} (hn : 1 ≤ n) (G Cparent Cread B : ℚ)
    (η : ℝ) (k j : ℕ) (left right : ℝ × (Fin 63 → ℝ)) (center : ℝ × (Fin medD → ℝ))
    (u : Fin (n - 1) → Fin medD → ℝ) : XYZChain (nPath n) :=
  let s := (1 / 2 : ℝ) ^ k
  let t := s ^ 253
  let τ := (1 / 2 : ℝ) ^ j
  let R := (n : ℝ) * ((Cparent : ℝ) / t ^ 127)
  let Gtab := (G : ℝ) / (t ^ 126 * s ^ 126)
  let N := ((n - 1 : ℕ) : ℝ)
  let M := N * ((B : ℝ) / τ ^ 8191) + (R + N * ((Cread : ℝ) * Gtab / τ ^ mStar))
  pathPhysicalXYZ hn (parentPenaltyScale pathParentGap M η) t s τ left right center u

private theorem rounded_pathXYZFromDyadics_congr {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hn : n₁ = n₂)
    (G Cparent Cread B : ℚ) {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη : η₁ = η₂)
    {k₁ j₁ k₂ j₂ : ℕ} (hk : k₁ = k₂) (hj : j₁ = j₂)
    (left right : ℝ × (Fin 63 → ℝ)) (center : ℝ × (Fin medD → ℝ))
    (u : Fin (n₁ - 1) → Fin medD → ℝ) (v : Fin (n₂ - 1) → Fin medD → ℝ) :
    let H₁ := xyzChainRound (xyzRoundingBits (nPath n₁) hη₁)
      (pathXYZFromDyadics hn₁ G Cparent Cread B η₁ k₁ j₁ left right center u)
    let H₂ := xyzChainRound (xyzRoundingBits (nPath n₂) hη₂)
      (pathXYZFromDyadics hn₂ G Cparent Cread B η₂ k₂ j₂ left right center v)
    (∀ e a, H₁.exchange (Fin.cast (by rw [hn]) e) a = H₂.exchange e a) ∧
    (∀ q a, ¬ pathReadoutAddress hn₂ q a → H₁.field (Fin.cast (by rw [hn]) q) a = H₂.field q a) := by
  subst n₂ η₂ k₂ j₂
  constructor
  · intro e a
    simp only [xyzChainRound, Fin.cast_eq_self, pathXYZFromDyadics]
    apply congrArg (fun x : ℝ => (roundDyadic (xyzRoundingBits (nPath n₁) hη₁) x : ℝ))
    exact pathPhysicalXYZ_exchange_indep hn₁ _ _ _ _ left right center u v e a
  · intro q a h
    simp only [xyzChainRound, Fin.cast_eq_self, pathXYZFromDyadics]
    apply congrArg (fun x : ℝ => (roundDyadic (xyzRoundingBits (nPath n₁) hη₁) x : ℝ))
    exact pathPhysicalXYZ_field_indep hn₁ _ _ _ _ left right center u v q a h

private def pathAccuracy (inp : HNNInput) : ℝ := inp.δ / 64

private theorem pathAccuracy_pos (inp : HNNInput) : 0 < pathAccuracy inp := by
  unfold pathAccuracy HNNInput.δ
  linarith [inp.hδ_pos]

private theorem pathAccuracy_le_one (inp : HNNInput) : pathAccuracy inp ≤ 1 := by
  unfold pathAccuracy HNNInput.δ
  linarith [inp.hδ_le]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
set_option exponentiation.threshold 8192 in
set_option linter.constructorNameAsVariable false in
/-- The rounded first reduction has a common exchange table for inputs of
the same size and gap, and achieves the paper's asymmetric energy interval. -/
theorem exists_pathReductionXYZ :
    ∃ build : (inp : HNNInput) → XYZChain (nPath inp.n),
      (∀ inp, Emin inp.totalHamiltonian - 6 * (inp.δ / 64) ≤ Emin (build inp).toMatrix ∧
        Emin (build inp).toMatrix ≤ Emin inp.totalHamiltonian + 4 * (inp.δ / 64)) ∧
      (∀ (inp₁ inp₂ : HNNInput) (hn : inp₁.n = inp₂.n), inp₁.δ = inp₂.δ →
        (∀ e a, (build inp₁).exchange (Fin.cast (by rw [hn]) e) a = (build inp₂).exchange e a) ∧
        (∀ q a, ¬ pathReadoutAddress (le_trans (by decide : 1 ≤ 2) inp₂.hn) q a →
          (build inp₁).field (Fin.cast (by rw [hn]) q) a = (build inp₂).field q a)) ∧
      (∀ inp, ∃ bits H, build inp = xyzChainRound bits H) ∧
      (∃ C : ℝ, 0 < C ∧ ∃ q : ℕ, ∀ inp,
        let bound := C * ((inp.n : ℝ) / inp.δ)^q
        |(build inp).scalar| ≤ bound ∧
        (∀ e a, |(build inp).exchange e a| ≤ bound) ∧
        (∀ i a, |(build inp).field i a| ≤ bound)) := by
  obtain ⟨G, Cparent, Cread, B, cSite, cMed, left, right, center, hG, hCparent, hCread, hB,
    hcSite, hcMed, hBlock⟩ := exists_pathPhysicalBlock_energy_and_norm
  have hInput (inp : HNNInput) := hBlock inp (pathAccuracy_pos inp) (pathAccuracy_le_one inp)
  choose k j u h using hInput
  let H (inp : HNNInput) :=
    pathXYZFromDyadics (le_trans (by decide : 1 ≤ 2) inp.hn) G Cparent Cread B (pathAccuracy inp)
      (k inp) (j inp) left right center (u inp)
  let build (inp : HNNInput) := xyzChainRound (xyzRoundingBits (nPath inp.n) (pathAccuracy_pos inp)) (H inp)
  refine ⟨build, ?_, ?_, fun inp => ⟨xyzRoundingBits (nPath inp.n) (pathAccuracy_pos inp), H inp, rfl⟩, ?_⟩
  · intro inp
    have hPhys := (h inp).2.2.2.2.2.1
    have hExact : Emin inp.totalHamiltonian - 5 * pathAccuracy inp ≤ Emin (H inp).toMatrix ∧
        Emin (H inp).toMatrix ≤ Emin inp.totalHamiltonian + 3 * pathAccuracy inp := by
      unfold H pathXYZFromDyadics
      rw [pathPhysicalXYZ_energy]
      exact hPhys
    have hRound : |Emin (build inp).toMatrix - Emin (H inp).toMatrix| ≤ pathAccuracy inp :=
      (xyzChainRound_energy _ _).trans (xyzRoundingBits_spec _ (pathAccuracy_pos inp))
    obtain ⟨hRL, hRU⟩ := abs_le.mp hRound
    change Emin inp.totalHamiltonian - 6 * pathAccuracy inp ≤ Emin (build inp).toMatrix ∧
      Emin (build inp).toMatrix ≤ Emin inp.totalHamiltonian + 4 * pathAccuracy inp
    exact ⟨by linarith [hExact.1], by linarith [hExact.2]⟩
  · intro inp₁ inp₂ hn hδ
    have hη : pathAccuracy inp₁ = pathAccuracy inp₂ := congrArg (fun δ : ℝ => δ / 64) hδ
    have h₁ := h inp₁
    have h₂ := h inp₂
    dsimp only at h₁ h₂
    have hk : k inp₁ = k inp₂ :=
      dyadic_choice_unique (by simpa only [hn, hη] using h₁.1)
        (by simpa only [hn, hη] using h₁.2.1) h₂.1 h₂.2.1
    have hj : j inp₁ = j inp₂ :=
      dyadic_choice_unique (by simpa only [hn, hη, hk] using h₁.2.2.1)
        (by simpa only [hn, hη, hk] using h₁.2.2.2.1) h₂.2.2.1 h₂.2.2.2.1
    exact rounded_pathXYZFromDyadics_congr _ _ hn G Cparent Cread B
      (pathAccuracy_pos inp₁) (pathAccuracy_pos inp₂) hη hk hj left right center (u inp₁) (u inp₂)
  · have hGR : 0 < (G : ℝ) := by exact_mod_cast hG
    have hCR : 0 < (Cparent : ℝ) := by exact_mod_cast hCparent
    obtain ⟨Bsite, hBsite, q, hSite⟩ := partI_site_terms_growth hGR hCR
      (show 0 < (cSite : ℝ) by exact_mod_cast hcSite)
    obtain ⟨Bmed, hBmed, d, hMed⟩ := partI_mediator_terms_growth
      (show 0 < (B : ℝ) by exact_mod_cast hB) (show 0 < (Cread : ℝ) by exact_mod_cast hCread)
      (show 0 < (cMed : ℝ) by exact_mod_cast hcMed) hBsite q mStar
    let C := ((2*Bmed + Bmed^2 + 1) / pathParentGap + 1) * (4 * pathParentNormConstant) + Bmed + 1
    have hC : 0 < C := by
      dsimp only [C]
      have := pathParentGap_pos
      have := pathParentNormConstant_pos
      positivity
    refine ⟨C * (64 : ℝ)^(2*d + 2), by positivity, 2*d + 2, fun inp => ?_⟩
    let η := pathAccuracy inp
    let s := (1 / 2 : ℝ) ^ k inp
    let t := s ^ 253
    let τ := (1 / 2 : ℝ) ^ j inp
    let R := (inp.n : ℝ) * ((Cparent : ℝ) / t ^ 127)
    let Gtab := (G : ℝ) / (t ^ 126 * s ^ 126)
    let N := ((inp.n - 1 : ℕ) : ℝ)
    let M := N * ((B : ℝ) / τ ^ 8191) + (R + N * ((Cread : ℝ) * Gtab / τ ^ mStar))
    have hn' : 1 ≤ inp.n := le_trans (by decide : 1 ≤ 2) inp.hn
    have hn : (1 : ℝ) ≤ inp.n := by exact_mod_cast hn'
    have hη := pathAccuracy_pos inp
    have hη₁ := pathAccuracy_le_one inp
    have hs : 0 < s := pow_pos (by norm_num) _
    have ht : 0 < t := pow_pos hs _
    have hR₀ : 0 ≤ R := by dsimp only [R]; positivity
    have hG₀ : 0 ≤ Gtab := by dsimp only [Gtab]; positivity
    have hNn : N ≤ (inp.n : ℝ) := Nat.cast_le.mpr (Nat.sub_le inp.n 1)
    have hLo : (cSite : ℝ) * η / (2 * (inp.n : ℝ)^2) < s := (h inp).1
    have hτ : (cMed : ℝ) * η / (2 * (1 + R + (inp.n : ℝ) * max 1 Gtab)^2) < τ :=
      (h inp).2.2.1
    obtain ⟨hR, hGtab⟩ := hSite hn hη hη₁ hLo.le
    have hGrowth : M ≤ Bmed * ((inp.n : ℝ) / η)^d :=
      hMed hn (Nat.cast_nonneg _) hNn hη hη₁ hR₀ hG₀ hR hGtab hτ.le
    have hUN : opNorm (pathPhysicalPerturbation t s τ left right center (u inp)) ≤ M :=
      (h inp).2.2.2.2.2.2
    have hM : 0 ≤ M := (operatorNorm_nonneg _).trans hUN
    have hNorm := pathPhysicalXYZ_norm_le hn' (parentPenaltyScale pathParentGap M η)
      t s τ left right center (u inp) hUN
    obtain ⟨hScalar, hExchange, hField⟩ := xyzChainRound_coefficient_bound _
      (xyzRoundingBits (nPath inp.n) hη) hNorm
    have hBudget := pathRoundedCoefficientBudget_growth hn hη hη₁ hM hBmed hGrowth
    have hδ : 0 < inp.δ := inp.hδ_pos
    have hRatio : (inp.n : ℝ) / η = 64 * ((inp.n : ℝ) / inp.δ) := by
      dsimp only [η, pathAccuracy]
      field_simp [ne_of_gt hδ] <;> ring
    change (parentPenaltyScale pathParentGap M η : ℝ) * (4 * (inp.n : ℝ) * pathParentNormConstant) + M + 1 ≤
      C * ((inp.n : ℝ) / η)^(2*d + 2) at hBudget
    have hPower : C * ((inp.n : ℝ) / η)^(2*d + 2) =
        (C * (64 : ℝ)^(2*d + 2)) * ((inp.n : ℝ) / inp.δ)^(2*d + 2) := by
      rw [hRatio, mul_pow, mul_assoc C]
    rw [hPower] at hBudget
    exact ⟨hScalar.trans hBudget, fun e a => (hExchange e a).trans hBudget,
      fun i a => (hField i a).trans hBudget⟩

end
end QMA1D

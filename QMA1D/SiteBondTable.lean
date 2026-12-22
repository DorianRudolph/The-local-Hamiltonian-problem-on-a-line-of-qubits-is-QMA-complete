import QMA1D.BondTensorBasis
import QMA1D.SiteBasisBounds

/-! Lookup-table synthesis for an edge of the AI-12 chain. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

/-- Which attached auxiliary provides the occupation label for a bond. -/
inductive SitePort
  | single
  | first
  | second

namespace SitePort

abbrev Index : SitePort → Type
  | .single => Fin 64 × Fin 8
  | .first | .second => Fin 64 × (Fin 64 × Fin 8)

instance (p : SitePort) : Fintype p.Index := by cases p <;> infer_instance
instance (p : SitePort) : DecidableEq p.Index := by cases p <;> infer_instance
instance (p : SitePort) : Nonempty p.Index := by cases p <;> infer_instance

def label : (p : SitePort) → p.Index → Fin 64
  | .single, i => i.1
  | .first, i => i.1
  | .second, i => i.2.1

def projector (p : SitePort) (k : Fin 64) : Matrix p.Index p.Index ℂ :=
  siteOccupationProjection p.label k

def encoding : (p : SitePort) → ℂ → Matrix p.Index (Fin 8) ℂ
  | .single, t => siteNormalizedTransfer (siteTransferOne (m := 63) auxSiteLadder t contactA)
  | .first, t => siteNormalizedTransfer (siteTransferTwo (m := 63) auxSiteLadder t contactA)
  | .second, t => siteNormalizedTransfer (siteTransferTwo (m := 63) auxSiteLadder t contactA)

def effect (p : SitePort) (t : ℂ) (k : Fin 64) : Matrix (Fin 8) (Fin 8) ℂ :=
  matrixPullback (p.encoding t) (p.projector k)

def scaledEffect : SitePort → ℂ → Fin 64 → Matrix (Fin 8) (Fin 8) ℂ
  | .single, t, k => siteOneScaledMoment auxSiteLadder t contactA k
  | .first, t, k => siteTwoScaledMoment auxSiteLadder t contactA k
  | .second, t, k => siteTwoScaledMoment auxSiteLadder t contactA k

def scale (t : ℂ) (k : Fin 64) : ℝ :=
  centralProduct auxSiteLadder k / Complex.normSq t ^ k.val

theorem scale_nonneg (t : ℂ) (k : Fin 64) : 0 ≤ scale t k :=
  div_nonneg (Finset.prod_nonneg fun _ _ => Complex.normSq_nonneg _) (pow_nonneg (Complex.normSq_nonneg _) _)

attribute [local irreducible] auxSiteLadder contactA siteOneScaledMoment siteTwoScaledMoment

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem scaledEffect_eq (p : SitePort) (t : ℂ) (k : Fin 64) (ht : t ≠ 0) :
    p.scaledEffect t k = (scale t k : ℂ) • p.effect t k := by
  have hf : ∀ r < 63, auxSiteLadder r ≠ 0 := fun _ => auxSiteLadder_ne_zero
  symm
  cases p <;> simp only [scale, effect, encoding, projector, scaledEffect, siteOneScaledMoment, siteTwoScaledMoment]
  · exact siteNormalizedOne_rescaled_occupation auxSiteLadder t contactA k hf ht
  · exact siteNormalizedTwo_first_rescaled_occupation auxSiteLadder t contactA k hf ht
  · exact siteNormalizedTwo_second_rescaled_occupation auxSiteLadder t contactA k hf ht

theorem scaledEffect_isHermitian (p : SitePort) (t : ℂ) (k : Fin 64) (ht : t ≠ 0) :
    (p.scaledEffect t k).IsHermitian := by
  rw [p.scaledEffect_eq t k ht]
  exact (site_occupation_effect_hermitian (p.encoding t) p.label k).smul (Complex.conj_ofReal _)

theorem encoding_isometry (p : SitePort) (t : ℂ) : (p.encoding t)ᴴ * p.encoding t = 1 := by
  cases p
  · exact siteNormalizedTransfer_isometry _ (siteTransferOne_injective auxSiteLadder t contactA)
  · exact siteNormalizedTransfer_isometry _ (siteTransferTwo_injective auxSiteLadder t contactA)
  · exact siteNormalizedTransfer_isometry _ (siteTransferTwo_injective auxSiteLadder t contactA)

end SitePort

/-- Diagonal lookup table in the two sites' occupation coordinates. -/
def siteBondLookup (p q : SitePort) (g : Fin 64 × Fin 64 → ℝ) :
    Matrix (p.Index × q.Index) (p.Index × q.Index) ℂ :=
  Matrix.diagonal (fun x => (g (p.label x.1, q.label x.2) : ℂ))

theorem siteBondLookup_eq_sum (p q : SitePort) (g : Fin 64 × Fin 64 → ℝ) :
    siteBondLookup p q g =
      ∑ a : Fin 64 × Fin 64, (g a : ℂ) • (p.projector a.1 ⊗ₖ q.projector a.2) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases hij : i = j <;> by_cases hkl : k = l
  · subst j
    subst l
    simp only [siteBondLookup, SitePort.projector, siteOccupationProjection, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.diagonal_apply_eq, Matrix.kronecker_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (p.label i, q.label k)]
    · simp
    · intro a _ ha
      by_cases h₁ : p.label i = a.1
      · have h₂ : q.label k ≠ a.2 := fun h₂ => ha (Prod.ext h₁.symm h₂.symm)
        simp [h₂]
      · simp [h₁]
    · simp
  all_goals
    simp [siteBondLookup, SitePort.projector, siteOccupationProjection, hij, hkl]

theorem siteBondLookup_compression (p q : SitePort) (t s : ℂ) (g : Fin 64 × Fin 64 → ℝ) :
    matrixPullback (p.encoding t ⊗ₖ q.encoding s) (siteBondLookup p q g) =
      ∑ a : Fin 64 × Fin 64, (g a : ℂ) • (p.effect t a.1 ⊗ₖ q.effect s a.2) := by
  rw [siteBondLookup_eq_sum, map_sum]
  simp only [map_smul, matrixPullback_kronecker, SitePort.effect]

private theorem sitePort_coeff_bound :
    ∃ (C t₀ : ℝ), 0 < C ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ (p : SitePort) (t : ℂ), ‖t‖ ≤ t₀ →
      ∀ u : Fin 64 → ℂ, ‖u‖ ≤ C * opNorm (∑ k, u k • p.scaledEffect t k) := by
  obtain ⟨C, t₀, hC, h₀, h₁, h⟩ := auxSite_scaled_basis_norm_bounds
  refine ⟨C, t₀, hC, h₀, h₁, fun p t ht u => ?_⟩
  cases p
  · exact (h t ht u).1.2
  · exact (h t ht u).2.2
  · exact (h t ht u).2.2

private def siteProductMass : ℝ := ∑ k : Fin 64, centralProduct auxSiteLadder k

private theorem nonnegative_term_le_sum {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (h : ∀ i, 0 ≤ f i) (k : ι) : f k ≤ ∑ j, f j :=
  Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ k)

private theorem siteProduct_le_mass (k : Fin 64) : centralProduct auxSiteLadder k ≤ siteProductMass :=
  nonnegative_term_le_sum (fun j : Fin 64 => centralProduct auxSiteLadder j)
    (fun _ => Finset.prod_nonneg fun _ _ => Complex.normSq_nonneg _) k

private theorem siteProductMass_nonneg : 0 ≤ siteProductMass :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => Complex.normSq_nonneg _

attribute [local irreducible] siteProductMass

private theorem normSq_real_pow (t : ℝ) (k : ℕ) : Complex.normSq (t : ℂ) ^ k = t ^ (2 * k) := by
  rw [Complex.normSq_ofReal, ← pow_two, pow_mul]

private theorem scale_real_le (t : ℝ) (ht : 0 < t) (k : Fin 64) :
    SitePort.scale (t : ℂ) k ≤ siteProductMass / t ^ (2 * k.val) := by
  rw [SitePort.scale, normSq_real_pow]
  exact div_le_div_of_nonneg_right (siteProduct_le_mass k) (pow_nonneg ht.le _)

set_option maxRecDepth 4096 in
/-- Lemma `eq:table` for all combinations of endpoint and interior ports.
The same coefficient constant and drive cutoff work for every bond. -/
theorem auxSite_bond_table :
    ∃ (C t₀ : ℝ), 0 < C ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ (p q : SitePort) (t s : ℝ),
      0 < t → t ≤ t₀ → 0 < s → s ≤ t₀ →
      ∀ (K : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ), K.IsHermitian →
        ∃ g : Fin 64 × Fin 64 → ℝ,
          matrixPullback (p.encoding t ⊗ₖ q.encoding s) (siteBondLookup p q g) = K ∧
          (∀ a, |g a| ≤ C * opNorm K / (t ^ (2 * a.1.val) * s ^ (2 * a.2.val))) := by
  obtain ⟨B, t₀, hB, h₀, h₁, hb⟩ := sitePort_coeff_bound
  let D := B * B * (Fintype.card (Fin 8) : ℝ) ^ 2 * (Fintype.card (Fin 8) : ℝ) ^ 2
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg (mul_nonneg hB.le hB.le) (sq_nonneg _)) (sq_nonneg _)
  let C := 1 + D * siteProductMass ^ 2
  have hC : 0 < C := add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1)
    (mul_nonneg hD (sq_nonneg siteProductMass))
  refine ⟨C, t₀, hC, h₀, h₁, fun p q t s ht htt hs hst K hK => ?_⟩
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hboundP := hb p (t : ℂ) (by simpa only [Complex.norm_real, Real.norm_of_nonneg ht.le] using htt)
  have hboundQ := hb q (s : ℂ) (by simpa only [Complex.norm_real, Real.norm_of_nonneg hs.le] using hst)
  let P := p.scaledEffect (t : ℂ)
  let Q := q.scaledEffect (s : ℂ)
  have hP : LinearIndependent ℂ P := linearIndependent_of_bounded_coefficients P B hboundP
  have hQ : LinearIndependent ℂ Q := linearIndependent_of_bounded_coefficients Q B hboundQ
  have hcard : Fintype.card (Fin 64) = Fintype.card (Fin 8) * Fintype.card (Fin 8) := by simp
  obtain ⟨u, hu, hub⟩ := hermitian_tensor_basis_bounded P Q hB.le hB.le hcard hcard hP hQ
    (fun k => p.scaledEffect_isHermitian t k ht') (fun k => q.scaledEffect_isHermitian s k hs')
    hboundP hboundQ K hK
  let g (a : Fin 64 × Fin 64) := u a * SitePort.scale (t : ℂ) a.1 * SitePort.scale (s : ℂ) a.2
  refine ⟨g, ?_, ?_⟩
  · rw [siteBondLookup_compression, ← hu]
    refine Finset.sum_congr rfl fun a _ => ?_
    change (g a : ℂ) • (p.effect t a.1 ⊗ₖ q.effect s a.2) =
      (u a : ℂ) • (p.scaledEffect t a.1 ⊗ₖ q.scaledEffect s a.2)
    rw [p.scaledEffect_eq t a.1 ht', q.scaledEffect_eq s a.2 hs', Matrix.smul_kronecker,
      Matrix.kronecker_smul, smul_smul, smul_smul]
    simp only [g, Complex.ofReal_mul]
  · intro a
    have ht₂ : 0 < t ^ (2 * a.1.val) := pow_pos ht _
    have hs₂ : 0 < s ^ (2 * a.2.val) := pow_pos hs _
    have h₁ := SitePort.scale_nonneg (t : ℂ) a.1
    have h₂ := SitePort.scale_nonneg (s : ℂ) a.2
    have hu₀ : |u a| ≤ D * opNorm K := hub a
    calc
      |g a| = |u a| * SitePort.scale (t : ℂ) a.1 * SitePort.scale (s : ℂ) a.2 := by
        simp only [g, abs_mul, abs_of_nonneg h₁, abs_of_nonneg h₂]
      _ ≤ (D * opNorm K) * (siteProductMass / t ^ (2 * a.1.val)) *
          (siteProductMass / s ^ (2 * a.2.val)) :=
        mul_le_mul (mul_le_mul hu₀ (scale_real_le t ht a.1) h₁ (mul_nonneg hD (operatorNorm_nonneg K)))
          (scale_real_le s hs a.2) h₂ (mul_nonneg (mul_nonneg hD (operatorNorm_nonneg K))
            (div_nonneg siteProductMass_nonneg ht₂.le))
      _ = (D * siteProductMass ^ 2) * opNorm K / (t ^ (2 * a.1.val) * s ^ (2 * a.2.val)) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one) (operatorNorm_nonneg K)) (mul_nonneg ht₂.le hs₂.le)

end
end QMA1D

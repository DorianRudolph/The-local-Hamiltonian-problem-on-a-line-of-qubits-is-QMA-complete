import QMA1D.SiteMomentStability

/-! Uniform bounds for the rescaled occupation basis maps and their inverses. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

private abbrev DataMatrix := Matrix (Fin 8) (Fin 8) ℂ
private abbrev SiteCoefficients := Fin 64 → ℂ

private theorem site_contact_moment_inverse_bound {δ V : Type*} [Fintype δ] [DecidableEq δ]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (N : δ → V) (hN : LinearIndependent ℂ N) :
    ∃ C > (0 : ℝ), ∀ u : δ → ℂ, ‖u‖ ≤ C * ‖∑ k, u k • N k‖ := by
  let F : (δ → ℂ) →ₗ[ℂ] V :=
    LinearMap.lsum ℂ (fun _ : δ => ℂ) ℕ (fun k => LinearMap.id.smulRight (N k))
  have hF : LinearMap.ker F = ⊥ := Fintype.linearIndependent_iff'.mp hN
  obtain ⟨C, hC, hLip⟩ := LinearMap.exists_antilipschitzWith F hF
  refine ⟨(C : ℝ), hC, fun u => ?_⟩
  have h := hLip.le_mul_norm (map_zero F) u
  simpa only [F, LinearMap.lsum_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.smulRight_apply, LinearMap.id_apply] using h

private theorem site_inverse_bound_of_perturbation {δ V : Type*} [Fintype δ]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (N M : δ → V) (D : δ → ℝ) (x K : ℝ)
    (hK : 0 < K) (hfixed : ∀ u : δ → ℂ, ‖u‖ ≤ K * ‖∑ k, u k • N k‖)
    (hD : ∀ k, ‖M k - N k‖ ≤ D k * x)
    (hsmall : K * (∑ k, D k) * x ≤ 1 / 2) (u : δ → ℂ) :
    ‖u‖ ≤ 2 * K * ‖∑ k, u k • M k‖ := by
  let A := ∑ k, u k • M k
  let E := ∑ k, u k • (N k - M k)
  have hsum : (∑ k, u k • N k) = A + E := by
    dsimp only [A, E]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← smul_add]
    congr 1
    abel
  have herr : ‖E‖ ≤ ‖u‖ * ((∑ k, D k) * x) := by
    dsimp only [E]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_smul, norm_sub_rev]
    exact (mul_le_mul_of_nonneg_right (norm_le_pi_norm u k) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hD k) (norm_nonneg _))
  have hAE : ‖A + E‖ ≤ ‖A‖ + ‖u‖ * ((∑ k, D k) * x) :=
    (norm_add_le A E).trans (add_le_add_right herr ‖A‖)
  have hN : ‖∑ k, u k • N k‖ ≤ ‖A‖ + ‖u‖ * ((∑ k, D k) * x) := by rwa [hsum]
  have htotal := (hfixed u).trans (mul_le_mul_of_nonneg_left hN hK.le)
  have hscaled := mul_le_mul_of_nonneg_right hsmall (norm_nonneg u)
  change ‖u‖ ≤ 2 * K * ‖A‖
  linarith only [htotal, hscaled]

private theorem site_forward_bound_of_perturbation {δ V : Type*} [Fintype δ]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (N M : δ → V) (D : δ → ℝ) (x : ℝ)
    (hD₀ : ∀ k, 0 ≤ D k) (hx : x ≤ 1) (hD : ∀ k, ‖M k - N k‖ ≤ D k * x)
    (u : δ → ℂ) : ‖∑ k, u k • M k‖ ≤ (∑ k, (‖N k‖ + D k)) * ‖u‖ := by
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hM : ‖M k‖ ≤ ‖N k‖ + D k := by
    rw [show M k = N k + (M k - N k) from by abel]
    exact (norm_add_le (N k) (M k - N k)).trans (add_le_add_right
      ((hD k).trans (mul_le_of_le_one_right (hD₀ k) hx)) _)
  rw [norm_smul, mul_comm (‖u k‖)]
  exact mul_le_mul hM (norm_le_pi_norm u k) (norm_nonneg _) (add_nonneg (norm_nonneg _) (hD₀ k))

private theorem siteGramOneFactor_nonneg {κ : Type*} [Fintype κ] [DecidableEq κ]
    (m : ℕ) (f : ℕ → ℂ) (A : Matrix κ κ ℂ) : 0 ≤ siteGramOneFactor m f A :=
  Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _)
    (Finset.prod_nonneg fun _ _ => Complex.normSq_nonneg _)

private theorem siteMomentTailFactor_nonneg {κ : Type*} [Fintype κ] [DecidableEq κ]
    (m : ℕ) (f : ℕ → ℂ) (A : Matrix κ κ ℂ) (k : ℕ) : 0 ≤ siteMomentTailFactor m f A k :=
  Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _)
    (Finset.prod_nonneg fun _ _ => Complex.normSq_nonneg _)

private theorem siteGramTwoFactor_nonneg {κ : Type*} [Fintype κ] [DecidableEq κ]
    (m : ℕ) (f : ℕ → ℂ) (A : Matrix κ κ ℂ) : 0 ≤ siteGramTwoFactor m f A :=
  add_nonneg (siteMomentTailFactor_nonneg m f A 0) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _)
      (mul_nonneg (Finset.prod_nonneg fun _ _ => Complex.normSq_nonneg _)
        (Finset.prod_nonneg fun _ _ => Complex.normSq_nonneg _)))

attribute [local irreducible] auxSiteLadder contactA siteOneScaledMoment siteTwoScaledMoment
  siteOneStabilityFactor siteTwoStabilityFactor

set_option maxRecDepth 4096 in
/-- For a common positive range of drive strengths, both scaled site bases
have uniformly bounded synthesis and coefficient maps. -/
theorem auxSite_scaled_basis_norm_bounds :
    ∃ (C t₀ : ℝ), 0 < C ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ (t : ℂ), ‖t‖ ≤ t₀ →
      ∀ u : SiteCoefficients,
        let H₁ := ∑ k : Fin 64, u k • siteOneScaledMoment auxSiteLadder t contactA k
        let H₂ := ∑ k : Fin 64, u k • siteTwoScaledMoment auxSiteLadder t contactA k
        (opNorm H₁ ≤ C * ‖u‖ ∧ ‖u‖ ≤ C * opNorm H₁) ∧
        (opNorm H₂ ≤ C * ‖u‖ ∧ ‖u‖ ≤ C * opNorm H₂) := by
  let N (k : Fin 64) := momentN k.val
  obtain ⟨K, hK, hfixed⟩ := site_contact_moment_inverse_bound N lem_finite_block
  let D₁ (k : Fin 64) := siteOneStabilityFactor 63 auxSiteLadder contactA k
  let D₂ (k : Fin 64) := siteTwoStabilityFactor 63 auxSiteLadder contactA k
  have hD₁ (k : Fin 64) : 0 ≤ D₁ k := by
    unfold D₁ siteOneStabilityFactor
    exact mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (siteGramOneFactor_nonneg _ _ _)
  have hD₂ (k : Fin 64) : 0 ≤ D₂ k := by
    unfold D₂ siteTwoStabilityFactor
    exact add_nonneg (siteMomentTailFactor_nonneg _ _ _ _)
      (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (siteGramTwoFactor_nonneg _ _ _))
  let D := (∑ k, D₁ k) + ∑ k, D₂ k
  let B₁ := ∑ k : Fin 64, (‖N k‖ + D₁ k)
  let B₂ := ∑ k : Fin 64, (‖N k‖ + D₂ k)
  let C := 2 * K + B₁ + B₂
  have hC₁ : 0 ≤ B₁ := Finset.sum_nonneg fun k _ => add_nonneg (norm_nonneg _) (hD₁ k)
  have hC₂ : 0 ≤ B₂ := Finset.sum_nonneg fun k _ => add_nonneg (norm_nonneg _) (hD₂ k)
  have hC : 0 < C := by dsimp only [C]; linarith
  have hC₁' : B₁ ≤ C := by dsimp only [C]; linarith
  have hC₂' : B₂ ≤ C := by dsimp only [C]; linarith
  have hCi : 2 * K ≤ C := by dsimp only [C]; linarith
  let denom := 2 * (1 + K * D)
  have hD : 0 ≤ D := add_nonneg (Finset.sum_nonneg fun k _ => hD₁ k) (Finset.sum_nonneg fun k _ => hD₂ k)
  have hdenom : 0 < denom := mul_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hK.le hD))
  let t₀ := min 1 (Real.sqrt (1 / denom))
  refine ⟨C, t₀, hC, lt_min zero_lt_one (Real.sqrt_pos.mpr (one_div_pos.mpr hdenom)), min_le_left _ _, ?_⟩
  intro t ht u
  have htx : Complex.normSq t ≤ 1 := by
    rw [← Complex.sq_norm]
    simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr (ht.trans (min_le_left _ _))
  have htx₀ : Complex.normSq t ≤ 1 / denom := by
    rw [← Complex.sq_norm, ← Real.sq_sqrt (one_div_nonneg.mpr hdenom.le)]
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr (ht.trans (min_le_right _ _))
  have hbudget := (le_div_iff₀ hdenom).mp htx₀
  have hsmall : K * D * Complex.normSq t ≤ 1 / 2 := by
    dsimp only [denom] at hbudget
    nlinarith [Complex.normSq_nonneg t]
  have hsmall₁ : K * (∑ k, D₁ k) * Complex.normSq t ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => hD₂ k)) hK.le) (Complex.normSq_nonneg _)).trans hsmall
  have hsmall₂ : K * (∑ k, D₂ k) * Complex.normSq t ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (Finset.sum_nonneg fun k _ => hD₁ k)) hK.le) (Complex.normSq_nonneg _)).trans hsmall
  have h₁ (k : Fin 64) : ‖siteOneScaledMoment auxSiteLadder t contactA k - momentN k.val‖ ≤ D₁ k * Complex.normSq t := by
    simpa only [D₁, momentN, Matrix.conjTranspose_pow] using
      siteOne_scaled_moment_norm_sub_le auxSiteLadder t contactA k htx
  have h₂ (k : Fin 64) : ‖siteTwoScaledMoment auxSiteLadder t contactA k - momentN k.val‖ ≤ D₂ k * Complex.normSq t := by
    simpa only [D₂, momentN, Matrix.conjTranspose_pow] using
      siteTwo_scaled_moment_norm_sub_le auxSiteLadder t contactA k htx
  dsimp only
  simp only [operatorNorm_eq_l2]
  exact ⟨⟨(site_forward_bound_of_perturbation N _ D₁ _ hD₁ htx h₁ u).trans
      (mul_le_mul_of_nonneg_right hC₁' (norm_nonneg _)),
    (site_inverse_bound_of_perturbation N _ D₁ _ K hK hfixed h₁ hsmall₁ u).trans
      (mul_le_mul_of_nonneg_right hCi (norm_nonneg _))⟩,
    ⟨(site_forward_bound_of_perturbation N _ D₂ _ hD₂ htx h₂ u).trans
        (mul_le_mul_of_nonneg_right hC₂' (norm_nonneg _)),
      (site_inverse_bound_of_perturbation N _ D₂ _ K hK hfixed h₂ hsmall₂ u).trans
        (mul_le_mul_of_nonneg_right hCi (norm_nonneg _))⟩⟩

end
end QMA1D

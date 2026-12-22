import QMA1D.SitePhysical
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Occupation effects of the one-port and two-port recurrence encodings. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

variable {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The coordinate projector onto a specified occupation at a selected port. -/
def siteOccupationProjection {ι δ : Type*} [DecidableEq ι] [DecidableEq δ]
    (label : ι → δ) (k : δ) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun p => if label p = k then 1 else 0)

omit [Fintype κ] [DecidableEq κ] in
private theorem siteOccupation_pullback_entry {ι δ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq δ]
    (T : Matrix ι κ ℂ) (label : ι → δ) (k : δ) (i j : κ) :
    matrixPullback T (siteOccupationProjection label k) i j =
      ∑ p, if label p = k then star (T p i) * T p j else 0 := by
  change ((Tᴴ * siteOccupationProjection label k) * T) i j = _
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [siteOccupationProjection, Matrix.diagonal_mul, Matrix.conjTranspose_apply]
  split <;> simp

private theorem siteMomentEntry (A : Matrix κ κ ℂ) (r : ℕ) (a : ℂ) (i j : κ) :
    (∑ p, star ((a • A ^ r) p i) * (a • A ^ r) p j) =
      ((Complex.normSq a : ℂ) • ((A ^ r)ᴴ * A ^ r)) i j := by
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.mul_sum, Complex.normSq_eq_conj_mul_self, star_mul', Complex.star_def]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- The one-port unnormalized effect is a single contact moment. -/
theorem siteTransferOne_occupation (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) (k : Fin (m + 1)) :
    matrixPullback (siteTransferOne f t A) (siteOccupationProjection Prod.fst k) =
      (Complex.normSq (centralAmplitude f t k) : ℂ) • ((A ^ k.val)ᴴ * A ^ k.val) := by
  ext i j
  rw [siteOccupation_pullback_entry, Fintype.sum_prod_type, Finset.sum_eq_single k]
  · simp only [ite_true]
    exact siteMomentEntry A k (centralAmplitude f t k) i j
  · intro r _ hr
    simp [hr]
  · simp

/-- All spectator occupations contribute to the first port's unnormalized effect. -/
theorem siteTransferTwo_first_occupation (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) (k : Fin (m + 1)) :
    matrixPullback (siteTransferTwo f t A) (siteOccupationProjection Prod.fst k) =
      ∑ s : Fin (m + 1),
        (Complex.normSq (centralAmplitude f t k * centralAmplitude f t s) : ℂ) •
          ((A ^ (k.val + s.val))ᴴ * A ^ (k.val + s.val)) := by
  ext i j
  rw [siteOccupation_pullback_entry, Fintype.sum_prod_type, Finset.sum_eq_single k]
  · simp only [ite_true, Fintype.sum_prod_type, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun s _ => siteMomentEntry A (k.val + s.val)
      (centralAmplitude f t k * centralAmplitude f t s) i j
  · intro r _ hr
    simp [hr]
  · simp

/-- The two ports have equal effects because their recurrence uses the same contact. -/
theorem siteTransferTwo_second_occupation (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) (k : Fin (m + 1)) :
    matrixPullback (siteTransferTwo f t A) (siteOccupationProjection (fun p => p.2.1) k) =
      matrixPullback (siteTransferTwo f t A) (siteOccupationProjection Prod.fst k) := by
  ext i j
  simp only [siteOccupation_pullback_entry]
  let e : Equiv.Perm (Fin (m + 1) × (Fin (m + 1) × κ)) := siteSwap
  refine Fintype.sum_equiv e _ _ fun ⟨r, s, p⟩ => ?_
  change (if s = k then star ((siteTransferTwo f t A) (r, s, p) i) *
      (siteTransferTwo f t A) (r, s, p) j else 0) =
    (if s = k then star ((siteTransferTwo f t A) (s, r, p) i) * (siteTransferTwo f t A) (s, r, p) j else 0)
  simp only [siteTransferTwo, Matrix.of_apply, add_comm r.val s.val,
    mul_comm (centralAmplitude f t r) (centralAmplitude f t s)]

/-- Gram normalization acts on each transfer effect by the same congruence. -/
theorem siteNormalizedTransfer_pullback {ι : Type*} [Fintype ι]
    (T : Matrix ι κ ℂ) (H : Matrix ι ι ℂ) :
    matrixPullback (siteNormalizedTransfer T) H =
      matrixPullback (siteGramRoot T)⁻¹ (matrixPullback T H) := by
  change (T * (siteGramRoot T)⁻¹)ᴴ * H * (T * (siteGramRoot T)⁻¹) =
    ((siteGramRoot T)⁻¹)ᴴ * (Tᴴ * H * T) * (siteGramRoot T)⁻¹
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem siteOccupation_scale_cancel (f : ℕ → ℂ) (t : ℂ) (k : ℕ)
    (hc : centralProduct f k ≠ 0) (ht : t ≠ 0) :
    centralProduct f k / Complex.normSq t ^ k * Complex.normSq (centralAmplitude f t k) = 1 := by
  rw [centralAmplitude_normSq]
  field_simp [pow_ne_zero _ (Complex.normSq_pos.mpr ht).ne', hc]

/-- Removing the occupation weight from the one-port transfer effect gives the contact moment. -/
theorem siteTransferOne_rescaled_occupation (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) (k : Fin (m + 1))
    (hf : ∀ r < m, f r ≠ 0) (ht : t ≠ 0) :
    ((centralProduct f k / Complex.normSq t ^ k.val : ℝ) : ℂ) •
        matrixPullback (siteTransferOne f t A) (siteOccupationProjection Prod.fst k) =
      (A ^ k.val)ᴴ * A ^ k.val := by
  have hc := (centralProduct_pos (D := k.val) (fun r hr => hf r (hr.trans_le (Nat.le_of_lt_succ k.isLt)))).ne'
  rw [siteTransferOne_occupation, smul_smul, ← Complex.ofReal_mul, siteOccupation_scale_cancel f t k hc ht,
    Complex.ofReal_one, one_smul]

/-- The two-port rescaled effect before Gram normalization, including its value at zero drive. -/
def siteTwoOccupationMoment (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) (k : Fin (m + 1)) : Matrix κ κ ℂ :=
  ∑ s : Fin (m + 1), (Complex.normSq (centralAmplitude f t s) : ℂ) •
    ((A ^ (k.val + s.val))ᴴ * A ^ (k.val + s.val))

theorem siteTransferTwo_rescaled_occupation (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) (k : Fin (m + 1))
    (hf : ∀ r < m, f r ≠ 0) (ht : t ≠ 0) :
    ((centralProduct f k / Complex.normSq t ^ k.val : ℝ) : ℂ) •
        matrixPullback (siteTransferTwo f t A) (siteOccupationProjection Prod.fst k) =
      siteTwoOccupationMoment f t A k := by
  have hc := (centralProduct_pos (D := k.val) (fun r hr => hf r (hr.trans_le (Nat.le_of_lt_succ k.isLt)))).ne'
  rw [siteTransferTwo_first_occupation, Finset.smul_sum, siteTwoOccupationMoment]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [smul_smul, ← Complex.ofReal_mul, Complex.normSq_mul, ← mul_assoc,
    siteOccupation_scale_cancel f t k hc ht, one_mul]

theorem siteTwoOccupationMoment_zero (f : ℕ → ℂ) (A : Matrix κ κ ℂ) (k : Fin (m + 1)) :
    siteTwoOccupationMoment f 0 A k = (A ^ k.val)ᴴ * A ^ k.val := by
  rw [siteTwoOccupationMoment, Fin.sum_univ_succ]
  simp [centralAmplitude, pow_succ]

theorem siteNormalizedOne_rescaled_occupation (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) (k : Fin (m + 1))
    (hf : ∀ r < m, f r ≠ 0) (ht : t ≠ 0) :
    let T := siteTransferOne f t A
    ((centralProduct f k / Complex.normSq t ^ k.val : ℝ) : ℂ) •
      matrixPullback (siteNormalizedTransfer T) (siteOccupationProjection Prod.fst k) =
        matrixPullback (siteGramRoot T)⁻¹ ((A ^ k.val)ᴴ * A ^ k.val) := by
  dsimp only
  rw [siteNormalizedTransfer_pullback, ← map_smul, siteTransferOne_rescaled_occupation f t A k hf ht]

theorem siteNormalizedTwo_first_rescaled_occupation (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) (k : Fin (m + 1))
    (hf : ∀ r < m, f r ≠ 0) (ht : t ≠ 0) :
    let T := siteTransferTwo f t A
    ((centralProduct f k / Complex.normSq t ^ k.val : ℝ) : ℂ) •
      matrixPullback (siteNormalizedTransfer T) (siteOccupationProjection Prod.fst k) =
        matrixPullback (siteGramRoot T)⁻¹ (siteTwoOccupationMoment f t A k) := by
  dsimp only
  rw [siteNormalizedTransfer_pullback, ← map_smul, siteTransferTwo_rescaled_occupation f t A k hf ht]

theorem siteNormalizedTwo_second_rescaled_occupation (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) (k : Fin (m + 1))
    (hf : ∀ r < m, f r ≠ 0) (ht : t ≠ 0) :
    let T := siteTransferTwo f t A
    ((centralProduct f k / Complex.normSq t ^ k.val : ℝ) : ℂ) •
      matrixPullback (siteNormalizedTransfer T) (siteOccupationProjection (fun p => p.2.1) k) =
        matrixPullback (siteGramRoot T)⁻¹ (siteTwoOccupationMoment f t A k) := by
  dsimp only
  rw [siteNormalizedTransfer_pullback, siteTransferTwo_second_occupation, ← map_smul,
    siteTransferTwo_rescaled_occupation f t A k hf ht]

theorem siteTwoOccupationMoment_continuous (f : ℕ → ℂ) (A : Matrix κ κ ℂ) (k : Fin (m + 1)) :
    Continuous (fun t : ℂ => siteTwoOccupationMoment f t A k) := by
  unfold siteTwoOccupationMoment
  refine continuous_finsetSum _ fun s _ => ?_
  have hAmplitude : Continuous (fun t : ℂ => centralAmplitude f t s) :=
    (continuous_id.neg.pow s.val).div_const _
  exact (Complex.continuous_ofReal.comp (Complex.continuous_normSq.comp hAmplitude)).smul continuous_const

attribute [local irreducible] auxSiteLadder contactA siteTwoOccupationMoment

/-- Linear independence of the bare contact moments persists for the rescaled
two-port transfer effects in a common neighborhood of zero. -/
theorem auxSite_two_transfer_moments_independent :
    ∃ ε > (0 : ℝ), ∀ t : ℂ, ‖t‖ < ε →
      LinearIndependent ℂ (siteTwoOccupationMoment auxSiteLadder t contactA : Fin 64 → Matrix (Fin 8) (Fin 8) ℂ) := by
  let g (t : ℂ) := (siteTwoOccupationMoment auxSiteLadder t contactA : Fin 64 → Matrix (Fin 8) (Fin 8) ℂ)
  have hg : Continuous g := continuous_pi fun k => siteTwoOccupationMoment_continuous auxSiteLadder contactA k
  have he : g 0 = fun k : Fin 64 => momentN k.val := by
    funext k
    simp only [g, siteTwoOccupationMoment_zero, Matrix.conjTranspose_pow, momentN]
  have h₀ : LinearIndependent ℂ (g 0) := by
    rw [he]
    exact lem_finite_block
  have hn := (hg.continuousAt (x := (0 : ℂ))).eventually h₀.eventually
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hn
  exact ⟨ε, hε, fun t ht => hball (by simpa only [Metric.mem_ball, dist_zero_right] using ht)⟩

private theorem siteGram_congruence_injective {ι : Type*} [Fintype ι]
    (T : Matrix ι κ ℂ) (hT : Function.Injective T.mulVec) :
    Function.Injective (matrixPullback (siteGramRoot T)⁻¹) := by
  let S := siteGramRoot T
  have hunit := (Matrix.isUnit_iff_isUnit_det S).mp (siteGramRoot_isUnit T hT)
  have hSS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul _ hunit
  apply Function.LeftInverse.injective (g := matrixPullback S)
  intro M
  change Sᴴ * ((S⁻¹)ᴴ * M * S⁻¹) * S = M
  calc
    _ = (S⁻¹ * S)ᴴ * M * (S⁻¹ * S) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = M := by rw [hSS, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

private theorem site_normalized_effects_independent {ι δ : Type*} [Fintype ι]
    (T : Matrix ι κ ℂ) (hT : Function.Injective T.mulVec) (P : δ → Matrix ι ι ℂ)
    (M : δ → Matrix κ κ ℂ) (c : δ → ℂ) (hc : ∀ k, c k ≠ 0)
    (hM : LinearIndependent ℂ M)
    (heq : ∀ k, c k • matrixPullback (siteNormalizedTransfer T) (P k) =
      matrixPullback (siteGramRoot T)⁻¹ (M k)) :
    LinearIndependent ℂ (fun k => matrixPullback (siteNormalizedTransfer T) (P k)) := by
  let u := fun k => Units.mk0 (c k) (hc k)
  let effects := fun k => matrixPullback (siteNormalizedTransfer T) (P k)
  apply (LinearIndependent.units_smul_iff effects u).mp
  have hfun : u • effects = matrixPullback (siteGramRoot T)⁻¹ ∘ M := funext heq
  rw [hfun]
  exact hM.map' _ (LinearMap.ker_eq_bot.mpr (siteGram_congruence_injective T hT))

private theorem site_occupation_factor_ne_zero (f : ℕ → ℂ) (t : ℂ) (k : ℕ)
    (hf : ∀ r < k, f r ≠ 0) (ht : t ≠ 0) :
    ((centralProduct f k / Complex.normSq t ^ k : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (div_ne_zero (centralProduct_pos hf).ne'
    (pow_ne_zero _ (Complex.normSq_pos.mpr ht).ne'))

/-- The one-port occupation effects form an independent family at every nonzero drive. -/
theorem auxSite_one_occupation_independent (t : ℂ) (ht : t ≠ 0) :
    let W := siteNormalizedTransfer (siteTransferOne (m := 63) auxSiteLadder t contactA)
    LinearIndependent ℂ (fun k : Fin 64 => matrixPullback W (siteOccupationProjection Prod.fst k)) := by
  apply site_normalized_effects_independent _ (siteTransferOne_injective auxSiteLadder t contactA) _
    (fun k : Fin 64 => momentN k.val) (fun k => ((centralProduct auxSiteLadder k /
      Complex.normSq t ^ k.val : ℝ) : ℂ))
  · intro k
    exact site_occupation_factor_ne_zero auxSiteLadder t k
      (fun r hr => auxSiteLadder_ne_zero (hr.trans_le (Nat.le_of_lt_succ k.isLt))) ht
  · exact lem_finite_block
  · intro k
    simpa only [momentN, Matrix.conjTranspose_pow] using siteNormalizedOne_rescaled_occupation
      auxSiteLadder t contactA k (fun _ => auxSiteLadder_ne_zero) ht

/-- For sufficiently small nonzero drive the occupation effects of either port
of the normalized two-port site code are linearly independent. -/
theorem auxSite_two_occupation_independent :
    ∃ ε > (0 : ℝ), ∀ t : ℂ, t ≠ 0 → ‖t‖ < ε →
      let W := siteNormalizedTransfer (siteTransferTwo (m := 63) auxSiteLadder t contactA)
      LinearIndependent ℂ (fun k : Fin 64 => matrixPullback W (siteOccupationProjection Prod.fst k)) ∧
      LinearIndependent ℂ (fun k : Fin 64 => matrixPullback W (siteOccupationProjection (fun p => p.2.1) k)) := by
  obtain ⟨ε, hε, h⟩ := auxSite_two_transfer_moments_independent
  refine ⟨ε, hε, fun t ht hsmall => ?_⟩
  let T := siteTransferTwo (m := 63) auxSiteLadder t contactA
  let c (k : Fin 64) : ℂ := (centralProduct auxSiteLadder k / Complex.normSq t ^ k.val : ℝ)
  have hc (k : Fin 64) : c k ≠ 0 := site_occupation_factor_ne_zero auxSiteLadder t k
    (fun r hr => auxSiteLadder_ne_zero (hr.trans_le (Nat.le_of_lt_succ k.isLt))) ht
  have hT := siteTransferTwo_injective (m := 63) auxSiteLadder t contactA
  have hLI := h t hsmall
  exact ⟨site_normalized_effects_independent T hT _ _ c hc hLI (fun k =>
    siteNormalizedTwo_first_rescaled_occupation auxSiteLadder t contactA k (fun _ => auxSiteLadder_ne_zero) ht),
    site_normalized_effects_independent T hT _ _ c hc hLI (fun k =>
      siteNormalizedTwo_second_rescaled_occupation auxSiteLadder t contactA k (fun _ => auxSiteLadder_ne_zero) ht)⟩

omit [Fintype κ] [DecidableEq κ] in
theorem site_occupation_effect_hermitian {ι δ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq δ]
    (W : Matrix ι κ ℂ) (label : ι → δ) (k : δ) :
    (matrixPullback W (siteOccupationProjection label k)).IsHermitian := by
  have hP : (siteOccupationProjection label k).IsHermitian := by
    apply Matrix.isHermitian_diagonal_of_self_adjoint
    funext p
    change star (if label p = k then (1 : ℂ) else 0) = _
    split <;> simp
  change (Wᴴ * siteOccupationProjection label k * W)ᴴ = Wᴴ * siteOccupationProjection label k * W
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP.eq, Matrix.mul_assoc]

private theorem site_hermitian_real_expansion (B : Fin 64 → Matrix (Fin 8) (Fin 8) ℂ)
    (hB : LinearIndependent ℂ B) (hBH : ∀ k, (B k).IsHermitian)
    (M : Matrix (Fin 8) (Fin 8) ℂ) (hM : M.IsHermitian) :
    ∃! c : Fin 64 → ℝ, (∑ k, (c k : ℂ) • B k) = M := by
  have hspan := hB.span_eq_top_of_card_eq_finrank' (by rw [Module.finrank_matrix]; norm_num)
  have hmem : M ∈ Submodule.span ℂ (Set.range B) := by rw [hspan]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  have hu (d : Fin 64 → ℂ) (hd : (∑ k, d k • B k) = M) (k : Fin 64) : d k = c k := by
    apply sub_eq_zero.mp
    apply (Fintype.linearIndependent_iff.mp hB) (fun s => d s - c s) _ k
    simp only [sub_smul, Finset.sum_sub_distrib, hd, hc, sub_self]
  have hstar : (∑ k, star (c k) • B k) = M := by
    simpa only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, (hBH _).eq, hM.eq] using
      congrArg Matrix.conjTranspose hc
  have hreal (k : Fin 64) := Complex.conj_eq_iff_re.mp (hu _ hstar k)
  refine ⟨fun k => (c k).re, by simpa only [hreal] using hc, ?_⟩
  intro d hd
  funext k
  simpa only [Complex.ofReal_re] using congrArg Complex.re (hu (fun s => (d s : ℂ)) hd k)

/-- Every Hermitian data matrix has a unique real expansion in the one-port effects. -/
theorem auxSite_one_occupation_basis (t : ℂ) (ht : t ≠ 0)
    (M : Matrix (Fin 8) (Fin 8) ℂ) (hM : M.IsHermitian) :
    let W := siteNormalizedTransfer (siteTransferOne (m := 63) auxSiteLadder t contactA)
    ∃! c : Fin 64 → ℝ,
      (∑ k, (c k : ℂ) • matrixPullback W (siteOccupationProjection Prod.fst k)) = M :=
  site_hermitian_real_expansion _ (auxSite_one_occupation_independent t ht)
    (fun k => site_occupation_effect_hermitian _ Prod.fst k) M hM

set_option maxRecDepth 4096 in
/-- Both ports of the two-port site give real occupation bases for a common range of drives. -/
theorem auxSite_two_occupation_basis :
    ∃ ε > (0 : ℝ), ∀ (t : ℂ), t ≠ 0 → ‖t‖ < ε → ∀ (M : Matrix (Fin 8) (Fin 8) ℂ), M.IsHermitian →
      let W := siteNormalizedTransfer (siteTransferTwo (m := 63) auxSiteLadder t contactA)
      (∃! c : Fin 64 → ℝ,
        (∑ k, (c k : ℂ) • matrixPullback W (siteOccupationProjection Prod.fst k)) = M) ∧
      (∃! c : Fin 64 → ℝ,
        (∑ k, (c k : ℂ) • matrixPullback W (siteOccupationProjection (fun p => p.2.1) k)) = M) := by
  obtain ⟨ε, hε, h⟩ := auxSite_two_occupation_independent
  refine ⟨ε, hε, fun t ht hsmall M hM => ?_⟩
  obtain ⟨hleft, hright⟩ := h t ht hsmall
  let W := siteNormalizedTransfer (siteTransferTwo (m := 63) auxSiteLadder t contactA)
  let first : Fin 64 × (Fin 64 × Fin 8) → Fin 64 := Prod.fst
  let second : Fin 64 × (Fin 64 × Fin 8) → Fin 64 := fun p => p.2.1
  exact ⟨site_hermitian_real_expansion _ hleft (site_occupation_effect_hermitian W first) M hM,
    site_hermitian_real_expansion _ hright (site_occupation_effect_hermitian W second) M hM⟩

end
end QMA1D

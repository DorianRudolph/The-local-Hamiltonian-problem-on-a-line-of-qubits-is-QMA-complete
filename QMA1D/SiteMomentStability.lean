import QMA1D.SiteOccupationBounds
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-! Quadratic convergence of the rescaled occupation effects to the contact moments. -/

namespace QMA1D

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

variable {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

set_option maxHeartbeats 600000 in
private theorem site_gram_sub_one_psd {ι : Type*} [Fintype ι]
    (T : Matrix ι κ ℂ) (hfree : ∀ v, vecNormSq v ≤ vecNormSq (T.mulVec v)) : (Tᴴ * T - 1).PosSemidef := by
  let B : Matrix κ κ ℂ := Tᴴ * T - 1
  have hH : B.IsHermitian := (Matrix.isHermitian_conjTranspose_mul_self T).sub Matrix.isHermitian_one
  have hRe (v : κ → ℂ) : 0 ≤ rayleigh B v := by
    change 0 ≤ rayleigh (Tᴴ * T - 1) v
    rw [rayleigh_sub, siteGram_rayleigh T,
      show rayleigh (1 : Matrix κ κ ℂ) v = vecNormSq v from by rw [rayleigh, Matrix.one_mulVec, vecNormSq]]
    exact sub_nonneg.mpr (hfree v)
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH
  intro v
  exact Complex.nonneg_iff.mpr ⟨hRe v, (Complex.conj_eq_iff_im.mp (hH.star_dotProduct_mulVec_comm v v)).symm⟩

/-- Normalization changes by at most the deviation of the transfer Gram matrix from identity. -/
theorem siteGramRoot_inv_sub_one_norm_le {ι : Type*} [Fintype ι] [Nonempty κ]
    (T : Matrix ι κ ℂ) (hT : Function.Injective T.mulVec)
    (hfree : ∀ v, vecNormSq v ≤ vecNormSq (T.mulVec v)) :
    ‖(siteGramRoot T)⁻¹ - 1‖ ≤ ‖Tᴴ * T - 1‖ := by
  let S := siteGramRoot T
  have hG : (1 : Matrix κ κ ℂ) ≤ Tᴴ * T := Matrix.le_iff.mpr (site_gram_sub_one_psd T hfree)
  have hS : 1 ≤ S := by
    have h := CFC.monotone_sqrt hG
    rw [CFC.sqrt_one] at h
    exact h
  have hD : 0 ≤ S - 1 := sub_nonneg.mpr hS
  have hDsq : 0 ≤ (S - 1) * (S - 1) := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (S - 1)
    rw [hD.posSemidef.isHermitian.eq] at h
    exact h.nonneg
  have hEq : (S - 1) * (S - 1) + (S - 1) = Tᴴ * T - S := by
    rw [← siteGramRoot_mul_self T]
    change (S - 1) * (S - 1) + (S - 1) = S * S - S
    noncomm_ring
  have hSG : S ≤ Tᴴ * T := sub_nonneg.mp (hEq ▸ add_nonneg hDsq hD)
  have hdiff : ‖S - 1‖ ≤ ‖Tᴴ * T - 1‖ :=
    CStarAlgebra.norm_le_norm_of_le_of_nonneg (sub_le_sub_right hSG _) hD
  have hR : ‖S⁻¹‖ ≤ 1 := siteGramRoot_inv_norm_le_one T hT hfree
  have hSinv := (Matrix.isUnit_iff_isUnit_det S).mp (siteGramRoot_isUnit T hT)
  have hRsub : S⁻¹ - 1 = -(S⁻¹ * (S - 1)) := by
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hSinv, Matrix.mul_one, neg_sub]
  change ‖S⁻¹ - 1‖ ≤ _
  rw [hRsub, norm_neg]
  exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hR).trans hdiff)

omit [Fintype κ] [DecidableEq κ] in
private theorem site_occupation_sum_gram {ι δ : Type*} [Fintype ι] [Fintype δ]
    [DecidableEq ι] [DecidableEq δ] (T : Matrix ι κ ℂ) (label : ι → δ) :
    ∑ k : δ, matrixPullback T (siteOccupationProjection label k) = Tᴴ * T := by
  rw [← map_sum]
  have h : (∑ k : δ, siteOccupationProjection label k) = (1 : Matrix ι ι ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [siteOccupationProjection, eq_comm]
    · simp [siteOccupationProjection, hij]
  rw [h]
  change Tᴴ * (1 : Matrix ι ι ℂ) * T = Tᴴ * T
  rw [Matrix.mul_one]

private theorem site_amp_succ_le (t : ℂ) (ht : Complex.normSq t ≤ 1) (r : Fin m) :
    Complex.normSq t ^ r.succ.val ≤ Complex.normSq t := by
  simpa only [pow_one] using pow_le_pow_of_le_one (Complex.normSq_nonneg t) ht (show 1 ≤ r.succ.val by simp)

/-- Coefficient for the nonvacuum spectator terms in the two-port moment. -/
def siteMomentTailFactor (m : ℕ) (f : ℕ → ℂ) (A : Matrix κ κ ℂ) (k : ℕ) : ℝ :=
  ∑ r : Fin m, ‖A ^ (k + r.succ.val)‖ ^ 2 / centralProduct f r.succ

theorem siteTwoOccupationMoment_sub_norm_le (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) (k : Fin (m + 1))
    (ht : Complex.normSq t ≤ 1) :
    ‖siteTwoOccupationMoment f t A k - (A ^ k.val)ᴴ * A ^ k.val‖ ≤
      siteMomentTailFactor m f A k * Complex.normSq t := by
  rw [siteTwoOccupationMoment, Fin.sum_univ_succ]
  simp only [Fin.val_zero, add_zero, centralAmplitude_zero, map_one, Complex.ofReal_one, one_smul, add_sub_cancel_left]
  rw [siteMomentTailFactor, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Complex.normSq_nonneg _), centralAmplitude_normSq,
    Matrix.l2_opNorm_conjTranspose_mul_self]
  have hC : 0 ≤ ‖A ^ (k.val + r.succ.val)‖ ^ 2 / centralProduct f r.succ :=
    div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Complex.normSq_nonneg _)
  calc
    _ = (‖A ^ (k.val + r.succ.val)‖ ^ 2 / centralProduct f r.succ) * Complex.normSq t ^ r.succ.val := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (site_amp_succ_le t ht r) hC

/-- Coefficient of the one-port transfer Gram deviation. -/
def siteGramOneFactor (m : ℕ) (f : ℕ → ℂ) (A : Matrix κ κ ℂ) : ℝ :=
  ∑ r : Fin m, siteOccupationOneFactor f A r.succ

/-- Coefficient of the two-port transfer Gram deviation. -/
def siteGramTwoFactor (m : ℕ) (f : ℕ → ℂ) (A : Matrix κ κ ℂ) : ℝ :=
  siteMomentTailFactor m f A 0 + ∑ r : Fin m, siteOccupationTwoFactor m f A r.succ

theorem siteTransferOne_gram_sub_norm_le (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) (ht : Complex.normSq t ≤ 1) :
    let T := siteTransferOne (m := m) f t A
    ‖Tᴴ * T - 1‖ ≤ siteGramOneFactor m f A * Complex.normSq t := by
  dsimp only
  let T := siteTransferOne (m := m) f t A
  rw [← site_occupation_sum_gram T Prod.fst, Fin.sum_univ_succ]
  have hzero : matrixPullback T (siteOccupationProjection Prod.fst 0) = 1 := by
    rw [siteTransferOne_occupation]
    simp only [Fin.val_zero, centralAmplitude_zero, map_one, Complex.ofReal_one, pow_zero, Matrix.conjTranspose_one,
      Matrix.one_mul, one_smul]
  rw [hzero, add_sub_cancel_left, siteGramOneFactor, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [siteTransferOne_occupation_norm]
  have hC : 0 ≤ siteOccupationOneFactor f A r.succ :=
    div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Complex.normSq_nonneg _)
  exact mul_le_mul_of_nonneg_left (site_amp_succ_le t ht r) hC

theorem siteTransferTwo_gram_sub_norm_le (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) (ht : Complex.normSq t ≤ 1) :
    let T := siteTransferTwo (m := m) f t A
    ‖Tᴴ * T - 1‖ ≤ siteGramTwoFactor m f A * Complex.normSq t := by
  dsimp only
  let T := siteTransferTwo (m := m) f t A
  let tail := ∑ r : Fin m, matrixPullback T (siteOccupationProjection Prod.fst r.succ)
  rw [← site_occupation_sum_gram T Prod.fst, Fin.sum_univ_succ]
  have hzero : matrixPullback T (siteOccupationProjection Prod.fst 0) =
      siteTwoOccupationMoment f t A (0 : Fin (m + 1)) := by
    rw [siteTransferTwo_first_occupation, siteTwoOccupationMoment]
    simp only [Fin.val_zero, centralAmplitude_zero, one_mul]
  rw [hzero]
  change ‖siteTwoOccupationMoment f t A (0 : Fin (m + 1)) + tail - 1‖ ≤ _
  rw [show siteTwoOccupationMoment f t A (0 : Fin (m + 1)) + tail - 1 =
    (siteTwoOccupationMoment f t A (0 : Fin (m + 1)) - 1) + tail from by abel]
  have hmain : ‖siteTwoOccupationMoment f t A (0 : Fin (m + 1)) - 1‖ ≤
      siteMomentTailFactor m f A 0 * Complex.normSq t := by
    simpa only [Fin.val_zero, pow_zero, Matrix.conjTranspose_one, Matrix.one_mul] using
      siteTwoOccupationMoment_sub_norm_le f t A (0 : Fin (m + 1)) ht
  have htail : ‖tail‖ ≤ (∑ r : Fin m, siteOccupationTwoFactor m f A r.succ) * Complex.normSq t := by
    dsimp only [tail]
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    refine (siteTransferTwo_occupation_norm_le f t A r.succ ht).trans (mul_le_mul_of_nonneg_left
      (site_amp_succ_le t ht r) ?_)
    exact Finset.sum_nonneg fun s _ => div_nonneg (sq_nonneg _)
      (mul_nonneg (Finset.prod_nonneg fun _ _ => Complex.normSq_nonneg _)
        (Finset.prod_nonneg fun _ _ => Complex.normSq_nonneg _))
  rw [siteGramTwoFactor, add_mul]
  exact (norm_add_le _ _).trans (add_le_add hmain htail)

private theorem site_pullback_sub_norm_le (R Q N : Matrix κ κ ℂ) (hR : ‖R‖ ≤ 1) :
    ‖matrixPullback R Q - N‖ ≤ ‖Q - N‖ + 2 * ‖N‖ * ‖R - 1‖ := by
  have hsplit : matrixPullback R Q - N = matrixPullback R (Q - N) +
      ((R - 1)ᴴ * N * R + N * (R - 1)) := by
    change Rᴴ * Q * R - N = Rᴴ * (Q - N) * R + ((R - 1)ᴴ * N * R + N * (R - 1))
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    noncomm_ring
  rw [hsplit]
  have h₁ : ‖(R - 1)ᴴ * N * R‖ ≤ ‖N‖ * ‖R - 1‖ := by
    calc
      _ ≤ ‖(R - 1)ᴴ * N‖ * ‖R‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖(R - 1)ᴴ * N‖ := mul_le_of_le_one_right (norm_nonneg _) hR
      _ ≤ ‖N‖ * ‖R - 1‖ := by
        rw [mul_comm, ← Matrix.l2_opNorm_conjTranspose (R - 1)]
        exact Matrix.l2_opNorm_mul _ _
  have h₂ : ‖N * (R - 1)‖ ≤ ‖N‖ * ‖R - 1‖ := Matrix.l2_opNorm_mul _ _
  have h₃ := site_contraction_pullback_norm_le R (Q - N) hR
  have h := (norm_add_le _ _).trans
    (add_le_add h₃ ((norm_add_le _ _).trans (add_le_add h₁ h₂)))
  linarith

/-- The rescaled one-port occupation effect, extended to zero drive. -/
def siteOneScaledMoment (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) (k : Fin (m + 1)) : Matrix κ κ ℂ :=
  matrixPullback (siteGramRoot (siteTransferOne (m := m) f t A))⁻¹ ((A ^ k.val)ᴴ * A ^ k.val)

/-- The common rescaled effect of either port of the two-port recurrence. -/
def siteTwoScaledMoment (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) (k : Fin (m + 1)) : Matrix κ κ ℂ :=
  matrixPullback (siteGramRoot (siteTransferTwo (m := m) f t A))⁻¹ (siteTwoOccupationMoment f t A k)

def siteOneStabilityFactor (m : ℕ) (f : ℕ → ℂ) (A : Matrix κ κ ℂ) (k : ℕ) : ℝ :=
  2 * ‖(A ^ k)ᴴ * A ^ k‖ * siteGramOneFactor m f A

def siteTwoStabilityFactor (m : ℕ) (f : ℕ → ℂ) (A : Matrix κ κ ℂ) (k : ℕ) : ℝ :=
  siteMomentTailFactor m f A k + 2 * ‖(A ^ k)ᴴ * A ^ k‖ * siteGramTwoFactor m f A

theorem siteOne_scaled_moment_norm_sub_le [Nonempty κ] (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ)
    (k : Fin (m + 1)) (ht : Complex.normSq t ≤ 1) :
    ‖siteOneScaledMoment f t A k - (A ^ k.val)ᴴ * A ^ k.val‖ ≤
      siteOneStabilityFactor m f A k * Complex.normSq t := by
  let T := siteTransferOne (m := m) f t A
  let R := (siteGramRoot T)⁻¹
  let N := (A ^ k.val)ᴴ * A ^ k.val
  have hT := siteTransferOne_injective (m := m) f t A
  have hfree := siteTransferOne_vacuum_le (m := m) f t A
  have hR : ‖R‖ ≤ 1 := siteGramRoot_inv_norm_le_one T hT hfree
  have hdiff := (siteGramRoot_inv_sub_one_norm_le T hT hfree).trans
    (siteTransferOne_gram_sub_norm_le (m := m) f t A ht)
  change ‖matrixPullback R N - N‖ ≤ _
  refine (site_pullback_sub_norm_le R N N hR).trans ?_
  rw [sub_self, norm_zero, zero_add, siteOneStabilityFactor, mul_assoc (2 * _)]
  exact mul_le_mul_of_nonneg_left hdiff (by positivity)

theorem siteTwo_scaled_moment_norm_sub_le [Nonempty κ] (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ)
    (k : Fin (m + 1)) (ht : Complex.normSq t ≤ 1) :
    ‖siteTwoScaledMoment f t A k - (A ^ k.val)ᴴ * A ^ k.val‖ ≤
      siteTwoStabilityFactor m f A k * Complex.normSq t := by
  let T := siteTransferTwo (m := m) f t A
  let R := (siteGramRoot T)⁻¹
  let Q := siteTwoOccupationMoment f t A k
  let N := (A ^ k.val)ᴴ * A ^ k.val
  have hT := siteTransferTwo_injective (m := m) f t A
  have hfree := siteTransferTwo_vacuum_le (m := m) f t A
  have hR : ‖R‖ ≤ 1 := siteGramRoot_inv_norm_le_one T hT hfree
  have hdiff := (siteGramRoot_inv_sub_one_norm_le T hT hfree).trans
    (siteTransferTwo_gram_sub_norm_le (m := m) f t A ht)
  change ‖matrixPullback R Q - N‖ ≤ _
  refine (site_pullback_sub_norm_le R Q N hR).trans ?_
  rw [siteTwoStabilityFactor, add_mul, mul_assoc (2 * _)]
  exact add_le_add (siteTwoOccupationMoment_sub_norm_le f t A k ht)
    (mul_le_mul_of_nonneg_left hdiff (by positivity))

end
end QMA1D

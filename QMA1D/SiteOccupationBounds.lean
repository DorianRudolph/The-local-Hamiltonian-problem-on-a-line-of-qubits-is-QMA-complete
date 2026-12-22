import QMA1D.SiteOccupations
import QMA1D.MatrixOperatorNorm

/-! Quantitative norm bounds for the recurrence-code occupation effects. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem siteGramRoot_inv_norm_le_one {ι : Type*} [Fintype ι] [Nonempty κ]
    (T : Matrix ι κ ℂ) (hT : Function.Injective T.mulVec)
    (hfree : ∀ v, vecNormSq v ≤ vecNormSq (T.mulVec v)) : ‖(siteGramRoot T)⁻¹‖ ≤ 1 := by
  rw [← operatorNorm_eq_l2]
  apply opNorm_le_of_unit_bound
  intro v hv
  have h := hfree ((siteGramRoot T)⁻¹.mulVec v)
  rw [Matrix.mulVec_mulVec] at h
  change _ ≤ vecNormSq ((siteNormalizedTransfer T).mulVec v) at h
  rw [← siteGram_rayleigh (siteNormalizedTransfer T), siteNormalizedTransfer_isometry T hT] at h
  have hv₁ : rayleigh (1 : Matrix κ κ ℂ) v = 1 := by
    rw [rayleigh, Matrix.one_mulVec, ← vecNormSq, hv]
  exact Real.sqrt_le_one.mpr (h.trans_eq hv₁)

theorem siteTransferOne_vacuum_le (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) (v : κ → ℂ) :
    vecNormSq v ≤ vecNormSq ((siteTransferOne (m := m) f t A).mulVec v) := by
  simpa only [siteTransferOne_mulVec, Fin.val_zero, siteBlock_zero] using
    siteNormSq_slice_le ((siteTransferOne (m := m) f t A).mulVec v) 0

theorem siteTransferTwo_vacuum_le (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) (v : κ → ℂ) :
    vecNormSq v ≤ vecNormSq ((siteTransferTwo (m := m) f t A).mulVec v) := by
  let w := (siteTransferTwo (m := m) f t A).mulVec v
  have h0 := siteNormSq_slice_le (fun p : Fin (m + 1) × κ => w (0, p)) 0
  have h1 := siteNormSq_slice_le w 0
  simpa only [w, siteTransferTwo_mulVec, Fin.val_zero, siteBlock_zero] using h0.trans h1

/-- Pullback by a square contraction is contractive in the Euclidean operator norm. -/
theorem site_contraction_pullback_norm_le (R M : Matrix κ κ ℂ) (hR : ‖R‖ ≤ 1) :
    ‖matrixPullback R M‖ ≤ ‖M‖ := by
  change ‖Rᴴ * M * R‖ ≤ ‖M‖
  calc
    _ ≤ ‖Rᴴ * M‖ * ‖R‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖R‖ * ‖M‖) * ‖R‖ := by
      rw [← Matrix.l2_opNorm_conjTranspose R]
      exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ ‖M‖ * ‖R‖ := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (norm_nonneg _) hR) (norm_nonneg _)
    _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) hR

private theorem siteOccupation_norm_gram {ι δ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq δ]
    (W : Matrix ι κ ℂ) (label : ι → δ) (k : δ) :
    ‖siteOccupationProjection label k * W‖ ^ 2 = ‖matrixPullback W (siteOccupationProjection label k)‖ := by
  let P := siteOccupationProjection label k
  have hPH : Pᴴ = P := by
    apply (Matrix.isHermitian_diagonal_of_self_adjoint _ ?_).eq
    funext p
    change star (if label p = k then (1 : ℂ) else 0) = _
    split <;> simp
  have hPP : P * P = P := by
    unfold P siteOccupationProjection
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext p
    split <;> simp
  have hGram : (P * W)ᴴ * (P * W) = matrixPullback W P := by
    change (P * W)ᴴ * (P * W) = Wᴴ * P * W
    rw [Matrix.conjTranspose_mul, hPH, ← Matrix.mul_assoc (Wᴴ * P) P W,
      Matrix.mul_assoc Wᴴ P P, hPP]
  rw [← hGram, Matrix.l2_opNorm_conjTranspose_mul_self, pow_two]

private theorem site_product_nonneg (f : ℕ → ℂ) (k : ℕ) : 0 ≤ centralProduct f k :=
  Finset.prod_nonneg fun _ _ => Complex.normSq_nonneg _

/-- Occupation coefficient for the one-port norm estimate. -/
def siteOccupationOneFactor (f : ℕ → ℂ) (A : Matrix κ κ ℂ) (k : ℕ) : ℝ :=
  ‖A ^ k‖ ^ 2 / centralProduct f k

/-- Occupation coefficient for either port of the two-port recurrence. -/
def siteOccupationTwoFactor (m : ℕ) (f : ℕ → ℂ) (A : Matrix κ κ ℂ) (k : ℕ) : ℝ :=
  ∑ s : Fin (m + 1), ‖A ^ (k + s.val)‖ ^ 2 / (centralProduct f k * centralProduct f s)

private theorem siteOccupationOneFactor_nonneg (f : ℕ → ℂ) (A : Matrix κ κ ℂ) (k : ℕ) :
    0 ≤ siteOccupationOneFactor f A k := div_nonneg (sq_nonneg _) (site_product_nonneg f k)

private theorem siteOccupationTwoFactor_nonneg (m : ℕ) (f : ℕ → ℂ) (A : Matrix κ κ ℂ) (k : ℕ) :
    0 ≤ siteOccupationTwoFactor m f A k := Finset.sum_nonneg fun s _ =>
      div_nonneg (sq_nonneg _) (mul_nonneg (site_product_nonneg f k) (site_product_nonneg f s))

theorem siteTransferOne_occupation_norm (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) (k : Fin (m + 1)) :
    ‖matrixPullback (siteTransferOne f t A) (siteOccupationProjection Prod.fst k)‖ =
      siteOccupationOneFactor f A k * Complex.normSq t ^ k.val := by
  rw [siteTransferOne_occupation, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Complex.normSq_nonneg _),
    centralAmplitude_normSq, Matrix.l2_opNorm_conjTranspose_mul_self, siteOccupationOneFactor]
  ring

theorem siteTransferTwo_occupation_norm_le (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) (k : Fin (m + 1))
    (ht : Complex.normSq t ≤ 1) :
    ‖matrixPullback (siteTransferTwo f t A) (siteOccupationProjection Prod.fst k)‖ ≤
      siteOccupationTwoFactor m f A k * Complex.normSq t ^ k.val := by
  rw [siteTransferTwo_first_occupation, siteOccupationTwoFactor, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Complex.normSq_nonneg _),
    Matrix.l2_opNorm_conjTranspose_mul_self, Complex.normSq_mul, centralAmplitude_normSq, centralAmplitude_normSq,
    div_mul_div_comm, ← pow_add]
  calc
    _ = ‖A ^ (k.val + s.val)‖ ^ 2 / (centralProduct f k * centralProduct f s) *
        Complex.normSq t ^ (k.val + s.val) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (Complex.normSq_nonneg t) ht (Nat.le_add_right _ _))
      (div_nonneg (sq_nonneg _) (mul_nonneg (site_product_nonneg f k) (site_product_nonneg f s)))

private theorem siteOccupation_norm_bounds {ι δ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq δ]
    [Nonempty κ] (W : Matrix ι κ ℂ) (label : ι → δ) (k : δ) (t : ℂ) (r : ℕ)
    {C : ℝ} (hC : 0 ≤ C) (h : ‖matrixPullback W (siteOccupationProjection label k)‖ ≤ C * Complex.normSq t ^ r) :
    opNorm (matrixPullback W (siteOccupationProjection label k)) ≤ C * Complex.normSq t ^ r ∧
      opNorm (siteOccupationProjection label k * W) ≤ Real.sqrt C * ‖t‖ ^ r := by
  rw [operatorNorm_eq_l2, operatorNorm_eq_l2]
  refine ⟨h, ?_⟩
  have hb : 0 ≤ C * Complex.normSq t ^ r := mul_nonneg hC (pow_nonneg (Complex.normSq_nonneg _) _)
  have hsq := (Real.le_sqrt (norm_nonneg _) hb).mpr ((siteOccupation_norm_gram W label k).trans_le h)
  rw [Real.sqrt_mul hC, ← Complex.sq_norm, ← pow_mul, Nat.mul_comm 2 r, pow_mul,
    Real.sqrt_sq (pow_nonneg (norm_nonneg _) _)] at hsq
  exact hsq

/-- The compressed effect costs two powers per occupied rung, and restricting
the occupation projector to the one-port code costs one power per rung. -/
theorem siteOne_occupation_bounds [Nonempty κ] (f : ℕ → ℂ) (t : ℂ)
    (A : Matrix κ κ ℂ) (k : Fin (m + 1)) :
    let W := siteNormalizedTransfer (siteTransferOne f t A)
    let P := siteOccupationProjection Prod.fst k
    let C := siteOccupationOneFactor f A k
    opNorm (matrixPullback W P) ≤ C * Complex.normSq t ^ k.val ∧
      opNorm (P * W) ≤ Real.sqrt C * ‖t‖ ^ k.val := by
  dsimp only
  apply siteOccupation_norm_bounds _ _ _ _ _ (siteOccupationOneFactor_nonneg f A k)
  let T := siteTransferOne (m := m) f t A
  have hR := siteGramRoot_inv_norm_le_one T (siteTransferOne_injective f t A) (siteTransferOne_vacuum_le f t A)
  rw [siteNormalizedTransfer_pullback]
  exact (site_contraction_pullback_norm_le _ _ hR).trans_eq (siteTransferOne_occupation_norm f t A k)

/-- Both ports of the two-port site obey the same occupation rates. -/
theorem siteTwo_occupation_bounds [Nonempty κ] (f : ℕ → ℂ) (t : ℂ)
    (A : Matrix κ κ ℂ) (k : Fin (m + 1)) (ht : Complex.normSq t ≤ 1) :
    let W := siteNormalizedTransfer (siteTransferTwo f t A)
    let P₁ := siteOccupationProjection Prod.fst k
    let P₂ := siteOccupationProjection (fun p => p.2.1) k
    let C := siteOccupationTwoFactor m f A k
    (opNorm (matrixPullback W P₁) ≤ C * Complex.normSq t ^ k.val ∧
      opNorm (P₁ * W) ≤ Real.sqrt C * ‖t‖ ^ k.val) ∧
    (opNorm (matrixPullback W P₂) ≤ C * Complex.normSq t ^ k.val ∧
      opNorm (P₂ * W) ≤ Real.sqrt C * ‖t‖ ^ k.val) := by
  dsimp only
  let T := siteTransferTwo (m := m) f t A
  let W := siteNormalizedTransfer T
  have hR := siteGramRoot_inv_norm_le_one T (siteTransferTwo_injective f t A) (siteTransferTwo_vacuum_le f t A)
  have h₁ : ‖matrixPullback W (siteOccupationProjection Prod.fst k)‖ ≤
      siteOccupationTwoFactor m f A k * Complex.normSq t ^ k.val := by
    rw [siteNormalizedTransfer_pullback]
    exact (site_contraction_pullback_norm_le _ _ hR).trans (siteTransferTwo_occupation_norm_le f t A k ht)
  have h₂ : ‖matrixPullback W (siteOccupationProjection (fun p => p.2.1) k)‖ ≤
      siteOccupationTwoFactor m f A k * Complex.normSq t ^ k.val := by
    rw [siteNormalizedTransfer_pullback, siteTransferTwo_second_occupation, ← siteNormalizedTransfer_pullback]
    exact h₁
  exact ⟨siteOccupation_norm_bounds _ _ _ _ _ (siteOccupationTwoFactor_nonneg m f A k) h₁,
    siteOccupation_norm_bounds _ _ _ _ _ (siteOccupationTwoFactor_nonneg m f A k) h₂⟩

end
end QMA1D

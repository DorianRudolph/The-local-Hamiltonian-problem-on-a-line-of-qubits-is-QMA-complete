import QMA1D.PathParentBlocks
import QMA1D.SiteRealization

/-! The physical data and auxiliary square at either end of a path edge. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

attribute [local irreducible] W_aux W_data auxSitePhysicalSquareOne siteSquareOne auxSiteLadder contactA

/-- Select the site on the specified side of a mediator. -/
def pathContactSite {n : ℕ} (e : Fin (n - 1)) (rightSide : Bool) : Fin n :=
  if rightSide then bondRight e else bondLeft e

/-- The selected data spin faces the auxiliary on that side of the mediator. -/
def pathContactDataSpin (rightSide : Bool) : Fin 7 :=
  if rightSide then 0 else Fin.last 6

private theorem pathContactBlocks_ne {n : ℕ} (e : Fin (n - 1)) (rightSide : Bool) :
    (Sum.inr (Sum.inr (e, rightSide)) : PathParentBlock n) ≠ Sum.inl (pathContactSite e rightSide) :=
  Sum.inr_ne_inl

/-- Insert the physical one-port square at the selected data and auxiliary contact. -/
def pathPhysicalSiteContact {n : ℕ} (e : Fin (n - 1)) (rightSide : Bool) (t : ℝ) :
    Matrix (PathPhysicalConfig n) (PathPhysicalConfig n) ℂ :=
  liftSitePair (ι := fun b : PathParentBlock n => Fin (2 ^ pathParentBlockLength b))
    (.inr (.inr (e, rightSide))) (.inl (pathContactSite e rightSide)) (pathContactBlocks_ne e rightSide)
    (auxSitePhysicalSquareOne (pathContactDataSpin rightSide) t)

/-- The one-port square embedded in the parent-code product. -/
def pathParentSiteContact {n : ℕ} (e : Fin (n - 1)) (rightSide : Bool) (t : ℝ) :
    Matrix (PathParentConfig n) (PathParentConfig n) ℂ :=
  liftSitePair (ι := fun b : PathParentBlock n => Fin (pathParentBlockLength b + 1))
    (.inr (.inr (e, rightSide))) (.inl (pathContactSite e rightSide)) (pathContactBlocks_ne e rightSide)
    (siteSquareOne (m := 63) auxSiteLadder (t : ℂ) contactA)

private theorem liftSitePair_hermitian {σ : Type*} [Fintype σ] [DecidableEq σ]
    {ι : σ → Type*} [∀ j, DecidableEq (ι j)] (a b : σ) (hab : a ≠ b)
    {A : Matrix (ι a × ι b) (ι a × ι b) ℂ} (hA : A.IsHermitian) :
    (liftSitePair a b hab A).IsHermitian := by
  unfold liftSitePair liftSiteSupport
  apply Matrix.IsHermitian.reindex
  rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
    (hA.reindex (sitePairEquiv a b hab ι).symm).eq, Matrix.conjTranspose_one]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
set_option exponentiation.threshold 8192 in
/-- Each physical site contact gives the corresponding one-port square on the full parent code. -/
theorem pathPhysicalSiteContact_compression {n : ℕ} (e : Fin (n - 1)) (rightSide : Bool) (t : ℝ) :
    matrixPullback (pathParentEncoding n) (pathPhysicalSiteContact e rightSide t) =
      pathParentSiteContact e rightSide t := by
  let a : PathParentBlock n := .inr (.inr (e, rightSide))
  let b : PathParentBlock n := .inl (pathContactSite e rightSide)
  let ι (j : PathParentBlock n) := Fin (2 ^ pathParentBlockLength j)
  let κ (j : PathParentBlock n) := Fin (pathParentBlockLength j + 1)
  let F (j : PathParentBlock n) : Matrix (ι j) (κ j) ℂ := (pathParentBlockCode j).mat
  let A : Matrix (ι a × ι b) (ι a × ι b) ℂ := auxSitePhysicalSquareOne (pathContactDataSpin rightSide) t
  let S : Matrix (κ a × κ b) (κ a × κ b) ℂ := siteSquareOne (m := 63) auxSiteLadder (t : ℂ) contactA
  have hc : matrixPullback (F a ⊗ₖ F b) A = S :=
    auxSitePhysicalSquareOne_compression (pathContactDataSpin rightSide) t
  have h := liftSitePair_compression a b (pathContactBlocks_ne e rightSide) A F
    (fun j => (pathParentBlockCode j).is_iso)
  exact h.trans (congrArg (liftSitePair (ι := κ) a b (pathContactBlocks_ne e rightSide)) hc)

theorem pathPhysicalSiteContact_norm_le {n : ℕ} (e : Fin (n - 1)) (rightSide : Bool) (t : ℝ) :
    opNorm (pathPhysicalSiteContact e rightSide t) ≤ opNorm (auxSitePhysicalSquareOne (pathContactDataSpin rightSide) t) :=
  liftSitePair_norm_le _ _ _ _

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 8192 in
theorem pathPhysicalSiteContact_isHermitian {n : ℕ} (e : Fin (n - 1)) (rightSide : Bool) (t : ℝ) :
    (pathPhysicalSiteContact e rightSide t).IsHermitian :=
  liftSitePair_hermitian (ι := fun b : PathParentBlock n => Fin (2 ^ pathParentBlockLength b))
    (.inr (.inr (e, rightSide))) (.inl (pathContactSite e rightSide)) (pathContactBlocks_ne e rightSide)
    (auxSitePhysicalSquareOne_isHermitian _ _)

/-- Add one weighted physical square for every data and auxiliary contact. -/
def pathPhysicalSitePenalty (n : ℕ) (t s : ℝ) :
    Matrix (PathPhysicalConfig n) (PathPhysicalConfig n) ℂ :=
  ∑ e : Fin (n - 1) × Bool,
    let d := pathSiteDrive t s (pathContactSite e.1 e.2)
    ((1 / d ^ 127 : ℝ) : ℂ) • pathPhysicalSiteContact e.1 e.2 d

theorem pathPhysicalSitePenalty_isHermitian (n : ℕ) (t s : ℝ) :
    (pathPhysicalSitePenalty n t s).IsHermitian := by
  unfold pathPhysicalSitePenalty
  apply isSelfAdjoint_sum
  intro e _
  exact (pathPhysicalSiteContact_isHermitian e.1 e.2 _).smul (Complex.conj_ofReal _)

theorem pathPhysicalSitePenalty_compression (n : ℕ) (t s : ℝ) :
    matrixPullback (pathParentEncoding n) (pathPhysicalSitePenalty n t s) =
      ∑ e : Fin (n - 1) × Bool,
        let d := pathSiteDrive t s (pathContactSite e.1 e.2)
        ((1 / d ^ 127 : ℝ) : ℂ) • pathParentSiteContact e.1 e.2 d := by
  simp only [pathPhysicalSitePenalty, map_sum, map_smul, pathPhysicalSiteContact_compression]

set_option maxRecDepth 8192 in
/-- The sum of the physical site-square norms is bounded by the parent-projection budget. -/
theorem exists_pathPhysicalSitePenalty_norm_bound :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) {t s : ℝ}, 0 < t → t ≤ s → s ≤ 1 →
      (∑ e : Fin (n - 1) × Bool,
        let d := pathSiteDrive t s (pathContactSite e.1 e.2)
        opNorm (((1 / d ^ 127 : ℝ) : ℂ) • pathPhysicalSiteContact e.1 e.2 d)) ≤ (n : ℝ) * (C / t ^ 127) := by
  obtain ⟨B, hB, hLocal⟩ := auxSitePhysicalSquare_uniform_norm_bound
  refine ⟨2 * B, by positivity, fun n {t s} ht hts hs => ?_⟩
  have hOne (e : Fin (n - 1) × Bool) :
      let d := pathSiteDrive t s (pathContactSite e.1 e.2)
      opNorm (((1 / d ^ 127 : ℝ) : ℂ) • pathPhysicalSiteContact e.1 e.2 d) ≤ B / t ^ 127 := by
    intro d
    have htd : t ≤ d := by unfold d pathSiteDrive; split; exact le_rfl; exact hts
    have hd := ht.trans_le htd
    have hd₁ : d ≤ 1 := by unfold d pathSiteDrive; split; exact hts.trans hs; exact hs
    have hLocal' : opNorm (pathPhysicalSiteContact e.1 e.2 d) ≤ B :=
      (pathPhysicalSiteContact_norm_le _ _ _).trans ((hLocal _ 0 d hd.le hd₁).1)
    refine (operatorNorm_smul_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (one_div_nonneg.mpr (pow_nonneg hd.le _))]
    calc
      _ ≤ (1 / d ^ 127) * B := mul_le_mul_of_nonneg_left hLocal' (by positivity)
      _ = B / d ^ 127 := by ring
      _ ≤ _ := div_le_div_of_nonneg_left hB.le (pow_pos ht _) (pow_le_pow_left₀ ht.le htd _)
  have hN : (((n - 1 : ℕ) : ℝ)) ≤ n := Nat.cast_le.mpr (Nat.sub_le n 1)
  calc
    _ ≤ ∑ _ : Fin (n - 1) × Bool, B / t ^ 127 := Finset.sum_le_sum fun e _ => hOne e
    _ = ((n - 1 : ℕ) : ℝ) * ((2 * B) / t ^ 127) := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hN (by positivity)

end
end QMA1D

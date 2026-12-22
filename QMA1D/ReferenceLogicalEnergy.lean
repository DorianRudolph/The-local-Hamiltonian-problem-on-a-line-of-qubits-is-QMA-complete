import QMA1D.ReferenceLogicalDimension
import QMA1D.ReferenceSecondOrderEnergy

/-! The reference-chain second-order energy estimate in its canonical logical coordinates. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

/-- Apply the cubic estimate in the calibrated product ground code, with the ground-space
dimension and a nonempty complement derived from the reference-chain geometry. -/
theorem referenceChain_logical_secondOrder_energy {m : ℕ}
    (V₁ V₂ : Matrix (ReferenceChainState m) (ReferenceChainState m) ℂ)
    (hV₁ : V₁.IsHermitian) (hV₂ : V₂.IsHermitian)
    (hFirst : referenceChainProjector m * V₁ * referenceChainProjector m = 0)
    {ε L : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hL : 0 ≤ L)
    (hV₁Norm : ‖V₁‖ ≤ L) (hV₂Norm : ‖V₂‖ ≤ L)
    (hSmall : 2 * ε * L ≤ referenceChainGap / 4) :
    let V := (ε : ℂ) • V₁ + ((ε^2 : ℝ) : ℂ) • V₂
    let T := ((ε^2 : ℝ) : ℂ) • matrixPullback (referenceGroundEncoding m)
      (V₂ - V₁ * referenceChainReducedResolvent m * V₁)
    |Emin (referenceChainH0 m + V) - Emin T| ≤
      (8 * L^3 / referenceChainGap^2 + 6 * L^2 / referenceChainGap) * ε^3 := by
  intro V T
  let d := Fintype.card (ReferenceLogicalState m)
  let k := Fintype.card (ReferenceChainState m) - d
  let e : ReferenceLogicalState m ≃ Fin d := Fintype.equivFin _
  let W := (referenceGroundEncoding m).submatrix id e.symm
  haveI : NeZero d := ⟨by dsimp only [d]; rw [referenceLogicalState_card]; positivity⟩
  haveI : NeZero k := ⟨Nat.ne_of_gt (Nat.sub_pos_of_lt (referenceLogicalState_card_lt_chainState m))⟩
  have hCard : Fintype.card (ReferenceChainState m) = Fintype.card (Fin d ⊕ Fin k) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    exact (Nat.sub_add_cancel (referenceLogicalState_card_lt_chainState m).le).symm.trans (Nat.add_comm k d)
  have hW : Wᴴ * W = 1 := by
    rw [show W = (referenceGroundEncoding m).submatrix (Equiv.refl _) e.symm from rfl,
      Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, referenceGroundEncoding_isometry,
      Matrix.submatrix_one_equiv]
  have hP : W * Wᴴ = referenceChainProjector m := by
    rw [show W = (referenceGroundEncoding m).submatrix id e.symm from rfl,
      Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id,
      referenceGroundEncoding_projector]
  have h := referenceChain_secondOrder_energy (k := k) W hW hP hCard V₁ V₂ hV₁ hV₂ hFirst
    hε hε₁ hL hV₁Norm hV₂Norm hSmall
  have hT : ((ε^2 : ℝ) : ℂ) • matrixPullback W
        (V₂ - V₁ * referenceChainReducedResolvent m * V₁) = Matrix.reindex e e T := by
    have hReindex := matrixPullback_reindex (Equiv.refl (ReferenceChainState m)) e
      (referenceGroundEncoding m) (V₂ - V₁ * referenceChainReducedResolvent m * V₁)
    rw [Matrix.reindex_refl_refl] at hReindex
    change ((ε^2 : ℝ) : ℂ) • matrixPullback W (V₂ - V₁ * referenceChainReducedResolvent m * V₁) =
      Matrix.reindexLinearEquiv ℂ ℂ e e T
    rw [show T = ((ε^2 : ℝ) : ℂ) • matrixPullback (referenceGroundEncoding m)
      (V₂ - V₁ * referenceChainReducedResolvent m * V₁) from rfl, map_smul]
    exact congrArg (((ε^2 : ℝ) : ℂ) • ·) hReindex
  dsimp only at h
  rwa [hT, emin_reindex] at h

/-- If the compressed second-order operator implements a scaled logical Hamiltonian plus
a scalar, the physical ground energy has that same affine form up to the cubic remainder. -/
theorem referenceChain_effective_energy_estimate {m : ℕ}
    (V₁ V₂ : Matrix (ReferenceChainState m) (ReferenceChainState m) ℂ)
    (hV₁ : V₁.IsHermitian) (hV₂ : V₂.IsHermitian)
    (hFirst : referenceChainProjector m * V₁ * referenceChainProjector m = 0)
    (K : Matrix (ReferenceLogicalState m) (ReferenceLogicalState m) ℂ) {s c ε L : ℝ}
    (hs : 0 ≤ s)
    (hEff : matrixPullback (referenceGroundEncoding m)
      (V₂ - V₁ * referenceChainReducedResolvent m * V₁) = (s : ℂ) • K + (c : ℂ) • 1)
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hL : 0 ≤ L)
    (hV₁Norm : ‖V₁‖ ≤ L) (hV₂Norm : ‖V₂‖ ≤ L)
    (hSmall : 2 * ε * L ≤ referenceChainGap / 4) :
    let V := (ε : ℂ) • V₁ + ((ε^2 : ℝ) : ℂ) • V₂
    |Emin (referenceChainH0 m + V) - (ε^2 * s * Emin K + ε^2 * c)| ≤
      (8 * L^3 / referenceChainGap^2 + 6 * L^2 / referenceChainGap) * ε^3 := by
  intro V
  haveI : Nonempty (ReferenceLogicalState m) := ⟨fun b => by
    cases b
    · exact 0
    · exact ()⟩
  have h := referenceChain_logical_secondOrder_energy V₁ V₂ hV₁ hV₂ hFirst
    hε hε₁ hL hV₁Norm hV₂Norm hSmall
  dsimp only at h
  rw [hEff, smul_add, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    emin_affine K (mul_nonneg (sq_nonneg ε) hs) (ε^2 * c)] at h
  exact h

end

end QMA1D

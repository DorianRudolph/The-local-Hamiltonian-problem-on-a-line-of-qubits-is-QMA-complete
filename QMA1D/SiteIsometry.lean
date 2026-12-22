import QMA1D.SiteCode
import Mathlib.Analysis.Matrix.Order

/-! Gram normalization of the explicit site recurrence transfer matrices. -/

namespace QMA1D

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Positive square root of the transfer Gram matrix. -/
def siteGramRoot (T : Matrix ι κ ℂ) : Matrix κ κ ℂ :=
  CFC.sqrt (Tᴴ * T)

/-- The paper's isometric encoding `T (Tᴴ T)⁻¹ᐟ²`. -/
def siteNormalizedTransfer (T : Matrix ι κ ℂ) : Matrix ι κ ℂ :=
  T * (siteGramRoot T)⁻¹

theorem siteGramRoot_mul_self (T : Matrix ι κ ℂ) :
    siteGramRoot T * siteGramRoot T = Tᴴ * T := by
  rw [← sq]
  exact CFC.sq_sqrt _ (Matrix.posSemidef_conjTranspose_mul_self T).nonneg

omit [DecidableEq κ] in
theorem siteTransfer_gram_posDef (T : Matrix ι κ ℂ) (hT : Function.Injective T.mulVec) :
    (Tᴴ * T).PosDef := by
  apply (Matrix.posSemidef_conjTranspose_mul_self T).posDef_iff_mulVec_injective.mpr
  intro v w h
  have hdiff : (Tᴴ * T).mulVec (v - w) = 0 := by
    rw [Matrix.mulVec_sub, h, sub_self]
  have hzero : T.mulVec (v - w) = 0 :=
    (Matrix.conjTranspose_mul_self_mulVec_eq_zero T _).mp hdiff
  exact sub_eq_zero.mp (hT (hzero.trans (Matrix.mulVec_zero T).symm))

theorem siteGramRoot_isUnit (T : Matrix ι κ ℂ) (hT : Function.Injective T.mulVec) :
    IsUnit (siteGramRoot T) := by
  apply (isUnit_pow_iff (n := 2) (by decide)).mp
  rw [sq, siteGramRoot_mul_self]
  exact (siteTransfer_gram_posDef T hT).isUnit

theorem siteNormalizedTransfer_isometry (T : Matrix ι κ ℂ) (hT : Function.Injective T.mulVec) :
    (siteNormalizedTransfer T)ᴴ * siteNormalizedTransfer T = 1 := by
  have hs : (siteGramRoot T).IsHermitian := (CFC.sqrt_nonneg (Tᴴ * T)).posSemidef.isHermitian
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (siteGramRoot_isUnit T hT)
  unfold siteNormalizedTransfer
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, hs.eq,
    Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ T, ← siteGramRoot_mul_self,
    Matrix.mul_assoc (siteGramRoot T), Matrix.mul_nonsing_inv _ hu,
    Matrix.mul_one, Matrix.nonsing_inv_mul _ hu]

theorem siteNormalizedTransfer_range (T : Matrix ι κ ℂ) (hT : Function.Injective T.mulVec) :
    LinearMap.range (siteNormalizedTransfer T).mulVecLin = LinearMap.range T.mulVecLin := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (siteGramRoot_isUnit T hT)
  ext ψ
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, siteNormalizedTransfer,
    ← Matrix.mulVec_mulVec]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨v, rfl⟩
    refine ⟨(siteGramRoot T).mulVec v, ?_⟩
    rw [Matrix.mulVec_mulVec v (siteGramRoot T)⁻¹ (siteGramRoot T),
      Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

theorem siteComparisonOne_kernel_isometry {m : ℕ} (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ)
    (hf : ∀ r < m, f r ≠ 0) :
    let W := siteNormalizedTransfer (siteTransferOne (m := m) f t A)
    Wᴴ * W = 1 ∧
      LinearMap.ker (siteComparisonOne (m := m) f t A).mulVecLin = LinearMap.range W.mulVecLin := by
  dsimp only
  have hT := siteTransferOne_injective (m := m) f t A
  exact ⟨siteNormalizedTransfer_isometry _ hT, (siteComparisonOne_kernel_eq_range f t A hf).trans
    (siteNormalizedTransfer_range _ hT).symm⟩

theorem siteComparisonTwo_kernel_isometry {m : ℕ} (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ)
    (hf : ∀ r < m, f r ≠ 0) :
    let W := siteNormalizedTransfer (siteTransferTwo (m := m) f t A)
    Wᴴ * W = 1 ∧
      LinearMap.ker (siteComparisonTwo (m := m) f t A).mulVecLin = LinearMap.range W.mulVecLin := by
  dsimp only
  have hT := siteTransferTwo_injective (m := m) f t A
  exact ⟨siteNormalizedTransfer_isometry _ hT, (siteComparisonTwo_kernel_eq_range f t A hf).trans
    (siteNormalizedTransfer_range _ hT).symm⟩

end
end QMA1D

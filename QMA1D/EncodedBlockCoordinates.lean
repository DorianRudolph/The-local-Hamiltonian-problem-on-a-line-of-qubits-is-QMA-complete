import QMA1D.SiteBoundary
import QMA1D.FintypeSiteEnergy
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Extend an encoded ground basis to an orthonormal block basis of the physical space. -/

namespace QMA1D

open Matrix
open scoped InnerProductSpace

noncomputable section

/-- Complete the columns of an isometry to an orthonormal basis with the original
columns in the left summand. -/
theorem isometry_complete_columns {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (W : Matrix α β ℂ) (hW : Wᴴ * W = 1)
    (hCard : Fintype.card α = Fintype.card (β ⊕ γ)) :
    ∃ U : Matrix α (β ⊕ γ) ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ U.submatrix id Sum.inl = W := by
  let v : β ⊕ γ → EuclideanSpace ℂ α :=
    Sum.elim (fun j => WithLp.toLp 2 (fun i => W i j)) 0
  let s : Set (β ⊕ γ) := Set.range Sum.inl
  have hv : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    obtain ⟨i, rfl⟩ := hi
    obtain ⟨j, rfl⟩ := hj
    have hEntry := congrArg (fun A : Matrix β β ℂ => A i j) hW
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hEntry
    change ⟪WithLp.toLp 2 (fun r => W r i), WithLp.toLp 2 (fun r => W r j)⟫_ℂ = _
    rw [EuclideanSpace.inner_toLp_toLp]
    simpa only [dotProduct, Pi.star_apply, mul_comm, Subtype.ext_iff, Sum.inl.injEq] using hEntry
  have hn : Module.finrank ℂ (EuclideanSpace ℂ α) = Fintype.card (β ⊕ γ) :=
    by simpa only [finrank_euclideanSpace] using hCard
  obtain ⟨B, hB⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hn hv
  let A := EuclideanSpace.basisFun α ℂ
  let U := A.toBasis.toMatrix B
  refine ⟨U, A.toMatrix_orthonormalBasis_conjTranspose_mul_self B,
    A.toMatrix_orthonormalBasis_self_mul_conjTranspose B, ?_⟩
  ext i j : 1
  change A.toBasis.repr (B (Sum.inl j)) i = W i j
  rw [hB (Sum.inl j) ⟨j, rfl⟩]
  rfl

/-- A rectangular matrix with two inverse isometry identities gives a change of basis
and preserves the least Rayleigh quotient. -/
theorem emin_isometric_coordinates {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (U : Matrix α β ℂ) (A : Matrix α α ℂ) (hU : Uᴴ * U = 1) (hUU : U * Uᴴ = 1) :
    Emin (matrixPullback U A) = Emin A := by
  have hNorm (v : β → ℂ) : vecNormSq (U.mulVec v) = vecNormSq v := by
    unfold vecNormSq
    rw [innerVec_mulVec_conjTranspose, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  have hRayleigh (v : β → ℂ) : rayleigh (matrixPullback U A) v = rayleigh A (U.mulVec v) := by
    unfold rayleigh
    change (innerVec v ((Uᴴ * A * U).mulVec v)).re = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, innerVec_conjTranspose_mulVec,
      Matrix.conjTranspose_conjTranspose]
  unfold Emin
  congr 1
  ext z
  constructor
  · rintro ⟨v, hv, hz⟩
    exact ⟨U.mulVec v, (hNorm v).trans hv, hz.trans (hRayleigh v)⟩
  · rintro ⟨v, hv, hz⟩
    let x := Uᴴ.mulVec v
    have hx : U.mulVec x = v := by
      change U.mulVec (Uᴴ.mulVec v) = _
      rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
    exact ⟨x, (hNorm x).symm.trans (hx ▸ hv), hz.trans (hx ▸ (hRayleigh x).symm)⟩

/-- Compression by a column-partitioned matrix in the corresponding block coordinates. -/
theorem matrixPullback_fromCols {α β γ : Type*} [Fintype α]
    (W : Matrix α β ℂ) (Z : Matrix α γ ℂ) (A : Matrix α α ℂ) :
    matrixPullback (Matrix.fromCols W Z) A =
      Matrix.fromBlocks (matrixPullback W A) (Wᴴ * A * Z) (Zᴴ * A * W) (matrixPullback Z A) := by
  change (Matrix.fromCols W Z)ᴴ * A * Matrix.fromCols W Z = _
  rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromRows_mul,
    Matrix.fromRows_mul_fromCols]
  rfl

open scoped Matrix.Norms.L2Operator in
/-- Compressing on a pair of finite isometric coordinate spaces cannot increase the operator norm. -/
theorem matrixPullback_norm_le_of_unitary {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β]
    (U : Matrix α β ℂ) (A : Matrix α α ℂ) (hU : Uᴴ * U = 1) (hUU : U * Uᴴ = 1) :
    ‖matrixPullback U A‖ ≤ ‖A‖ := by
  have hU₀ : ‖U‖ ≤ 1 :=
    (operatorNorm_eq_l2 U).symm.trans_le (operatorNorm_isometry_le_one U hU)
  have hAdj : (Uᴴ)ᴴ * Uᴴ = 1 := by rwa [Matrix.conjTranspose_conjTranspose]
  have hU₁ : ‖Uᴴ‖ ≤ 1 :=
    (operatorNorm_eq_l2 Uᴴ).symm.trans_le (operatorNorm_isometry_le_one Uᴴ hAdj)
  calc
    ‖matrixPullback U A‖ = ‖Uᴴ * A * U‖ := rfl
    _ ≤ ‖Uᴴ * A‖ * ‖U‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖Uᴴ * A‖ := mul_le_of_le_one_right (norm_nonneg _) hU₀
    _ ≤ ‖Uᴴ‖ * ‖A‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖A‖ := mul_le_of_le_one_left (norm_nonneg _) hU₁

end

end QMA1D

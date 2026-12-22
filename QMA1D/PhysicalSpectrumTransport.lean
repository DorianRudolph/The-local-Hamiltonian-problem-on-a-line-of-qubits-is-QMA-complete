import QMA1D.SiteBoundary
import Mathlib.Analysis.Matrix.Spectrum

/-! Transport eigenvalue multiplicities through the physical reordering, gauge, and scalar shift. -/

namespace QMA1D

open Matrix Polynomial

noncomputable section

/-- All eigenvalues of a Hermitian finite matrix, counted with their multiplicities. -/
def realEigenvalueMultiset {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) : Multiset ℝ :=
  Finset.univ.val.map hA.eigenvalues

theorem realEigenvalueMultiset_roots {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    A.charpoly.roots.map Complex.re = realEigenvalueMultiset hA := by
  rw [hA.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  rfl

theorem realEigenvalueMultiset_reindex {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) {A : Matrix α α ℂ} (hA : A.IsHermitian)
    (hB : (Matrix.reindex e e A).IsHermitian) :
    realEigenvalueMultiset hB = realEigenvalueMultiset hA := by
  rw [← realEigenvalueMultiset_roots hB, ← realEigenvalueMultiset_roots hA, Matrix.charpoly_reindex]

theorem realEigenvalueMultiset_pullback {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (hU : Uᴴ * U = 1) (hUU : U * Uᴴ = 1)
    {A : Matrix α α ℂ} (hA : A.IsHermitian) (hB : (matrixPullback U A).IsHermitian) :
    realEigenvalueMultiset hB = realEigenvalueMultiset hA := by
  rw [← realEigenvalueMultiset_roots hB, ← realEigenvalueMultiset_roots hA]
  have h : (matrixPullback U A).charpoly = A.charpoly := by
    change (Uᴴ * A * U).charpoly = _
    rw [Matrix.charpoly_mul_comm (Uᴴ * A) U, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  rw [h]

theorem realEigenvalueMultiset_add_scalar {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) (c : ℝ)
    (hB : (A + (c : ℂ) • 1).IsHermitian) :
    realEigenvalueMultiset hB = (realEigenvalueMultiset hA).map (fun r => r + c) := by
  have hPlus : A + (c : ℂ) • 1 = A - Matrix.scalar α (-(c : ℂ)) := by
    ext i j : 1
    by_cases h : i = j <;> simp [Matrix.scalar, Matrix.one_apply, Matrix.smul_apply, h, sub_neg_eq_add]
  have hChar : (A + (c : ℂ) • 1).charpoly = A.charpoly.comp (Polynomial.C 1 * X + Polynomial.C (-(c : ℂ))) := by
    rw [hPlus, Matrix.charpoly_sub_scalar, map_one, one_mul]
  rw [← realEigenvalueMultiset_roots hB, hChar, Polynomial.roots_comp_C_mul_X_add_C _ _ _ isUnit_one,
    ← realEigenvalueMultiset_roots hA, Multiset.map_map, Multiset.map_map]
  apply congrArg (fun f => A.charpoly.roots.map f)
  funext z
  simp [Function.comp_def, Complex.add_re, sub_neg_eq_add]

/-- Counting by an eigenvalue inequality in the multiset agrees with counting its eigenvalue labels. -/
theorem realEigenvalueMultiset_filter_card {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) (p : ℝ → Prop) [DecidablePred p] :
    ((realEigenvalueMultiset hA).filter p).card = Fintype.card {i // p (hA.eigenvalues i)} := by
  classical
  rw [realEigenvalueMultiset, Multiset.filter_map, Multiset.card_map]
  change ((Finset.univ.filter fun i => p (hA.eigenvalues i)).card) = _
  rw [← Fintype.card_subtype]

end

end QMA1D

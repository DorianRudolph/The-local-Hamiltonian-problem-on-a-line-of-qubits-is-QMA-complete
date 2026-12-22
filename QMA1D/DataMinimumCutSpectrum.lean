import QMA1D.DataMinimumProductCut
import QMA1D.SitePairPullback
import Mathlib.Analysis.Matrix.Spectrum

/-! A factored cut penalty has a kernel spanned by a subset of a product basis. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

private theorem diagonal_kronecker_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (a : α → ℂ) (b : β → ℂ) :
    Matrix.diagonal a ⊗ₖ Matrix.diagonal b =
      Matrix.diagonal (fun x : α × β => a x.1 * b x.2) := by
  ext ⟨i, j⟩ ⟨k, l⟩ : 1
  simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl]

/-- In the product of the two eigenbases, the kernel of a cut term consists exactly of
the configurations where at least one of the local eigenvalues vanishes. -/
theorem productCut_kernel_coordinates {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : Matrix α α ℂ} {B : Matrix β β ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∃ (W : Matrix (α × β) (α × β) ℂ), Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      (∀ v : α × β → ℂ, (A ⊗ₖ B).mulVec (W.mulVec v) = 0 ↔
        ∀ x, hA.eigenvalues x.1 ≠ 0 → hB.eigenvalues x.2 ≠ 0 → v x = 0) ∧
      ∃ (U : Matrix α α ℂ) (V : Matrix β β ℂ), Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ W = U ⊗ₖ V := by
  let U : Matrix α α ℂ := hA.eigenvectorUnitary
  let V : Matrix β β ℂ := hB.eigenvectorUnitary
  let W := U ⊗ₖ V
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hV : Vᴴ * V = 1 := Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hW : Wᴴ * W = 1 := by
    dsimp only [W]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU, hV, Matrix.one_kronecker_one]
  have hWW : W * Wᴴ = 1 := mul_eq_one_comm.mp hW
  let a (i : α) : ℂ := hA.eigenvalues i
  let b (j : β) : ℂ := hB.eigenvalues j
  have hSpecA : matrixPullback U A = Matrix.diagonal a := by
    change Uᴴ * A * U = _
    conv_lhs => rw [hA.spectral_theorem]
    change Uᴴ * (U * Matrix.diagonal a * Uᴴ) * U = _
    calc
      _ = (Uᴴ * U) * Matrix.diagonal a * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = _ := by simp only [hU, Matrix.one_mul, Matrix.mul_one]
  have hSpecB : matrixPullback V B = Matrix.diagonal b := by
    change Vᴴ * B * V = _
    conv_lhs => rw [hB.spectral_theorem]
    change Vᴴ * (V * Matrix.diagonal b * Vᴴ) * V = _
    calc
      _ = (Vᴴ * V) * Matrix.diagonal b * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
      _ = _ := by simp only [hV, Matrix.one_mul, Matrix.mul_one]
  let D := Matrix.diagonal (fun x : α × β => a x.1 * b x.2)
  have hDiag : matrixPullback W (A ⊗ₖ B) = D := by
    dsimp only [W, D]
    rw [matrixPullback_kronecker, hSpecA, hSpecB, diagonal_kronecker_eq]
  have hAux : (A ⊗ₖ B) * W = W * D := by
    rw [← hDiag]
    change _ = W * (Wᴴ * (A ⊗ₖ B) * W)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hWW, Matrix.one_mul]
  refine ⟨W, hW, hWW, fun v => ?_, U, V, hU, hV, rfl⟩
  rw [Matrix.mulVec_mulVec, hAux, ← Matrix.mulVec_mulVec]
  have hZero : W.mulVec (D.mulVec v) = 0 ↔ D.mulVec v = 0 := by
    constructor
    · intro h
      have h' := congrArg (Matrix.mulVec Wᴴ) h
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_zero, hW, Matrix.one_mulVec] at h'
    · intro h
      rw [h, Matrix.mulVec_zero]
  rw [hZero]
  constructor
  · intro h x hxa hxb
    have hv := congrFun h x
    change (D.mulVec v) x = 0 at hv
    dsimp only [D] at hv
    rw [Matrix.mulVec_diagonal] at hv
    exact (mul_eq_zero.mp hv).resolve_left (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr hxa) (Complex.ofReal_ne_zero.mpr hxb))
  · intro h
    funext x
    change (D.mulVec v) x = 0
    dsimp only [D]
    rw [Matrix.mulVec_diagonal]
    by_cases hxa : hA.eigenvalues x.1 = 0
    · simp [a, hxa]
    by_cases hxb : hB.eigenvalues x.2 = 0
    · simp [b, hxb]
    · rw [h x hxa hxb, mul_zero]

end

end QMA1D

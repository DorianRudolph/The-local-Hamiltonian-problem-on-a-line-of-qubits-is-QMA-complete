import QMA1D.SiteBoundary
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Matrix.PosDef

/-! Spectral separation as an operator inequality above an isometrically encoded ground space. -/

namespace QMA1D

open Matrix
open scoped ComplexOrder

noncomputable section

/-- An isometry into the lowest eigenspace with the full multiplicity
gives the projector in the lower gap bound. -/
theorem encodedGroundGap {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (W : Matrix ι κ ℂ) {a g : ℝ} (hg : 0 ≤ g)
    (hSpec : ∀ i, hA.eigenvalues i = a ∨ a + g ≤ hA.eigenvalues i)
    (hCount : (Finset.univ.filter fun i => hA.eigenvalues i = a).card = Fintype.card κ)
    (hW : Wᴴ * W = 1) (hAW : A * W = (a : ℂ) • W) :
    (A - (a : ℂ) • 1 - (g : ℂ) • (1 - W * Wᴴ)).PosSemidef := by
  classical
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  have hUl : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hUr : U * Uᴴ = 1 := mul_eq_one_comm.mp hUl
  let D : Matrix ι ι ℂ := Matrix.diagonal fun i => (hA.eigenvalues i : ℂ)
  have hD : Uᴴ * A * U = D := by
    have h := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    exact h
  let C := Uᴴ * W
  have hC : Cᴴ * C = 1 := by
    simp only [C, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [← Matrix.mul_assoc, Matrix.mul_assoc Wᴴ, hUr, Matrix.mul_one, hW]
  have hDC : D * C = (a : ℂ) • C := by
    calc
      _ = Uᴴ * A * (U * Uᴴ) * W := by
        rw [← hD]
        simp only [C, Matrix.mul_assoc]
      _ = _ := by
        rw [hUr, Matrix.mul_one, Matrix.mul_assoc, hAW, Matrix.mul_smul]
  let R : Matrix ι ι ℂ := Matrix.diagonal fun i => if hA.eigenvalues i = a then 1 else 0
  have hRC : R * C = C := by
    ext i j
    dsimp only [R]
    rw [Matrix.diagonal_mul]
    by_cases hi : hA.eigenvalues i = a
    · simp [hi]
    · have hEntry := congrArg (fun M : Matrix ι κ ℂ => M i j) hDC
      dsimp only [D] at hEntry
      rw [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul] at hEntry
      have hDiff : ((hA.eigenvalues i : ℂ) - (a : ℂ)) ≠ 0 := by
        exact_mod_cast sub_ne_zero.mpr hi
      have hZero : C i j = 0 := (mul_eq_zero.mp (show _ * C i j = 0 by rw [sub_mul, hEntry, sub_self])).resolve_left hDiff
      simp [hi, hZero]
  let Q := C * Cᴴ
  have hQsq : Q * Q = Q := by
    dsimp only [Q]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Cᴴ, hC, Matrix.one_mul]
  have hQH : Qᴴ = Q := by simp [Q, Matrix.conjTranspose_mul]
  have hRsq : R * R = R := by
    dsimp only [R]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : hA.eigenvalues i = a <;> simp [hi]
  have hRH : Rᴴ = R := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : hA.eigenvalues i = a <;> simp [R, Matrix.conjTranspose_apply, hi]
    · simp [R, Matrix.conjTranspose_apply, Matrix.diagonal_apply, hij, Ne.symm hij]
  have hRQ : R * Q = Q := by
    dsimp only [Q]
    rw [← Matrix.mul_assoc, hRC]
  have hQR : Q * R = Q := by
    simpa only [Matrix.conjTranspose_mul, hQH, hRH] using congrArg Matrix.conjTranspose hRQ
  have hPos : (R - Q).PosSemidef := by
    have hProd : (R - Q)ᴴ * (R - Q) = R - Q := by
      rw [Matrix.conjTranspose_sub, hRH, hQH, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        hRsq, hRQ, hQR, hQsq, sub_self, sub_zero]
    rw [← hProd]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hRT : R.trace = (Fintype.card κ : ℂ) := by
    dsimp only [R]
    rw [Matrix.trace_diagonal, ← Finset.sum_filter]
    simp [hCount]
  have hQT : Q.trace = (Fintype.card κ : ℂ) := by
    dsimp only [Q]
    rw [Matrix.trace_mul_comm, hC, Matrix.trace_one]
  have hRQeq : R = Q := sub_eq_zero.mp (hPos.trace_eq_zero_iff.mp (by rw [Matrix.trace_sub, hRT, hQT, sub_self]))
  let S := A - (a : ℂ) • 1 - (g : ℂ) • (1 - W * Wᴴ)
  have hPullOne : matrixPullback U 1 = 1 := by
    change Uᴴ * 1 * U = 1
    rw [Matrix.mul_one, hUl]
  have hPullProj : matrixPullback U (W * Wᴴ) = Q := by
    simp only [matrixPullback, LinearMap.coe_mk, AddHom.coe_mk, Q, C, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hS : matrixPullback U S = D - (a : ℂ) • 1 - (g : ℂ) • (1 - R) := by
    simp only [S, map_sub, map_smul, hPullOne, hPullProj, ← hRQeq]
    rw [show matrixPullback U A = D from hD]
  have hDgap : (D - (a : ℂ) • 1 - (g : ℂ) • (1 - R)).PosSemidef := by
    let d (i : ι) := hA.eigenvalues i - a - if hA.eigenvalues i = a then 0 else g
    have hd (i : ι) : 0 ≤ d i := by
      by_cases hi : hA.eigenvalues i = a
      · simp [d, hi]
      · have hb := (hSpec i).resolve_left hi
        simp only [d, hi, ite_false]
        linarith
    have he : D - (a : ℂ) • 1 - (g : ℂ) • (1 - R) = Matrix.diagonal (fun i => (d i : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst j
        by_cases hi : hA.eigenvalues i = a <;>
          simp [D, R, d, Matrix.one_apply, Matrix.diagonal_apply, hi, smul_eq_mul, Complex.ofReal_sub]
      · simp [D, R, d, Matrix.one_apply, Matrix.diagonal_apply, hij]
    rw [he]
    exact Matrix.PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr (hd i))
  have hY : (matrixPullback U S).PosSemidef := hS ▸ hDgap
  have hBack : U * matrixPullback U S * Uᴴ = S := by
    change U * (Uᴴ * S * U) * Uᴴ = S
    rw [← Matrix.mul_assoc U, ← Matrix.mul_assoc U, hUr, Matrix.one_mul,
      Matrix.mul_assoc, hUr, Matrix.mul_one]
  change S.PosSemidef
  rw [← hBack]
  exact hY.mul_mul_conjTranspose_same U

end
end QMA1D

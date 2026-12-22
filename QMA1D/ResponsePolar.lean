import QMA1D.MatrixOperatorNorm
import Mathlib.Analysis.Matrix.Spectrum

/-! Spectral polar normalization of a nearly isometric encoding. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

set_option maxHeartbeats 800000

private theorem response_inv_sqrt_sub_one {a : ℝ} (ha : 1 / 2 ≤ a) :
    |(Real.sqrt a)⁻¹ - 1| ≤ 2 * |a - 1| := by
  let r := Real.sqrt a
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = a := Real.sq_sqrt (by linarith)
  have hr : 1 / 2 ≤ r := by
    by_contra! h
    nlinarith [mul_nonneg hr0 (show 0 ≤ 1 / 2 - r by linarith)]
  have hFactor : (r⁻¹ - 1) * (r * (r + 1)) = 1 - a := by
    have hr' : r ≠ 0 := by linarith
    field_simp
    nlinarith
  have hlower : 1 / 2 ≤ r * (r + 1) := by nlinarith
  have hAbs : |r⁻¹ - 1| * (r * (r + 1)) = |a - 1| := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ r * (r + 1)), ← abs_mul, hFactor, abs_sub_comm]
  change |r⁻¹ - 1| ≤ 2 * |a - 1|
  nlinarith [mul_le_mul_of_nonneg_left hlower (abs_nonneg (r⁻¹ - 1))]

private theorem response_unitary_sandwich_bound {n : Type*} [Fintype n] [DecidableEq n]
    (U A : Matrix n n ℂ) (hU : ‖U‖ ≤ 1) :
    ‖U * A * Uᴴ‖ ≤ ‖A‖ := by
  calc
    _ ≤ ‖U * A‖ * ‖Uᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖U * A‖ := mul_le_of_le_one_right (norm_nonneg _) (by rwa [Matrix.l2_opNorm_conjTranspose])
    _ ≤ ‖U‖ * ‖A‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) hU

/-- Polar normalization of V preserves its column space and changes it by at most
four times its Gram defect when that defect is at most one half. -/
theorem response_polar_normalize {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n]
    (V : Matrix m n ℂ) (hV : ‖Vᴴ * V - 1‖ ≤ 1 / 2) :
    ∃ S : Matrix n n ℂ, (V * S)ᴴ * (V * S) = 1 ∧
      ‖V * S - V‖ ≤ 4 * ‖Vᴴ * V - 1‖ := by
  let G := Vᴴ * V
  let t := ‖G - 1‖
  have hG : G.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self V
  let U : Matrix n n ℂ := hG.eigenvectorUnitary
  have hl : Uᴴ * U = 1 := Unitary.coe_star_mul_self hG.eigenvectorUnitary
  have hr : U * Uᴴ = 1 := mul_eq_one_comm.mp hl
  have hUn : ‖U‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self U
    rw [hl, norm_one] at h
    nlinarith [norm_nonneg U]
  let d : n → ℝ := hG.eigenvalues
  let D := Matrix.diagonal fun j => (d j : ℂ)
  have hD : Uᴴ * G * U = D := by
    have h := hG.conjStarAlgAut_star_eigenvectorUnitary
    rwa [Unitary.conjStarAlgAut_star_apply] at h
  have hD1 : D - 1 = Uᴴ * (G - 1) * U := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hD, hl]
  have hDn : ‖D - 1‖ ≤ t := by
    rw [hD1]
    have h := response_unitary_sandwich_bound Uᴴ (G - 1) (by rwa [Matrix.l2_opNorm_conjTranspose])
    rwa [Matrix.conjTranspose_conjTranspose] at h
  have hEntry (j : n) : |d j - 1| ≤ t := by
    have h := matrix_entry_norm_le_operatorNorm (D - 1) j j
    rw [operatorNorm_eq_l2, Matrix.sub_apply, Matrix.one_apply_eq] at h
    dsimp only [D] at h
    rw [Matrix.diagonal_apply_eq,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
    exact h.trans hDn
  have hLow (j : n) : 1 / 2 ≤ d j := by
    have hh := (abs_le.mp (hEntry j)).1
    change t ≤ 1 / 2 at hV
    linarith
  let f (j : n) : ℝ := (Real.sqrt (d j))⁻¹
  let F : Matrix n n ℂ := Matrix.diagonal (fun j => (f j : ℂ))
  have hF : Fᴴ = F := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [F, Matrix.conjTranspose_apply]
    · simp [F, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ h,
        Matrix.diagonal_apply_ne _ (Ne.symm h)]
  have hFDF : F * D * F = 1 := by
    dsimp only [F, D]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext j
    have hpos : 0 < Real.sqrt (d j) := Real.sqrt_pos.2 (by linarith [hLow j])
    simp only [f, ← Complex.ofReal_mul, ← Complex.ofReal_one]
    congr 1
    field_simp
    nlinarith [Real.sq_sqrt (show 0 ≤ d j by linarith [hLow j])]
  let S := U * F * Uᴴ
  have hS : Sᴴ = S := by
    simp only [S, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hF, Matrix.mul_assoc]
  have hNS : ‖S - 1‖ ≤ 2 * t := by
    have he : S - 1 = U * (F - 1) * Uᴴ := by
      dsimp only [S]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hr]
    rw [he]
    refine (response_unitary_sandwich_bound U (F - 1) hUn).trans ?_
    have hDiag : F - 1 = Matrix.diagonal fun j => (f j : ℂ) - 1 := by
      rw [← Matrix.diagonal_sub, Matrix.diagonal_one]
    rw [hDiag, ← operatorNorm_eq_l2]
    apply operatorNorm_diagonal_le _ (by positivity)
    intro j
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (response_inv_sqrt_sub_one (hLow j)).trans (mul_le_mul_of_nonneg_left (hEntry j) (by norm_num))
  have hNV : ‖V‖ ≤ 2 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self V
    have hh : ‖G‖ ≤ t + 1 := by
      have hh := norm_add_le (G - 1) 1
      rwa [sub_add_cancel, norm_one] at hh
    change t ≤ 1 / 2 at hV
    change ‖G‖ = ‖V‖ * ‖V‖ at h
    nlinarith [norm_nonneg V]
  refine ⟨S, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, hS, Matrix.mul_assoc S, ← Matrix.mul_assoc Vᴴ]
    change S * (G * S) = 1
    calc
      _ = U * (F * (Uᴴ * G * U) * F) * Uᴴ := by simp only [S, Matrix.mul_assoc]
      _ = 1 := by rw [hD, hFDF, Matrix.mul_one, hr]
  · have hDiff : V * S - V = V * (S - 1) := by rw [Matrix.mul_sub, Matrix.mul_one]
    rw [hDiff]
    calc
      _ ≤ ‖V‖ * ‖S - 1‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 2 * (2 * t) := mul_le_mul hNV hNS (norm_nonneg _) (by norm_num)
      _ = _ := by change 2 * (2 * t) = 4 * t; ring

end
end QMA1D

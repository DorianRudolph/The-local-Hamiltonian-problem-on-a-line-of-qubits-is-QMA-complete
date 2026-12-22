import QMA1D.GramInverseSquareRoot
import Mathlib.Tactic.NoncommRing

/-! Stability of the inverse-square-root iteration when the Gram entries are approximated. -/

namespace QMA1D

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

set_option maxHeartbeats 1300000

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private theorem newtonCubic_mul_bound (G G' Y Y' : Matrix ι ι ℂ)
    (hG : ‖G‖ ≤ 2) (hG' : ‖G'‖ ≤ 2) (hY : ‖Y‖ ≤ 2) (hY' : ‖Y'‖ ≤ 2) :
    ‖Y*G*Y^2 - Y'*G'*(Y')^2‖ ≤ 24*‖Y-Y'‖ + 8*‖G-G'‖ := by
  have hSq : ‖Y^2-(Y')^2‖ ≤ 4*‖Y-Y'‖ := by
    rw [show Y^2-(Y')^2 = (Y-Y')*Y + Y'*(Y-Y') by noncomm_ring]
    refine (norm_add_le _ _).trans ((add_le_add (Matrix.l2_opNorm_mul _ _)
      (Matrix.l2_opNorm_mul _ _)).trans ?_)
    calc
      _ ≤ ‖Y-Y'‖*2 + 2*‖Y-Y'‖ := by gcongr
      _ = _ := by ring
  have hYP : ‖Y^2‖ ≤ 4 := (norm_pow_le Y 2).trans
    ((pow_le_pow_left₀ (norm_nonneg Y) hY 2).trans_eq (by norm_num))
  have hTerm1 : ‖(Y-Y')*G*Y^2‖ ≤ 8*‖Y-Y'‖ := by
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    calc
      _ ≤ (‖Y-Y'‖*2)*4 := by gcongr; exact (Matrix.l2_opNorm_mul _ _).trans (by gcongr)
      _ = _ := by ring
  have hTerm2 : ‖Y'*(G-G')*Y^2‖ ≤ 8*‖G-G'‖ := by
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    calc
      _ ≤ (2*‖G-G'‖)*4 := by gcongr; exact (Matrix.l2_opNorm_mul _ _).trans (by gcongr)
      _ = _ := by ring
  have hTerm3 : ‖Y'*G'*(Y^2-(Y')^2)‖ ≤ 16*‖Y-Y'‖ := by
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    calc
      _ ≤ (2*2)*(4*‖Y-Y'‖) := by gcongr; exact (Matrix.l2_opNorm_mul _ _).trans (by gcongr)
      _ = _ := by ring
  rw [show Y*G*Y^2-Y'*G'*(Y')^2 =
    ((Y-Y')*G*Y^2+Y'*(G-G')*Y^2)+Y'*G'*(Y^2-(Y')^2) by noncomm_ring]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hTerm1 hTerm2))
    hTerm3).trans_eq (by ring))

private theorem gramNewtonUpdate_stability (G G' Y Y' : Matrix ι ι ℂ)
    (hG : ‖G‖ ≤ 2) (hG' : ‖G'‖ ≤ 2) (hY : ‖Y‖ ≤ 2) (hY' : ‖Y'‖ ≤ 2) :
    ‖((2 : ℂ)⁻¹) • (Y*((3 : ℂ) • 1-G*Y^2)) -
      ((2 : ℂ)⁻¹) • (Y'*((3 : ℂ) • 1-G'*(Y')^2))‖ ≤
      14*‖Y-Y'‖ + 4*‖G-G'‖ := by
  rw [← smul_sub, norm_smul]
  have hC : ‖((2 : ℂ)⁻¹)‖ = 1/2 := by norm_num [norm_inv, Complex.norm_ofNat]
  rw [hC]
  have hId : Y*((3 : ℂ) • 1-G*Y^2)-Y'*((3 : ℂ) • 1-G'*(Y')^2) =
      (3 : ℂ) • (Y-Y') - (Y*G*Y^2-Y'*G'*(Y')^2) := by
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, smul_sub]
    abel
  rw [hId]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)).trans ?_
  rw [norm_smul]
  have hCubic := newtonCubic_mul_bound G G' Y Y' hG hG' hY hY'
  rw [Complex.norm_ofNat]
  linarith [norm_nonneg (Y-Y')]

theorem gramInverseSqrtNewton_input_error (G G' : Matrix ι ι ℂ)
    (hG : G.PosSemidef) (hG' : G'.PosSemidef)
    (hNear : ‖G-1‖ ≤ (1/2 : ℝ)) (hNear' : ‖G'-1‖ ≤ (1/2 : ℝ)) (k : ℕ) :
    ‖gramInverseSqrtNewton G k - gramInverseSqrtNewton G' k‖ ≤ 4*16^k*‖G-G'‖ := by
  have hNorm (A : Matrix ι ι ℂ) (hA : ‖A-1‖ ≤ (1/2 : ℝ)) : ‖A‖ ≤ 2 := by
    have h := norm_add_le (A-1) (1 : Matrix ι ι ℂ)
    rw [sub_add_cancel, norm_one] at h
    linarith
  induction k with
  | zero => simp [gramInverseSqrtNewton, norm_nonneg]
  | succ k ih =>
    rw [gramInverseSqrtNewton, gramInverseSqrtNewton]
    refine (gramNewtonUpdate_stability G G' _ _ (hNorm _ hNear) (hNorm _ hNear')
      (gramInverseSqrtNewton_norm_le_two _ hG hNear k)
      (gramInverseSqrtNewton_norm_le_two _ hG' hNear' k)).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left ih (by norm_num)) (le_refl _)).trans ?_
    rw [pow_succ]
    have hP : (1 : ℝ) ≤ 16^k := one_le_pow₀ (by norm_num)
    nlinarith [mul_nonneg (sub_nonneg.mpr hP) (norm_nonneg (G-G')), norm_nonneg (G-G')]

end
end QMA1D

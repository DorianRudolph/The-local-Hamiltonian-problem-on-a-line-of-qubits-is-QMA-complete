import QMA1D.SiteBasisSolverError
import QMA1D.SiteUniformEffectPrecision

/-! Uniform rational table accuracy for all small nonzero site drives. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

noncomputable section

attribute [local irreducible] siteRationalMoments siteExactMomentBasis Matrix.inv finiteLeastSquaresInverse

/-- The extra moment bits depend on fixed basis bounds only. -/
theorem siteRationalBasisInverse_uniform_error :
    ∃ (C r : ℝ) (μ : ℚ) (stride extra contact : ℕ),
      0<C ∧ 0<r ∧ r≤1 ∧ 0<μ ∧ 0<stride ∧
      ∀ (port : SitePort) (t : ℚ) (ht : ‖(t : ℂ)‖≤r) (p : ℕ),
        let M := siteMomentBasisMatrix (siteRationalMoments port t (p+extra) (siteContactPrecision (p+extra) contact))
        ‖(finiteLeastSquaresInverse M μ (stride*p)).map gaussianRatComplex-(siteExactMomentBasis port t)⁻¹‖≤
          C*(1/2 : ℝ)^p := by
  obtain ⟨Cm,rm,c,hCm,hrm,hrm1,hMom⟩ := siteRationalMoment_uniform_error
  obtain ⟨D,rd,hD,hrd,_,hNorm⟩ := siteExactMomentBasis_norm_uniform
  obtain ⟨B,rb,hB,hrb,_,hInv⟩ := siteExactMomentBasis_inverse_uniform
  obtain ⟨μ,stride,hμ,hStride,hSolve⟩ := finiteLeastSquaresInverse_nearby_uniform (n := 64) hD hB
  let r := min rm (min rd rb)
  let C₀ := 4096*Cm
  let C := 2*B+2*B^2*C₀
  let Q : ℝ := 2*(1+B)*(1+C₀)
  have hC₀ : 0<C₀ := by dsimp only [C₀]; positivity
  have hC : 0<C := by dsimp only [C]; positivity
  have hQ : 0<Q := by dsimp only [Q]; positivity
  obtain ⟨ext,hExt⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hQ) (by norm_num : (1/2 : ℝ)<1)
  refine ⟨C,r,μ,stride,ext,c,hC,lt_min hrm (lt_min hrd hrb),(min_le_left _ _).trans hrm1,hμ,hStride,?_⟩
  intro port t ht p M
  let A := siteExactMomentBasis port (t : ℂ)
  have htd : ‖(t : ℂ)‖≤rd := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htb : ‖(t : ℂ)‖≤rb := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
  have htm : ‖(t : ℂ)‖≤rm := ht.trans (min_le_left _ _)
  obtain ⟨hUnit,hBN⟩ := hInv port (t : ℂ) htb
  have hDN := hNorm port (t : ℂ) htd
  have hNear : ‖M.map gaussianRatComplex-A‖≤C₀*(1/2 : ℝ)^(p+ext) := by
    unfold A siteExactMomentBasis
    have h := siteMomentBasis_map_error
      (siteRationalMoments port t (p+ext) (siteContactPrecision (p+ext) c))
      (port.scaledEffect (t : ℂ)) (mul_nonneg hCm.le (pow_nonneg (by norm_num) _)) (hMom port t htm (p+ext))
    exact h.trans_eq (by unfold C₀; ring)
  have hPow (q : ℕ) : (1/2 : ℝ)^q≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hH : Q*(1/2 : ℝ)^ext≤1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hQ).mp hExt.le
  have hE : C₀*(1/2 : ℝ)^ext≤1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by norm_num) _)) hH
    dsimp only [Q]
    nlinarith only [hB,hC₀,mul_nonneg hB.le hC₀.le]
  have hEB : B*C₀*(1/2 : ℝ)^ext≤1/2 := by
    have hQ' : 2*(B*C₀)≤Q := by
      dsimp only [Q]
      nlinarith only [hB,hC₀]
    have h' := (mul_le_mul_of_nonneg_right hQ' (pow_nonneg (by norm_num) _)).trans hH
    linarith only [h']
  have hNear' : ‖M.map gaussianRatComplex-A‖≤C₀*(1/2 : ℝ)^ext := by
    refine hNear.trans ?_
    rw [pow_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC₀.le (hPow p)) (pow_nonneg (by norm_num) _)
  have hPre := hSolve A M p hUnit hDN hBN (hNear'.trans hE)
    ((mul_le_mul_of_nonneg_left hNear' hB.le).trans (by rwa [mul_assoc] at hEB))
  refine hPre.trans ?_
  have hNear'' : ‖M.map gaussianRatComplex-A‖≤C₀*(1/2 : ℝ)^p := by
    refine hNear.trans ?_
    rw [pow_add,← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) (hPow ext)
  exact (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hNear'' (by positivity))).trans_eq (by unfold C; ring)

end
end QMA1D

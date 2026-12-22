import QMA1D.MatrixOperatorNorm
import QMA1D.SiteProductGap

/-! A positive operator lower bound controls the response resolvent. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

/-- A positive scalar lower bound gives a lower bound on every output vector norm. -/
theorem response_mulVec_lower_of_gap {ι : Type*} [Fintype ι]
    (D : Matrix ι ι ℂ) [DecidableEq ι] {g : ℝ}
    (hD : (D - (g : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef) (v : ι → ℂ) :
    g * Real.sqrt (vecNormSq v) ≤ Real.sqrt (vecNormSq (D *ᵥ v)) := by
  have hh := matLe_of_posSemidef_sub hD v
  have hOne : rayleigh (1 : Matrix ι ι ℂ) v = vecNormSq v := by
    simp only [rayleigh, Matrix.one_mulVec, vecNormSq]
  rw [rayleigh_real_smul, hOne] at hh
  have hc : g * vecNormSq v ≤ Real.sqrt (vecNormSq v) * Real.sqrt (vecNormSq (D *ᵥ v)) :=
    hh.trans ((le_abs_self _).trans (cauchy_schwarz_innerVec_re _ _))
  by_cases hv : Real.sqrt (vecNormSq v) = 0
  · rw [hv, mul_zero]; exact Real.sqrt_nonneg _
  · have hs : 0 < Real.sqrt (vecNormSq v) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hv)
    apply le_of_mul_le_mul_right _ hs
    calc
      _ = g * vecNormSq v := by rw [mul_assoc, ← pow_two, Real.sq_sqrt (vecNormSq_nonneg v)]
      _ ≤ _ := hc
      _ = _ := mul_comm _ _

/-- The gap hypothesis guarantees invertibility and bounds the Euclidean operator norm of the
nonsingular inverse. -/
theorem response_inverse_bound_of_gap {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (D : Matrix ι ι ℂ) {g : ℝ} (hg : 0 < g)
    (hD : (D - (g : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef) :
    IsUnit D ∧ ‖D⁻¹‖ ≤ g⁻¹ := by
  have hLower := response_mulVec_lower_of_gap D hD
  have hInjective : Function.Injective D.mulVec := by
    intro x y he
    have hh := hLower (x - y)
    rw [Matrix.mulVec_sub, he, sub_self] at hh
    have hzero : (vecNormSq (0 : ι → ℂ)) = 0 := by simp [vecNormSq, innerVec]
    rw [hzero, Real.sqrt_zero] at hh
    have hz : Real.sqrt (vecNormSq (x - y)) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hh hg) (Real.sqrt_nonneg _)
    have hsq := Real.sq_sqrt (vecNormSq_nonneg (x - y))
    rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hsq
    exact sub_eq_zero.mp (vecNormSq_eq_zero hsq.symm)
  have hUnit : IsUnit D := Matrix.mulVec_injective_iff_isUnit.mp hInjective
  refine ⟨hUnit, ?_⟩
  rw [← operatorNorm_eq_l2]
  apply opNorm_le_of_unit_bound
  intro v hv
  have hh := hLower (D⁻¹ *ᵥ v)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det D).1 hUnit),
    Matrix.one_mulVec, hv, Real.sqrt_one] at hh
  have hh' : Real.sqrt (vecNormSq (D⁻¹ *ᵥ v)) ≤ g⁻¹ * 1 :=
    (le_inv_mul_iff₀ hg).2 (by simpa only [mul_comm] using hh)
  simpa only [mul_one] using hh'

end
end QMA1D

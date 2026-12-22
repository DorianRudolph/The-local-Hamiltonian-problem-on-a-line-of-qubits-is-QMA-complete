import QMA1D.FixedExchange

/-! A positive eigenvector of the one-excitation core block at its lowest root. -/

namespace QMA1D

open Matrix

noncomputable section

/-- Set the middle coordinate to one before normalizing the core eigenvector. -/
def coreExcitationVector (x : ℝ) : Fin 3 → ℝ :=
  ![2 / (-x - 2 * Real.sqrt 3), 1, 2 / (2 * Real.sqrt 3 - x)]

private theorem coreExcitation_denominators {x : ℝ} (hx : x < -4) :
    0 < -x - 2 * Real.sqrt 3 ∧ 0 < 2 * Real.sqrt 3 - x := by
  have h₀ : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have h₂ : Real.sqrt 3 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  exact ⟨by linarith, by linarith⟩

theorem coreExcitationVector_pos {x : ℝ} (hx : x < -4) (q : Fin 3) :
    0 < coreExcitationVector x q := by
  obtain ⟨hl, hr⟩ := coreExcitation_denominators hx
  fin_cases q
  · exact div_pos (by norm_num) hl
  · exact zero_lt_one
  · exact div_pos (by norm_num) hr

/-- The first and third rows fix the endpoints, and the middle row is the cubic equation. -/
theorem rotatedCoreBlock_mulVec_excitation {x : ℝ} (hx : x < -4) (hp : coreCubic x = 0) :
    rotatedCoreBlock.mulVec (coreExcitationVector x) = x • coreExcitationVector x := by
  obtain ⟨hl, hr⟩ := coreExcitation_denominators hx
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold coreCubic at hp
  ext q
  fin_cases q <;> norm_num [rotatedCoreBlock, coreExcitationVector, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
  · field_simp [hl.ne']
    ring
  · field_simp [hl.ne', hr.ne']
    linear_combination -hp + (4 * x - 8) * hs
  · field_simp [hr.ne']
    ring

end
end QMA1D

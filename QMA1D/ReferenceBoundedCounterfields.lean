import QMA1D.ReferenceCoreCounterfields
import QMA1D.ResponseFieldBounds

/-! Uniform bounds for compensating core fields, obtained from three fixed synthesis vectors. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

theorem response_core_pauli_coordinate_bound (M : Matrix (Fin 2) (Fin 2) ℂ) (a : PauliAxis) :
    |(corePauliCoordinate a M).re| ≤ ‖M‖ := by
  let T := pauliMat a * M
  have hT : ‖T‖ ≤ ‖M‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (responsePauli_norm_le_one a))
  have hEntry (i : Fin 2) : ‖T i i‖ ≤ ‖T‖ :=
    (matrix_entry_norm_le_operatorNorm T i i).trans_eq (operatorNorm_eq_l2 T)
  have hTrace : ‖T.trace‖ ≤ 2 * ‖T‖ := by
    calc
      _ ≤ ∑ i : Fin 2, ‖T i i‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin 2, ‖T‖ := Finset.sum_le_sum (fun i _ => hEntry i)
      _ = _ := by simp [Fin.sum_univ_two, two_mul]
  calc
    _ ≤ ‖corePauliCoordinate a M‖ := Complex.abs_re_le_norm _
    _ = ‖T.trace‖ / 2 := by
      change ‖T.trace / (2 : ℂ)‖ = _
      rw [norm_div]
      norm_num
    _ ≤ ‖M‖ := by linarith

/-- All Hermitian logical fields admit physical controls whose coefficients obey one fixed
operator-norm bound, independent of the number of cores. -/
theorem referenceCalibratedCore_synthesize_bounded :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : Matrix (Fin 2) (Fin 2) ℂ), M.IsHermitian →
      ∃ (f : PauliAxis → ℝ) (ν : ℝ),
        (∀ a, |f a| ≤ C * ‖M‖) ∧
        matrixPullback referenceCalibratedCore (∑ a, (f a : ℂ) • referenceCoreControl a) =
          M + (ν : ℂ) • 1 := by
  choose g θ hg using fun a => referenceCalibratedCore_synthesize (pauliMat_isHermitian a)
  let C : ℝ := 1 + ∑ a : PauliAxis, ∑ b : PauliAxis, |g a b|
  have hRow (b : PauliAxis) : (∑ a : PauliAxis, |g a b|) ≤ C := by
    have h : (∑ a : PauliAxis, |g a b|) ≤ ∑ a : PauliAxis, ∑ b : PauliAxis, |g a b| :=
      Finset.sum_le_sum fun a _ => Finset.single_le_sum (fun b _ => abs_nonneg (g a b)) (Finset.mem_univ b)
    dsimp only [C]
    linarith
  refine ⟨C, by dsimp [C]; positivity, fun M hM => ?_⟩
  let x (a : PauliAxis) := (corePauliCoordinate a M).re
  let t := (M.trace / 2).re
  let f (b : PauliAxis) := ∑ a : PauliAxis, x a * g a b
  let Θ : ℝ := ∑ a, x a * θ a
  refine ⟨f, Θ - t, fun b => ?_, ?_⟩
  · calc
      |f b| ≤ ∑ a : PauliAxis, |x a * g a b| := by
        simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.univ : Finset PauliAxis) (fun a => x a * g a b)
      _ ≤ ∑ a : PauliAxis, ‖M‖ * |g a b| := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (response_core_pauli_coordinate_bound M a) (abs_nonneg _)
      _ = ‖M‖ * ∑ a : PauliAxis, |g a b| := (Finset.mul_sum _ _ _).symm
      _ ≤ C * ‖M‖ := by rw [mul_comm C]; exact mul_le_mul_of_nonneg_left (hRow b) (norm_nonneg _)
  · have hField :
        (∑ b : PauliAxis, (f b : ℂ) • referenceCoreControl b) =
          ∑ a : PauliAxis, (x a : ℂ) • (∑ b : PauliAxis, (g a b : ℂ) • referenceCoreControl b) := by
      simp only [f, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul, Finset.smul_sum, smul_smul]
      exact Finset.sum_comm
    have hTrace : (t : ℂ) = M.trace / 2 := by
      apply response_real_coordinate
      rw [star_div₀, response_trace_coordinate_real hM, star_ofNat]
    have hExpansion :
        (t : ℂ) • 1 + ∑ a : PauliAxis, (x a : ℂ) • pauliMat a = M := by
      simpa only [hTrace, x, response_core_pauli_real hM] using response_core_pauli_decomposition M
    calc
      _ = (Θ : ℂ) • 1 + ∑ a : PauliAxis, (x a : ℂ) • pauliMat a := by
        rw [hField]
        simp only [map_sum, map_smul, hg, smul_add, smul_smul, Finset.sum_add_distrib,
          Θ, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul, add_comm]
      _ = ((t : ℂ) • 1 + ∑ a : PauliAxis, (x a : ℂ) • pauliMat a) + ((Θ - t : ℝ) : ℂ) • 1 := by
        push_cast
        module
      _ = _ := by rw [hExpansion]

end

end QMA1D

import QMA1D.ResponseChartData
import QMA1D.ResponseChartTheory
import Mathlib.Algebra.BigOperators.Field

/-! The paper's certified nine-dimensional chart, with the physical form enclosure exposed. -/

namespace QMA1D

open Matrix

set_option exponentiation.threshold 1024

noncomputable section

def responseChartCenter (j : Fin 12) : ℝ := (responseCenterNumerator j : ℝ) / 2 ^ 24

def responseChartRounded (a : Fin 9) : Matrix (Fin 12) (Fin 12) ℝ :=
  fun j k => (responseFormNumerator a j k : ℝ) / 2 ^ 382

def responseChartInverse : Matrix (Fin 9) (Fin 9) ℝ :=
  fun i a => (responseInverseNumerator i a : ℝ) / 2 ^ 64

def responseChartRadius : ℝ := 1 / 2 ^ 20

def responseChartTargetScale : ℝ := 1 / 2 ^ 90

def responseChartError : ℝ := 1 / 2 ^ 84

private theorem abs_cast_div {z : ℤ} {D : ℝ} (hD : 0 < D) :
    |(z : ℝ) / D| = ((abs z : ℤ) : ℝ) / D := by
  rw [abs_div, abs_of_pos hD, Int.cast_abs]

private theorem response_sum_abs_scaled_le {ι : Type*} [Fintype ι]
    (v : ι → ℤ) {D : ℝ} (hD : 0 < D) {n : ℤ} (h : (∑ i, abs (v i)) ≤ n) :
    (∑ i, |(v i : ℝ) / D|) ≤ (n : ℝ) / D := by
  simp only [abs_cast_div hD, ← Finset.sum_div, ← Int.cast_sum]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) hD.le

theorem responseChart_center_l1 : responseL1 responseChartCenter ≤ 7 / 4 := by
  unfold responseL1 responseChartCenter
  calc
    _ ≤ (((7 : ℤ) * 2 ^ 22 : ℤ) : ℝ) / 2 ^ 24 :=
      response_sum_abs_scaled_le _ (by norm_num) responseCenterNumerator_l1_bound
    _ = _ := by norm_num

theorem responseChart_center_norm : ‖responseChartCenter‖ ≤ 3 / 4 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)).2
  intro j
  rw [Real.norm_eq_abs, responseChartCenter, abs_cast_div (by norm_num)]
  calc
    _ ≤ (((3 : ℤ) * 2 ^ 22 : ℤ) : ℝ) / 2 ^ 24 :=
      div_le_div_of_nonneg_right (by exact_mod_cast responseCenterNumerator_component_bound j) (by norm_num)
    _ = _ := by norm_num

private theorem responseChart_inverse_rows (i : Fin 9) :
    (∑ a, |responseChartInverse i a|) ≤ (2 : ℝ) ^ 52 := by
  unfold responseChartInverse
  calc
    _ ≤ (((2 : ℤ) ^ 116 : ℤ) : ℝ) / 2 ^ 64 :=
      response_sum_abs_scaled_le _ (by norm_num) (responseInverseNumerator_bound i)
    _ = _ := by norm_num

private theorem responseChart_mix_eq (i : Fin 9) (j k : Fin 12) :
    responseMix responseChartInverse responseChartRounded i j k =
      (responseMixedNumerator i j k : ℝ) / 2 ^ 446 := by
  simp only [responseMix, responseChartInverse, responseChartRounded, responseMixedNumerator_sum,
    div_mul_div_comm, ← Finset.sum_div, ← Int.cast_mul, ← Int.cast_sum, ← pow_add]

private theorem responseChart_mixed_rows (i : Fin 9) :
    (∑ j : Fin 9, ∑ k : Fin 9,
      |responseMix responseChartInverse responseChartRounded i (responseFree j) (responseFree k)|) ≤ 11000 := by
  simp only [responseChart_mix_eq, abs_cast_div (by norm_num : (0 : ℝ) < 2 ^ 446),
    ← Finset.sum_div, ← Int.cast_sum]
  have h : ((∑ j : Fin 9, ∑ k : Fin 9, abs (responseMixedNumerator i (responseFree j) (responseFree k)) : ℤ) : ℝ) ≤
      (((11000 : ℤ) * 2 ^ 446 : ℤ) : ℝ) := Int.cast_le.mpr (responseMixedNumerator_bound i)
  calc
    _ ≤ (((11000 : ℤ) * 2 ^ 446 : ℤ) : ℝ) / 2 ^ 446 :=
      div_le_div_of_nonneg_right h (by norm_num)
    _ = _ := by norm_num

private theorem responseChart_mixed_center_eq (i : Fin 9) :
    responseQuadratic (responseMix responseChartInverse responseChartRounded) responseChartCenter i =
      (responseMixedCenterNumerator i : ℝ) / 2 ^ 494 := by
  simp only [responseQuadratic, responseChart_mix_eq, responseChartCenter, responseMixedCenterNumerator,
    div_mul_div_comm, ← Finset.sum_div, ← Int.cast_mul, ← Int.cast_sum, ← pow_add]

private theorem responseChart_mixed_center_bound :
    ‖responseQuadratic (responseMix responseChartInverse responseChartRounded) responseChartCenter‖ ≤
      3 / 2 ^ 26 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2 ^ 26)).2
  intro i
  rw [Real.norm_eq_abs, responseChart_mixed_center_eq, abs_cast_div (by norm_num)]
  calc
    _ ≤ (((3 : ℤ) * 2 ^ 468 : ℤ) : ℝ) / 2 ^ 494 :=
      div_le_div_of_nonneg_right (by exact_mod_cast responseMixedCenterNumerator_bound i) (by norm_num)
    _ = _ := by norm_num

private theorem responseChart_defect_eq (i j : Fin 9) :
    (1 - responseJacobian responseFree (responseMix responseChartInverse responseChartRounded)
      responseChartCenter) i j = (responseDefectNumerator i j : ℝ) / 2 ^ 470 := by
  have hj :
      responseJacobian responseFree (responseMix responseChartInverse responseChartRounded)
        responseChartCenter i j =
      ((2 * ∑ k, responseMixedNumerator i (responseFree j) k * responseCenterNumerator k : ℤ) : ℝ) /
        2 ^ 470 := by
    simp only [responseJacobian, responseChart_mix_eq, responseChartCenter, div_mul_div_comm,
      ← Finset.sum_div, ← Int.cast_mul, ← Int.cast_sum, ← pow_add]
    norm_num [mul_div_assoc]
  have hone : (1 : Matrix (Fin 9) (Fin 9) ℝ) i j = (if i = j then 2 ^ 470 else 0) / 2 ^ 470 := by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [Matrix.sub_apply, hj, hone, ← sub_div]
  by_cases h : i = j <;> norm_num [responseDefectNumerator, h]

private theorem responseChart_defect_rows (i : Fin 9) :
    (∑ j, |(1 - responseJacobian responseFree (responseMix responseChartInverse responseChartRounded)
      responseChartCenter) i j|) ≤ 1 / 2 ^ 40 := by
  simp only [responseChart_defect_eq]
  calc
    _ ≤ (((2 : ℤ) ^ 430 : ℤ) : ℝ) / 2 ^ 470 :=
      response_sum_abs_scaled_le _ (by norm_num) (responseDefectNumerator_bound i)
    _ = _ := by norm_num

/-- The box in the original twelve real coordinates, with three coordinates frozen. -/
def responseChartBox (x : Fin 12 → ℝ) : Prop :=
  ‖x - responseChartCenter‖ ≤ responseChartRadius ∧
    ∀ j ∉ Set.range responseFree, x j = responseChartCenter j

private theorem responseChartBox_lift (y : Fin 9 → ℝ) (hy : ‖y‖ ≤ responseChartRadius) :
    responseChartBox (responseChartCenter + responseInsert responseFree y) := by
  refine ⟨?_, ?_⟩
  · rw [add_sub_cancel_left]
    exact (responseInsert_norm_le _ _).trans hy
  · intro j hj
    simp only [Pi.add_apply, responseInsert_apply_off_image _ _ hj, add_zero]

private theorem responseChartBox_exists_lift (x : Fin 12 → ℝ) (hx : responseChartBox x) :
    ∃ y : Fin 9 → ℝ, ‖y‖ ≤ responseChartRadius ∧ responseChartCenter + responseInsert responseFree y = x := by
  let y : Fin 9 → ℝ := fun j => (x - responseChartCenter) (responseFree j)
  refine ⟨y, ?_, ?_⟩
  · apply (pi_norm_le_iff_of_nonneg (by norm_num [responseChartRadius] : 0 ≤ responseChartRadius)).2
    exact fun j => (norm_le_pi_norm (x - responseChartCenter) (responseFree j)).trans hx.1
  · funext j
    by_cases h : j ∈ Set.range responseFree
    · obtain ⟨k, rfl⟩ := h
      simp only [Pi.add_apply, responseInsert_apply_image, y, Pi.sub_apply]
      ring
    · rw [Pi.add_apply, responseInsert_apply_off_image _ _ h, add_zero, hx.2 _ h]

/-- Every solution in the chart's box has the paper's amplitude bounds, and the frozen second
coordinate remains nonzero. -/
theorem responseChartBox_amplitude (x : Fin 12 → ℝ) (hx : responseChartBox x) :
    responseL1 x < 2 ∧ ‖x‖ < 1 ∧ x 1 ≠ 0 := by
  obtain ⟨y, hy, rfl⟩ := responseChartBox_exists_lift x hx
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ responseL1 responseChartCenter + responseL1 (responseInsert responseFree y) :=
        responseL1_add_le _ _
      _ ≤ 7 / 4 + 9 * responseChartRadius := by
        rw [responseL1_insert]
        refine add_le_add responseChart_center_l1 ((responseL1_le_card_mul_norm y).trans ?_)
        simpa only [Fintype.card_fin, Nat.cast_ofNat] using mul_le_mul_of_nonneg_left hy
          (by norm_num : (0 : ℝ) ≤ 9)
      _ < _ := by norm_num [responseChartRadius]
  · calc
      _ ≤ ‖responseChartCenter‖ + ‖responseInsert responseFree y‖ := norm_add_le _ _
      _ ≤ 3 / 4 + responseChartRadius :=
        add_le_add responseChart_center_norm ((responseInsert_norm_le _ _).trans hy)
      _ < _ := by norm_num [responseChartRadius]
  · have h : (1 : Fin 12) ∉ Set.range responseFree := fun ⟨j, hj⟩ => responseFree_frozen_one j hj
    rw [Pi.add_apply, responseInsert_apply_off_image _ _ h, add_zero]
    norm_num [responseChartCenter, responseCenterNumerator]

/-- The explicit certified chart. Its remaining physical premise is the paper's entrywise
enclosure of the true response forms by the dyadic estimator. -/
theorem certifiedResponseChart (C : Fin 9 → Matrix (Fin 12) (Fin 12) ℝ)
    (hsymm : ∀ i j k, C i j k = C i k j)
    (hEnclosure : ∀ i j k, |C i j k - responseChartRounded i j k| ≤ responseChartError)
    (t : Fin 9 → ℝ) (ht : ‖t‖ ≤ responseChartTargetScale) :
    (∃! x, responseChartBox x ∧ responseQuadratic C x = t) ∧
      ∀ x, responseChartBox x → IsUnit (responseJacobian responseFree C x) := by
  obtain ⟨hUnique, hJac⟩ := responseChart_existsUnique responseFree C responseChartRounded
    responseChartInverse responseChartCenter t
    (r := responseChartRadius) (u := responseChartError) (σ := responseChartTargetScale)
    (M := 2 ^ 52) (L := 7 / 4) (A := 1 / 2 ^ 40) (B := 11000) (D := 3 / 2 ^ 26)
    (by norm_num [responseChartRadius]) (by norm_num [responseChartError])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hsymm hEnclosure responseChart_center_l1 ht responseChart_inverse_rows responseChart_defect_rows
    responseChart_mixed_rows responseChart_mixed_center_bound
    (by norm_num [responseChartRadius, responseChartError])
    (by norm_num [responseChartRadius, responseChartError, responseChartTargetScale])
  obtain ⟨y, ⟨hy, ht'⟩, hUniq⟩ := hUnique
  refine ⟨⟨responseChartCenter + responseInsert responseFree y, ⟨responseChartBox_lift y hy, ht'⟩, ?_⟩, ?_⟩
  · rintro x ⟨hx, hx'⟩
    obtain ⟨z, hz, rfl⟩ := responseChartBox_exists_lift x hx
    rw [hUniq z ⟨hz, hx'⟩]
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := responseChartBox_exists_lift x hx
    exact hJac z hz

end
end QMA1D

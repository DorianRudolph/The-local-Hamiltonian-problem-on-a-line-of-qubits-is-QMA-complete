import QMA1D.ResponseChartAlgebra

/-! Transfer from entrywise coefficient enclosures to a certified quadratic response chart. -/

namespace QMA1D

open Matrix

noncomputable section

private theorem abs_le_abs_add_of_sub_le {x y d : ℝ} (h : |x - y| ≤ d) :
    |x| ≤ |y| + d := by
  calc
    |x| = |y + (x - y)| := by congr 1; ring
    _ ≤ |y| + |x - y| := abs_add_le _ _
    _ ≤ |y| + d := add_le_add (le_refl _) h

private theorem responseMix_entry_error {ι κ : Type*} [Fintype κ]
    (Y : Matrix κ κ ℝ) (C C₀ : κ → Matrix ι ι ℝ) {u M : ℝ}
    (hu : 0 ≤ u) (hY : ∀ i, ∑ a, |Y i a| ≤ M)
    (hC : ∀ a j k, |C a j k - C₀ a j k| ≤ u) (i : κ) (j k : ι) :
    |responseMix Y C i j k - responseMix Y C₀ i j k| ≤ u * M := by
  simp only [responseMix, ← Finset.sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ a, |Y i a * (C a j k - C₀ a j k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ (∑ a, |Y i a|) * u := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun a _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hC a j k) (abs_nonneg _)
    _ ≤ _ := by rw [mul_comm u M]; exact mul_le_mul_of_nonneg_right (hY i) hu

private theorem responseJacobian_entry_error {ι κ : Type*} [Fintype ι]
    (f : κ ↪ ι) (C C₀ : κ → Matrix ι ι ℝ) (x : ι → ℝ) {δ L : ℝ}
    (hδ : 0 ≤ δ) (hL : responseL1 x ≤ L)
    (hC : ∀ i j k, |C i j k - C₀ i j k| ≤ δ) (i j : κ) :
    |responseJacobian f C x i j - responseJacobian f C₀ x i j| ≤ 2 * δ * L := by
  simp only [responseJacobian, ← mul_sub, ← Finset.sum_sub_distrib, ← sub_mul, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 2 * ∑ k, |(C i (f j) k - C₀ i (f j) k) * x k| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ 2 * (δ * responseL1 x) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      unfold responseL1
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hC i (f j) k) (abs_nonneg _)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL hδ) (by norm_num)

private theorem responseQuadratic_norm_error {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C C₀ : κ → Matrix ι ι ℝ) (x : ι → ℝ) {δ L : ℝ}
    (hδ : 0 ≤ δ) (hL : responseL1 x ≤ L)
    (hC : ∀ i j k, |C i j k - C₀ i j k| ≤ δ) :
    ‖responseQuadratic C x - responseQuadratic C₀ x‖ ≤ δ * L ^ 2 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ δ * L ^ 2)).2
  intro i
  simp only [Pi.sub_apply, Real.norm_eq_abs, responseQuadratic, ← Finset.sum_sub_distrib, ← sub_mul]
  calc
    _ ≤ ∑ j, ∑ k, |(C i j k - C₀ i j k) * (x j * x k)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ j, ∑ k, δ * (|x j| * |x k|) := by
      simp only [abs_mul]
      exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_right (hC i j k) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = δ * responseL1 x ^ 2 := by
      simp only [responseL1, pow_two, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (responseL1_nonneg _) hL _) hδ

private theorem responseJacobian_row_on_box {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f : κ ↪ ι) (C : κ → Matrix ι ι ℝ) (c : ι → ℝ) (x : κ → ℝ)
    {r a b : ℝ} (hr : 0 ≤ r) (hx : ‖x‖ ≤ r)
    (hRow : ∀ i, ∑ j, |(1 - responseJacobian f C c) i j| ≤ a)
    (hQuad : ∀ i, ∑ j, ∑ k, |C i (f j) (f k)| ≤ b)
    (i : κ) :
    (∑ j, |(1 - responseJacobian f C (c + responseInsert f x)) i j|) ≤ a + 2 * r * b := by
  have hDiff (j : κ) :
      |responseJacobian f C (c + responseInsert f x) i j - responseJacobian f C c i j| ≤
        2 * r * ∑ k, |C i (f j) (f k)| := by
    rw [responseJacobian_add_insert, add_sub_cancel_left, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ 2 * ∑ k, |C i (f j) (f k) * x k| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
      _ ≤ 2 * (r * ∑ k, |C i (f j) (f k)|) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [Finset.mul_sum]
        simp only [abs_mul]
        exact Finset.sum_le_sum fun k _ => by
          rw [mul_comm r]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x k : |x k| ≤ ‖x‖).trans hx
      _ = _ := by ring
  calc
    _ ≤ ∑ j, (|(1 - responseJacobian f C c) i j| + 2 * r * ∑ k, |C i (f j) (f k)|) := by
      apply Finset.sum_le_sum
      intro j _
      apply abs_le_abs_add_of_sub_le
      have hh : (1 - responseJacobian f C (c + responseInsert f x)) i j -
          (1 - responseJacobian f C c) i j =
          -(responseJacobian f C (c + responseInsert f x) i j - responseJacobian f C c i j) := by
        simp only [Matrix.sub_apply]
        ring
      rw [hh, abs_neg]
      exact hDiff j
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (hRow i) (mul_le_mul_of_nonneg_left (hQuad i) (by positivity))

/-- Uniform existence, local uniqueness and invertibility on the chart's free-coordinate box.
The hypotheses are coefficient enclosures and finite row bounds on the rounded data. -/
theorem responseChart_existsUnique {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f : κ ↪ ι) (C C₀ : κ → Matrix ι ι ℝ) (Y : Matrix κ κ ℝ) (c : ι → ℝ) (t : κ → ℝ)
    {r u σ M L A B D : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) (hM : 0 ≤ M) (hL₀ : 0 ≤ L)
    (hA₀ : 0 ≤ A) (hB₀ : 0 ≤ B)
    (hsymm : ∀ i j k, C i j k = C i k j) (hC : ∀ i j k, |C i j k - C₀ i j k| ≤ u)
    (hL : responseL1 c ≤ L) (ht : ‖t‖ ≤ σ) (hY : ∀ i, ∑ j, |Y i j| ≤ M)
    (hA : ∀ i, ∑ j, |(1 - responseJacobian f (responseMix Y C₀) c) i j| ≤ A)
    (hB : ∀ i, ∑ j : κ, ∑ k : κ, |responseMix Y C₀ i (f j) (f k)| ≤ B)
    (hD : ‖responseQuadratic (responseMix Y C₀) c‖ ≤ D)
    (hContract : A + Fintype.card κ * (2 * (u * M) * L) +
      2 * r * (B + (Fintype.card κ : ℝ) ^ 2 * (u * M)) < 1)
    (hMap : M * σ + D + (u * M) * L ^ 2 +
      (A + Fintype.card κ * (2 * (u * M) * L) +
        2 * r * (B + (Fintype.card κ : ℝ) ^ 2 * (u * M))) * r ≤ r) :
    (∃! x, ‖x‖ ≤ r ∧ responseQuadratic C (c + responseInsert f x) = t) ∧
      ∀ x, ‖x‖ ≤ r → IsUnit (responseJacobian f C (c + responseInsert f x)) := by
  let K := responseMix Y C
  let K₀ := responseMix Y C₀
  let δ := u * M
  let a := A + Fintype.card κ * (2 * δ * L)
  let b := B + (Fintype.card κ : ℝ) ^ 2 * δ
  let d := M * σ + D + δ * L ^ 2
  have hδ : 0 ≤ δ := mul_nonneg hu hM
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hNear : ∀ i j k, |K i j k - K₀ i j k| ≤ δ := responseMix_entry_error _ _ _ hu hY hC
  have hKsymm (i j k) : K i j k = K i k j := by simp only [K, responseMix, hsymm]
  have hRow (i) : (∑ j, |(1 - responseJacobian f K c) i j|) ≤ a := by
    calc
      _ ≤ ∑ j, (|(1 - responseJacobian f K₀ c) i j| + 2 * δ * L) := by
        apply Finset.sum_le_sum
        intro j _
        apply abs_le_abs_add_of_sub_le
        have hh : (1 - responseJacobian f K c) i j - (1 - responseJacobian f K₀ c) i j =
            -(responseJacobian f K c i j - responseJacobian f K₀ c i j) := by
          simp only [Matrix.sub_apply]; ring
        rw [hh, abs_neg]
        exact responseJacobian_entry_error _ _ _ _ hδ hL hNear i j
      _ ≤ _ := by
        simp only [a, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact add_le_add (hA i) (le_refl _)
  have hQ (i) : (∑ j : κ, ∑ k : κ, |K i (f j) (f k)|) ≤ b := by
    calc
      _ ≤ ∑ j : κ, ∑ k : κ, (|K₀ i (f j) (f k)| + δ) := by
        exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
          abs_le_abs_add_of_sub_le (hNear i (f j) (f k))
      _ ≤ _ := by
        simp only [b, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [pow_two, mul_assoc]
        exact add_le_add (hB i) (le_refl _)
  let g := Y *ᵥ t - responseQuadratic K c
  have hg : ‖g‖ ≤ d := by
    have hId : g = (Y *ᵥ t - responseQuadratic K₀ c) -
        (responseQuadratic K c - responseQuadratic K₀ c) := by
      dsimp only [g]; abel
    rw [hId]
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add
        ((response_mulVec_norm_le _ _ hM hY).trans (mul_le_mul_of_nonneg_left ht hM)) hD))
      (responseQuadratic_norm_error _ _ _ hδ hL hNear))
  have hAY (x : κ → ℝ) (hx : ‖x‖ ≤ r) :
      IsUnit (Y * responseJacobian f C (c + responseInsert f x)) := by
    rw [← responseJacobian_mix]
    exact response_isUnit_of_one_sub_row _ hContract
      (responseJacobian_row_on_box f K c x hr hx hRow hQ)
  have hdet (x : κ → ℝ) (hx : ‖x‖ ≤ r) :
      IsUnit Y.det ∧ IsUnit (responseJacobian f C (c + responseInsert f x)).det := by
    have hh := (Matrix.isUnit_iff_isUnit_det _).1 (hAY x hx)
    rwa [Matrix.det_mul, IsUnit.mul_iff] at hh
  have hy : IsUnit Y.det := (hdet 0 (by simpa using hr)).1
  refine ⟨?_, fun x hx => (Matrix.isUnit_iff_isUnit_det _).2 (hdet x hx).2⟩
  let T := responseFixedPointMap g (1 - responseJacobian f K c) (responseRestrict f K)
  have hT : ∃! x, ‖x‖ ≤ r ∧ T x = x :=
    responseFixedPointMap_existsUnique _ _ _ hr ha hb hRow hQ hg hContract hMap
  have hEquation (x : κ → ℝ) : T x = x + Y *ᵥ (t - responseQuadratic C (c + responseInsert f x)) := by
    rw [Matrix.mulVec_sub, ← responseQuadratic_mix,
      responseQuadratic_add_insert f K hKsymm c x]
    change g + (1 - responseJacobian f K c) *ᵥ x - responseQuadratic (responseRestrict f K) x = _
    simp only [g, Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  have hEquiv (x : κ → ℝ) : T x = x ↔ responseQuadratic C (c + responseInsert f x) = t := by
    rw [hEquation]
    constructor
    · intro h
      have hz := add_left_cancel (h.trans (add_zero x).symm)
      have hh := congrArg (fun z => Y⁻¹ *ᵥ z) hz
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Y hy, Matrix.one_mulVec, Matrix.mulVec_zero] at hh
      exact (sub_eq_zero.mp hh).symm
    · intro h
      rw [h, sub_self, Matrix.mulVec_zero, add_zero]
  simpa only [hEquiv] using hT

end
end QMA1D

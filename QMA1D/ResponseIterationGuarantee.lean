import QMA1D.RationalResponseMap

/-! Accuracy of the finite rational iteration using approximate coefficients. -/

namespace QMA1D

open Matrix

theorem responseFixedPointMap_lipschitz_on_box {ι : Type*} [Fintype ι]
    (g : ι → ℝ) (A : Matrix ι ι ℝ) (C : ι → Matrix ι ι ℝ)
    {r a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ i, ∑ j, |A i j| ≤ a) (hC : ∀ i, ∑ j, ∑ k, |C i j k| ≤ b)
    {x y : ι → ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖responseFixedPointMap g A C x - responseFixedPointMap g A C y‖ ≤
      (a + 2 * r * b) * ‖x-y‖ := by
  have hDiff : responseFixedPointMap g A C x - responseFixedPointMap g A C y =
      A *ᵥ (x-y) - (responseQuadratic C x - responseQuadratic C y) := by
    simp only [responseFixedPointMap, Matrix.mulVec_sub]
    abel
  rw [hDiff]
  calc
    _ ≤ ‖A *ᵥ (x-y)‖ + ‖responseQuadratic C x - responseQuadratic C y‖ := norm_sub_le _ _
    _ ≤ a * ‖x-y‖ + b * (‖x‖ + ‖y‖) * ‖x-y‖ :=
      add_le_add (response_mulVec_norm_le _ _ ha hA) (response_quadratic_diff_norm_le _ _ _ hb hC)
    _ ≤ a * ‖x-y‖ + b * (r + r) * ‖x-y‖ := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 1500000 in
/-- In a contraction box, entrywise coefficient precision suffices for the rounded iteration.
The mesh budget accounts for all linear and quadratic terms of one coordinate. -/
theorem rationalResponseIterate_coefficients_error {ι : Type*} [Fintype ι]
    (g : ι → ℝ) (A : Matrix ι ι ℝ) (C : ι → Matrix ι ι ℝ)
    (gq : ι → ℚ) (Aq : Matrix ι ι ℚ) (Cq : ι → Matrix ι ι ℚ)
    (r : ℚ) (hr : 0 ≤ (r : ℝ)) (hr₁ : (r : ℝ) ≤ 1) (p : ℕ)
    {a b e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hA : ∀ i, ∑ j, |A i j| ≤ a) (hC : ∀ i, ∑ j, ∑ k, |C i j k| ≤ b)
    (hContract : a + 2 * (r : ℝ) * b ≤ 1/2)
    (hGq : ∀ i, |(gq i : ℝ)-g i| ≤ e)
    (hAq : ∀ i j, |(Aq i j : ℝ)-A i j| ≤ e)
    (hCq : ∀ i j k, |(Cq i j k : ℝ)-C i j k| ≤ e)
    (hMesh : e + (Fintype.card ι : ℝ) * e * (r : ℝ) +
      (Fintype.card ι : ℝ)^2 * e * (r : ℝ)^2 ≤ (1/2 : ℝ)^(p+3))
    (z : ι → ℝ) (hz : ‖z‖ ≤ (r : ℝ)) (hFix : responseFixedPointMap g A C z = z) :
    ‖(fun i => (rationalResponseIterate (rationalResponseMap gq Aq Cq) r (p+3) (p+1) i : ℝ)) -
      z‖ ≤ (1/2 : ℝ)^p := by
  refine rationalResponseIterate_error (responseFixedPointMap g A C)
    (rationalResponseMap gq Aq Cq) r hr hr₁ z hz hFix ?_ p ?_
  · intro x hx
    exact (responseFixedPointMap_lipschitz_on_box g A C ha hb hA hC hx hz).trans
      (mul_le_mul_of_nonneg_right hContract (norm_nonneg (x-z)))
  · intro x hx
    change ‖(fun i => (x i : ℝ))‖ ≤ (r : ℝ) at hx
    have hG : ‖(fun i => (gq i : ℝ)) - g‖ ≤ e :=
      (pi_norm_le_iff_of_nonneg he).mpr fun i => by simpa only [Pi.sub_apply, Real.norm_eq_abs] using hGq i
    have hRow (i : ι) : (∑ j, |(Aq i j : ℝ)-A i j|) ≤ (Fintype.card ι : ℝ)*e := by
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) (fun j _ => hAq i j)
    have hQuad (i : ι) : (∑ j, ∑ k, |(Cq i j k : ℝ)-C i j k|) ≤ (Fintype.card ι : ℝ)^2*e := by
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_two, mul_assoc] using
        Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
          Finset.sum_le_sum (s := Finset.univ) (fun k _ => hCq i j k))
    exact (rationalResponseMap_error g A C gq Aq Cq x hx (by positivity) (by positivity)
      hG hRow hQuad).trans hMesh

end QMA1D

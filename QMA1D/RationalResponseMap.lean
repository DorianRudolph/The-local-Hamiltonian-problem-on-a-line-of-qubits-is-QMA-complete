import QMA1D.ClampedResponseIteration
import QMA1D.ResponsePolynomial

/-! Quantitative correctness of rounded quadratic response-map evaluation. -/

namespace QMA1D

open Matrix

def rationalResponseMap {ι : Type*} [Fintype ι] (g : ι → ℚ) (A : Matrix ι ι ℚ)
    (C : ι → Matrix ι ι ℚ) (x : ι → ℚ) (i : ι) : ℚ :=
  g i + (A.mulVec x) i - ∑ j, ∑ k, C i j k * (x j * x k)

private theorem rationalResponseMap_cast {ι : Type*} [Fintype ι] (g : ι → ℚ) (A : Matrix ι ι ℚ)
    (C : ι → Matrix ι ι ℚ) (x : ι → ℚ) :
    (fun i => (rationalResponseMap g A C x i : ℝ)) =
      responseFixedPointMap (fun i => (g i : ℝ)) (fun i j => (A i j : ℝ))
        (fun i j k => (C i j k : ℝ)) (fun i => (x i : ℝ)) := by
  funext i
  simp only [rationalResponseMap, responseFixedPointMap, Pi.add_apply, Pi.sub_apply, responseQuadratic,
    Matrix.mulVec, dotProduct, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_sum]

private theorem responseQuadratic_coefficients_norm_le {ι : Type*} [Fintype ι] (C : ι → Matrix ι ι ℝ)
    (x : ι → ℝ) {a : ℝ} (ha : 0 ≤ a) (hC : ∀ i, ∑ j, ∑ k, |C i j k| ≤ a) :
    ‖responseQuadratic C x‖ ≤ a * ‖x‖^2 := by
  simpa only [responseQuadratic_zero, sub_zero, norm_zero, add_zero, pow_two, mul_assoc] using
    response_quadratic_diff_norm_le C x 0 ha hC

/-- Errors in the constant, linear and quadratic parts amplify by `1`, `r` and `r²` on a box of radius `r`. -/
theorem rationalResponseMap_error {ι : Type*} [Fintype ι] (g : ι → ℝ) (A : Matrix ι ι ℝ)
    (C : ι → Matrix ι ι ℝ) (gq : ι → ℚ) (Aq : Matrix ι ι ℚ) (Cq : ι → Matrix ι ι ℚ)
    (x : ι → ℚ) {r eg ea ec : ℝ}
    (hx : ‖fun i => (x i : ℝ)‖ ≤ r) (ha : 0 ≤ ea) (hc : 0 ≤ ec)
    (hG : ‖(fun i => (gq i : ℝ)) - g‖ ≤ eg)
    (hA : ∀ i, ∑ j, |(Aq i j : ℝ) - A i j| ≤ ea)
    (hC : ∀ i, ∑ j, ∑ k, |(Cq i j k : ℝ) - C i j k| ≤ ec) :
    ‖(fun i => (rationalResponseMap gq Aq Cq x i : ℝ)) - responseFixedPointMap g A C (fun i => (x i : ℝ))‖ ≤
      eg + ea*r + ec*r^2 := by
  let v (i : ι) : ℝ := x i
  let Δg := (fun i => (gq i : ℝ)) - g
  let ΔA : Matrix ι ι ℝ := fun i j => (Aq i j : ℝ) - A i j
  let ΔC : ι → Matrix ι ι ℝ := fun i j k => (Cq i j k : ℝ) - C i j k
  have hD : (fun i => (rationalResponseMap gq Aq Cq x i : ℝ)) - responseFixedPointMap g A C v =
      Δg + ΔA.mulVec v - responseQuadratic ΔC v := by
    rw [rationalResponseMap_cast]
    funext i
    simp only [responseFixedPointMap, Pi.sub_apply, Pi.add_apply, Matrix.mulVec, dotProduct, Δg, ΔA, ΔC,
      responseQuadratic, sub_mul, Finset.sum_sub_distrib, v]
    ring
  rw [hD]
  have hr : 0 ≤ r := (norm_nonneg v).trans hx
  have hLinear : ‖ΔA.mulVec v‖ ≤ ea * r :=
    (response_mulVec_norm_le ΔA v ha hA).trans (mul_le_mul_of_nonneg_left hx ha)
  have hQuad : ‖responseQuadratic ΔC v‖ ≤ ec * r^2 :=
    (responseQuadratic_coefficients_norm_le ΔC v hc hC).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v) hx _) hc)
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hG hLinear)) hQuad)

end QMA1D

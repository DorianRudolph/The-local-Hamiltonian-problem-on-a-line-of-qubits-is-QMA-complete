import QMA1D.ResponsePolynomial

/-! Quadratic expansion in the chart's free coordinates. -/

namespace QMA1D

open Matrix

noncomputable section

/-- Extend free-coordinate displacements by zero on the frozen coordinates. -/
def responseInsert {ι κ : Type*} [Fintype κ] (f : κ ↪ ι) (x : κ → ℝ) (i : ι) : ℝ := by
  classical
  exact ∑ j, if f j = i then x j else 0

@[simp] theorem responseInsert_apply_image {ι κ : Type*} [Fintype κ] (f : κ ↪ ι)
    (x : κ → ℝ) (j : κ) : responseInsert f x (f j) = x j := by
  classical
  simp [responseInsert, f.injective.eq_iff]

theorem responseInsert_apply_off_image {ι κ : Type*} [Fintype κ] (f : κ ↪ ι)
    (x : κ → ℝ) {i : ι} (hi : i ∉ Set.range f) : responseInsert f x i = 0 := by
  classical
  have h (j : κ) : f j ≠ i := fun hj => hi ⟨j, hj⟩
  simp [responseInsert, h]

theorem responseInsert_zero {ι κ : Type*} [Fintype κ] (f : κ ↪ ι) :
    responseInsert f 0 = 0 := by
  classical
  ext i
  simp [responseInsert]

/-- Summing a linear form over the inserted vector restricts the form to the free coordinates. -/
theorem response_sum_mul_insert {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : κ ↪ ι) (A : ι → ℝ) (x : κ → ℝ) :
    (∑ i, A i * responseInsert f x i) = ∑ j, A (f j) * x j := by
  classical
  simp only [responseInsert, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_ite, eq_comm]

def responseL1 {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := ∑ i, |x i|

theorem responseL1_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ responseL1 x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem responseL1_add_le {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    responseL1 (x + y) ≤ responseL1 x + responseL1 y := by
  simp only [responseL1, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_le_sum fun _ _ => abs_add_le _ _

theorem responseL1_insert {ι κ : Type*} [Fintype ι] [Fintype κ] (f : κ ↪ ι) (x : κ → ℝ) :
    responseL1 (responseInsert f x) = responseL1 x := by
  classical
  have h (i) : |responseInsert f x i| = responseInsert f (fun j => |x j|) i := by
    by_cases hi : i ∈ Set.range f
    · obtain ⟨j, rfl⟩ := hi
      simp
    · simp [responseInsert_apply_off_image, hi]
  simp only [responseL1, h]
  simpa only [one_mul] using response_sum_mul_insert f (fun _ => 1) (fun j => |x j|)

theorem responseL1_le_card_mul_norm {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    responseL1 x ≤ (Fintype.card ι : ℝ) * ‖x‖ := by
  unfold responseL1
  calc
    _ ≤ ∑ _ : ι, ‖x‖ := Finset.sum_le_sum fun i _ =>
      by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
    _ = _ := by simp

theorem responseInsert_norm_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : κ ↪ ι) (x : κ → ℝ) : ‖responseInsert f x‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2
  intro i
  by_cases hi : i ∈ Set.range f
  · obtain ⟨j, rfl⟩ := hi
    simpa only [responseInsert_apply_image] using norm_le_pi_norm x j
  · rw [responseInsert_apply_off_image f x hi, norm_zero]
    exact norm_nonneg _

/-- The family of quadratic forms after multiplying the outputs by a preconditioner. -/
def responseMix {ι κ : Type*} [Fintype κ] (Y : Matrix κ κ ℝ)
    (C : κ → Matrix ι ι ℝ) (i : κ) : Matrix ι ι ℝ :=
  fun j k => ∑ a, Y i a * C a j k

/-- The homogeneous quadratic part restricted to the free coordinates. -/
def responseRestrict {ι κ : Type*} (f : κ ↪ ι) (C : κ → Matrix ι ι ℝ) (i : κ) : Matrix κ κ ℝ :=
  fun j k => C i (f j) (f k)

/-- The Jacobian of symmetric forms with respect to the free coordinates. -/
def responseJacobian {ι κ : Type*} [Fintype ι] (f : κ ↪ ι)
    (C : κ → Matrix ι ι ℝ) (x : ι → ℝ) : Matrix κ κ ℝ :=
  fun i j => 2 * ∑ k, C i (f j) k * x k

theorem responseQuadratic_mix {ι κ : Type*} [Fintype ι] [Fintype κ] (Y : Matrix κ κ ℝ)
    (C : κ → Matrix ι ι ℝ) (x : ι → ℝ) :
    responseQuadratic (responseMix Y C) x = Y *ᵥ responseQuadratic C x := by
  ext i
  simp only [responseQuadratic, responseMix, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  have h (j : ι) :
      (∑ k : ι, ∑ a : κ, (Y i a * C a j k) * (x j * x k)) =
        ∑ a : κ, ∑ k : ι, (Y i a * C a j k) * (x j * x k) := Finset.sum_comm
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem responseJacobian_mix {ι κ : Type*} [Fintype ι] [Fintype κ] (Y : Matrix κ κ ℝ)
    (f : κ ↪ ι) (C : κ → Matrix ι ι ℝ) (x : ι → ℝ) :
    responseJacobian f (responseMix Y C) x = Y * responseJacobian f C x := by
  ext i j
  simp only [responseJacobian, responseMix, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem responseJacobian_add_insert {ι κ : Type*} [Fintype ι] [Fintype κ] (f : κ ↪ ι)
    (C : κ → Matrix ι ι ℝ) (c : ι → ℝ) (x : κ → ℝ) (i j : κ) :
    responseJacobian f C (c + responseInsert f x) i j =
      responseJacobian f C c i j + 2 * ∑ k, C i (f j) (f k) * x k := by
  simp only [responseJacobian, Pi.add_apply, mul_add, Finset.sum_add_distrib, response_sum_mul_insert]

private def responseBilinear {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x y : ι → ℝ) : ℝ :=
  ∑ j, (∑ k, A j k * y k) * x j

private theorem responseBilinear_symm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (hA : ∀ j k, A j k = A k j) (x y : ι → ℝ) :
    responseBilinear A x y = responseBilinear A y x := by
  simp only [responseBilinear, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hA k j]
  ring

private theorem responseQuadratic_eq_bilinear {ι κ : Type*} [Fintype ι] (C : κ → Matrix ι ι ℝ)
    (x : ι → ℝ) (i : κ) : responseQuadratic C x i = responseBilinear (C i) x x := by
  simp only [responseQuadratic, responseBilinear, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem responseQuadratic_add_insert {ι κ : Type*} [Fintype ι] [Fintype κ] (f : κ ↪ ι)
    (C : κ → Matrix ι ι ℝ) (hC : ∀ i j k, C i j k = C i k j) (c : ι → ℝ) (x : κ → ℝ) :
    responseQuadratic C (c + responseInsert f x) =
      responseQuadratic C c + responseJacobian f C c *ᵥ x + responseQuadratic (responseRestrict f C) x := by
  funext i
  let v := responseInsert f x
  have hExpand : responseBilinear (C i) (c + v) (c + v) =
      responseBilinear (C i) c c + responseBilinear (C i) v c +
        responseBilinear (C i) c v + responseBilinear (C i) v v := by
    simp only [responseBilinear, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    abel
  have hLinear : 2 * responseBilinear (C i) v c = (responseJacobian f C c *ᵥ x) i := by
    simp only [responseBilinear, v, response_sum_mul_insert, responseJacobian, Matrix.mulVec, dotProduct,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    simp only [← Finset.mul_sum, mul_assoc]
  have hQuadratic : responseBilinear (C i) v v = responseBilinear (responseRestrict f C i) x x := by
    simp only [responseBilinear, v, response_sum_mul_insert, responseRestrict]
  simp only [Pi.add_apply, responseQuadratic_eq_bilinear]
  change responseBilinear (C i) (c + v) (c + v) = _
  rw [hExpand, responseBilinear_symm _ (hC i) c v, hQuadratic, ← hLinear]
  ring

end
end QMA1D

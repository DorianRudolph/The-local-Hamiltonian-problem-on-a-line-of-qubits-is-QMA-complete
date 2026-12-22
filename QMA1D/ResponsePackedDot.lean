import QMA1D.ResponsePackedArithmetic

/-! A product of two radix words contains an exact dot product in its central digit. -/

namespace QMA1D

def responseConvolutionDigit {n : ℕ} (x y : Fin n → ℤ) (k : Fin (n + n)) : ℤ :=
  ∑ i, ∑ j, if i.val + j.val = k.val then x i * y j else 0

theorem responseSignedPack_convolution {n : ℕ} (radius : ℕ) (x y : Fin n → ℤ) :
    responseSignedPack radius (responseConvolutionDigit x y) =
      responseSignedPack radius x * responseSignedPack radius y := by
  let base : ℤ := 2 * (radius : ℤ)
  change (∑ k, responseConvolutionDigit x y k * base^k.val) =
    (∑ i, x i * base^i.val) * (∑ j, y j * base^j.val)
  unfold responseConvolutionDigit
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  let k₀ : Fin (n + n) := ⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩
  have h (k : Fin (n + n)) : i.val + j.val = k.val ↔ k = k₀ := by
    change k₀.val = k.val ↔ k = k₀
    rw [← Fin.val_inj]
    exact eq_comm
  simp_rw [h, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  change x i * y j * base^(i.val + j.val) = _
  rw [pow_add]
  ring

theorem responseConvolutionDigit_abs_le {n : ℕ} (x y : Fin n → ℤ) (H : ℤ)
    (hH : 0 ≤ H) (hx : ∀ i, |x i| ≤ H) (hy : ∀ i, |y i| ≤ H) (k : Fin (n + n)) :
    |responseConvolutionDigit x y k| ≤ (n : ℤ)^2 * H^2 := by
  unfold responseConvolutionDigit
  calc
    _ ≤ ∑ i, |∑ j, if i.val + j.val = k.val then x i * y j else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |if i.val + j.val = k.val then x i * y j else 0| :=
      Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n, ∑ _ : Fin n, H^2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split
      · rw [abs_mul, pow_two]
        exact mul_le_mul (hx i) (hy j) (abs_nonneg _) hH
      · simpa only [abs_zero] using sq_nonneg H
    _ = _ := by simp; ring

/-- Get the dot product by reading digit `n-1` of the product with the second vector reversed. -/
theorem responseSignedUnpack_dot {n : ℕ} (hn : 0 < n) (radius : ℕ)
    (x y : Fin n → ℤ) (H : ℤ) (hH : 0 ≤ H)
    (hx : ∀ i, |x i| ≤ H) (hy : ∀ i, |y i| ≤ H)
    (hRadius : (n : ℤ)^2 * H^2 < radius) :
    responseSignedUnpack radius
      (responseSignedPack radius x * responseSignedPack radius (fun j => y j.rev))
      (⟨n - 1, by omega⟩ : Fin (n + n)) =
      ∑ i, x i * y i := by
  rw [← responseSignedPack_convolution]
  rw [responseSignedUnpack_pack]
  · unfold responseConvolutionDigit
    refine Finset.sum_congr rfl fun i _ => ?_
    have h (j : Fin n) : i.val + j.val = n - 1 ↔ j = i.rev := by
      rw [← Fin.val_inj]
      change _ ↔ j.val = n - (i.val + 1)
      have := i.isLt
      omega
    change (∑ j : Fin n, if i.val + j.val = n - 1 then x i * y j.rev else 0) = _
    simp_rw [h]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _), Fin.rev_rev]
  · intro k
    have hh := abs_le.mp (responseConvolutionDigit_abs_le x (fun j => y j.rev) H hH hx
      (fun j => hy j.rev) k)
    omega

end QMA1D

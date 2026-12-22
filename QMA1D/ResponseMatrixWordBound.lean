import QMA1D.ResponseMatrixWordMask

/-! Bounds and extensionality for the unsigned view of signed radix words. -/

namespace QMA1D

theorem responsePackedBiasedBits_nonneg {n : ℕ} (w : ℕ) (f : Fin n → ℤ)
    (hf : ∀ i, -((2 : ℕ)^w : ℤ) ≤ f i) :
    0 ≤ responseSignedPack (2^w) f + (responseFastPackingBias w n : ℤ) := by
  rw [responseFastPackingBias_eq, responseSignedPack, responsePackingBias, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun k _ => ?_
  rw [← add_mul]
  exact mul_nonneg (by have := hf k; omega) (by positivity)

theorem responsePackedBiasedBits_lt {n : ℕ} (w : ℕ) (f : Fin n → ℤ)
    (hf : ∀ i, -((2 : ℕ)^w : ℤ) ≤ f i ∧ f i < ((2 : ℕ)^w : ℤ)) :
    responsePackedBiasedBits w n (responseSignedPack (2^w) f) < 2^((w + 1) * n) := by
  let r : ℕ := 2^w
  let d : Fin n → Fin (2 * r) := fun i =>
    ⟨(f i + (r : ℤ)).toNat, by
      have hh := hf i
      change -(r : ℤ) ≤ f i ∧ f i < (r : ℤ) at hh
      omega⟩
  let p := finFunctionFinEquiv d
  have he : (p.val : ℤ) =
      responseSignedPack (2^w) f + (responseFastPackingBias w n : ℤ) := by
    change ((finFunctionFinEquiv d).val : ℤ) = _
    rw [finFunctionFinEquiv_apply, responseFastPackingBias_eq, responseSignedPack,
      responsePackingBias, ← Finset.sum_add_distrib]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    have hPos : 0 ≤ f i + (r : ℤ) := by have := (hf i).1; dsimp only [r]; omega
    change ((f i + (r : ℤ)).toNat : ℤ) * (2 * (r : ℤ))^i.val = _
    rw [Int.toNat_of_nonneg hPos, add_mul]
    simp only [r, Nat.cast_pow, Nat.cast_ofNat]
  have hw : responsePackedBiasedBits w n (responseSignedPack (2^w) f) = p.val := by
    rw [responsePackedBiasedBits, ← he]
    exact Int.toNat_natCast _
  rw [hw, pow_mul, pow_succ']
  exact p.isLt

/-- Two bounded words are equal when all their lanes agree. -/
theorem responseWord_eq_of_lanes {width n x y : ℕ}
    (hx : x < 2^(width * n)) (hy : y < 2^(width * n))
    (h : ∀ j : Fin n, responseWordLane width x j.val = responseWordLane width y j.val) :
    x = y := by
  rw [← Nat.mod_eq_of_lt hx, ← Nat.mod_eq_of_lt hy, responseClippedWord_eq_sum,
    responseClippedWord_eq_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [h j]

end QMA1D

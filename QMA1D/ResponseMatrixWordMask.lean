import QMA1D.ResponseWordChunks
import Mathlib.Algebra.Ring.GeomSum

/-! Mask the matrix-product entries in a spaced convolution word. -/

namespace QMA1D

/-- An arithmetic geometric sum computes the uniform signed-digit bias. -/
def responseFastPackingBias (w n : ℕ) : ℕ :=
  (1 <<< w) * (((1 <<< ((w + 1) * n)) - 1) / ((1 <<< (w + 1)) - 1))

theorem responseFastPackingBias_eq (w n : ℕ) :
    (↑(responseFastPackingBias w n) : ℤ) = responsePackingBias (2^w) n := by
  have hb : 2 ≤ (2 : ℕ)^(w + 1) := by
    exact (by norm_num : 2 ≤ (2 : ℕ)^1).trans (pow_le_pow_right₀ (by decide) (by omega))
  unfold responseFastPackingBias responsePackingBias
  simp only [Nat.shiftLeft_eq, Nat.one_mul, pow_mul]
  rw [← Nat.geomSum_eq hb n]
  rw [← Fin.sum_univ_eq_sum_range (fun j => (2 ^ (w + 1) : ℕ)^j) n, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  have hBase : (2 : ℤ)^(w + 1) = 2 * (2 : ℤ)^w := pow_succ' _ _
  rw [hBase]

/-- View signed digits as unsigned lanes by adding the uniform bias. -/
def responsePackedBiasedBits (w n : ℕ) (z : ℤ) : ℕ :=
  (z + (responseFastPackingBias w n : ℤ)).toNat

theorem responsePackedBiasedBits_lane {n : ℕ} (w : ℕ) (f : Fin n → ℤ)
    (hf : ∀ i, -((2 : ℕ)^w : ℤ) ≤ f i ∧ f i < ((2 : ℕ)^w : ℤ)) (j : Fin n) :
    (responseWordLane (w + 1) (responsePackedBiasedBits w n (responseSignedPack (2^w) f)) j.val : ℤ) =
      f j + ((2 : ℕ)^w : ℤ) := by
  let r : ℕ := 2^w
  have hNonneg : 0 ≤ responseSignedPack r f + responsePackingBias r n := by
    rw [responseSignedPack, responsePackingBias, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [← add_mul]
    exact mul_nonneg (by have := (hf k).1; dsimp only [r]; omega) (by positivity)
  have he := responseSignedUnpack_pack r f hf j
  unfold responseSignedUnpack at he
  unfold responsePackedBiasedBits responseWordLane
  rw [responseFastPackingBias_eq, Nat.shiftRight_eq_div_pow, pow_mul]
  push_cast
  rw [Int.toNat_of_nonneg hNonneg]
  have hBase : (2 : ℤ)^(w + 1) = 2 * (r : ℤ) := by
    dsimp only [r]
    push_cast
    rw [pow_succ']
  rw [hBase]
  omega

/-- In each run of `stride` lanes, keep only the lane at offset `center`. -/
def responseCenterMask (width stride center power : ℕ) : ℕ :=
  responseRepeatWord (width * stride) (responseLaneRunMask width center 1) power

private theorem responseCenter_position {stride center k : ℕ} (h : center < stride) :
    (stride * k + center) / stride = k ∧ (stride * k + center) % stride = center := by
  rw [Nat.add_comm (stride * k), Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt h, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  exact ⟨rfl, rfl⟩

theorem responseCenterMask_lane (width stride center power k : ℕ)
    (hc : center < stride) (hk : k < 2^power) :
    responseWordLane width (responseCenterMask width stride center power) (stride * k + center) =
      2^width - 1 := by
  unfold responseCenterMask
  rw [responseWordLane_repeat _ _ _ _ _ (by omega) (responseLaneRunMask_lt (by omega))]
  have hl : stride * k + center < stride * 2^power := by
    have hh := Nat.mul_le_mul_left stride (Nat.succ_le_of_lt hk)
    rw [Nat.mul_succ] at hh
    omega
  rw [ite_eq_left hl, (responseCenter_position hc).2, responseWordLane_runMask]
  simp

/-- Put the dense lanes into just the center position of each equally spaced run. -/
def responseCenterScatter (width stride center power word : ℕ) : ℕ :=
  responseJoinWordChunks width stride
    (fun k => responseWordLane width word k <<< (width * center)) 0 power

theorem responseCenterScatter_lane (width stride center power k word : ℕ)
    (hc : center < stride) (hk : k < 2^power) :
    responseWordLane width (responseCenterScatter width stride center power word) (stride * k + center) =
      responseWordLane width word k := by
  have hl : stride * k + center < stride * 2^power := by
    have hh := Nat.mul_le_mul_left stride (Nat.succ_le_of_lt hk)
    rw [Nat.mul_succ] at hh
    omega
  unfold responseCenterScatter
  rw [responseJoinWordChunks_lane _ _ (by omega) _ 0 power _ hl,
    (responseCenter_position hc).1, (responseCenter_position hc).2, zero_add]
  have he := responseWordLane_shiftLeft width (responseWordLane width word k) center 0
  simpa only [add_zero, responseWordLane, mul_zero, Nat.shiftRight_zero, Nat.mod_mod] using he

/-- One mask equality checks every center digit of the spaced word against the dense word. -/
theorem responseCenterCheck_lane (width stride center power spaced dense : ℕ)
    (hc : center < stride)
    (h : spaced &&& responseCenterMask width stride center power =
      responseCenterScatter width stride center power dense)
    (k : ℕ) (hk : k < 2^power) :
    responseWordLane width spaced (stride * k + center) = responseWordLane width dense k := by
  have he := congrArg (fun w => responseWordLane width w (stride * k + center)) h
  rw [responseWordLane_and, responseCenterMask_lane _ _ _ _ _ hc hk,
    Nat.and_two_pow_sub_one_eq_mod, responseCenterScatter_lane _ _ _ _ _ _ hc hk] at he
  exact (Nat.mod_mod _ _).symm.trans he

end QMA1D

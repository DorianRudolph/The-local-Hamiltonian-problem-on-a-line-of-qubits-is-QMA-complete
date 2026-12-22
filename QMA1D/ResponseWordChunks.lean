import QMA1D.ResponseRowPacking

/-! Join word chunks for the stencil and read individual lanes directly from their chunk. -/

namespace QMA1D

private theorem responseWordLane_or (width x y r : ℕ) :
    responseWordLane width (x ||| y) r =
      responseWordLane width x r ||| responseWordLane width y r := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [responseWordLane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_lor]
  cases decide (i < width) <;> simp

theorem responseWordLane_shiftLeft_of_lt (width word cut r : ℕ) (hr : r < cut) :
    responseWordLane width (word <<< (width * cut)) r = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [responseWordLane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, Nat.testBit_zero]
  by_cases hi : i < width
  · have h := Nat.mul_le_mul_left width (Nat.succ_le_of_lt hr)
    rw [Nat.mul_succ] at h
    have hh : ¬width * cut ≤ width * r + i := by omega
    simp [hh]
  · simp [hi]

private theorem responseWordLane_clip_of_ge (width word cut r : ℕ) (hr : cut ≤ r) :
    responseWordLane width (word % 2^(width * cut)) r = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [responseWordLane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Nat.testBit_zero]
  have h := Nat.mul_le_mul_left width hr
  have hh : ¬width * r + i < width * cut := by omega
  simp [hh]

/-- Place the high word above the lowest `cut` lanes of the low word. -/
def responseConcatWord (width cut lo hi : ℕ) : ℕ :=
  (lo % (1 <<< (width * cut))) ||| (hi <<< (width * cut))

theorem responseConcatWord_low_lane (width cut lo hi r : ℕ) (hr : r < cut) :
    responseWordLane width (responseConcatWord width cut lo hi) r = responseWordLane width lo r := by
  simp only [responseConcatWord, Nat.shiftLeft_eq 1, Nat.one_mul, responseWordLane_or,
    responseWordLane_shiftLeft_of_lt _ _ _ _ hr, Nat.or_zero]
  exact responseWordLane_clip width lo ⟨r, hr⟩

theorem responseConcatWord_high_lane (width cut lo hi r : ℕ) :
    responseWordLane width (responseConcatWord width cut lo hi) (cut + r) = responseWordLane width hi r := by
  have hr : cut ≤ cut + r := Nat.le_add_right _ _
  simp only [responseConcatWord, Nat.shiftLeft_eq 1, Nat.one_mul, responseWordLane_or,
    responseWordLane_clip_of_ge _ _ _ _ hr, responseWordLane_shiftLeft, Nat.zero_or]

/-- Build a word from a power-of-two number of chunks by balanced concatenation. -/
def responseJoinWordChunks (width chunkSize : ℕ) (readChunk : ℕ → ℕ) (base : ℕ) : ℕ → ℕ
  | 0 => readChunk base
  | p + 1 => responseConcatWord width (chunkSize * 2^p)
      (responseJoinWordChunks width chunkSize readChunk base p)
      (responseJoinWordChunks width chunkSize readChunk (base + 2^p) p)

theorem responseJoinWordChunks_lane (width chunkSize : ℕ) (hSize : 0 < chunkSize)
    (readChunk : ℕ → ℕ) (base p r : ℕ) (hr : r < chunkSize * 2^p) :
    responseWordLane width (responseJoinWordChunks width chunkSize readChunk base p) r =
      responseWordLane width (readChunk (base + r / chunkSize)) (r % chunkSize) := by
  induction p generalizing base r with
  | zero =>
    simp only [pow_zero, Nat.mul_one] at hr
    simp [responseJoinWordChunks, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr]
  | succ p ih =>
    simp only [responseJoinWordChunks]
    by_cases h : r < chunkSize * 2^p
    · rw [responseConcatWord_low_lane _ _ _ _ _ h, ih _ _ h]
    · let cut := chunkSize * 2^p
      have hcut : cut ≤ r := Nat.le_of_not_gt h
      have hrDiff : r - cut < cut := by
        rw [pow_succ, ← Nat.mul_assoc] at hr
        omega
      have hSum : r = cut + (r - cut) := by omega
      have hDiv : r / chunkSize = (r - cut) / chunkSize + 2^p := by
        conv_lhs => lhs; rw [hSum]
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ hSize]
      have hMod : r % chunkSize = (r - cut) % chunkSize := by
        conv_lhs => lhs; rw [hSum]
        rw [Nat.add_comm, Nat.add_mul_mod_self_left]
      have he := responseConcatWord_high_lane width cut
        (responseJoinWordChunks width chunkSize readChunk base p)
        (responseJoinWordChunks width chunkSize readChunk (base + 2^p) p) (r - cut)
      rw [← hSum, ih _ _ hrDiff] at he
      change responseWordLane width (responseConcatWord width cut _ _) r = _
      rw [he, hDiv, hMod]
      ac_rfl

end QMA1D

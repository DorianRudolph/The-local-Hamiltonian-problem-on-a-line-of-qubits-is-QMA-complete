import QMA1D.ResponseWordChunks
import QMA1D.ResponseWindowStencil

/-! Route a local stencil window between short slices of physical witness rows. -/

namespace QMA1D

def responseChunkStreamLane (width size : ℕ) (readChunk : ℕ → ℕ) (row : ℕ) : ℕ :=
  responseWordLane width (readChunk (row / size)) (row % size)

private theorem responseChunkStreamLane_at (width size : ℕ) (readChunk : ℕ → ℕ) (c k : ℕ)
    (hk : k < size) :
    responseChunkStreamLane width size readChunk (c * size + k) =
      responseWordLane width (readChunk c) k := by
  unfold responseChunkStreamLane
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]

/-- At most two chunks supply any slice no wider than a single chunk. -/
def responseUnsignedChunkSlice (width size : ℕ) (readChunk : ℕ → ℕ) (start : ℕ) : ℕ :=
  let c := start / size
  responseConcatWord width size (readChunk c) (readChunk (c + 1)) >>> (width * (start % size))

theorem responseUnsignedChunkSlice_lane (width size : ℕ) (readChunk : ℕ → ℕ) (start k : ℕ)
    (hk : k < size) :
    responseWordLane width (responseUnsignedChunkSlice width size readChunk start) k =
      responseChunkStreamLane width size readChunk (start + k) := by
  let c := start / size
  let d := start % size
  have hd : d < size := Nat.mod_lt _ (by omega)
  have hc : start = c * size + d := by
    have h := Nat.mod_add_div start size
    dsimp only [c, d]
    rw [add_comm, mul_comm (start / size) size]
    exact h.symm
  unfold responseUnsignedChunkSlice
  rw [responseWordLane_shiftRight]
  change responseWordLane width (responseConcatWord width size (readChunk c) (readChunk (c + 1))) (d + k) = _
  by_cases h : d + k < size
  · rw [responseConcatWord_low_lane _ _ _ _ _ h, show start + k = c * size + (d + k) by omega,
      responseChunkStreamLane_at _ _ _ _ _ h]
  · have hsmall : d + k - size < size := by omega
    rw [show d + k = size + (d + k - size) by omega, responseConcatWord_high_lane,
      show start + k = (c + 1) * size + (d + k - size) by rw [Nat.succ_mul]; omega,
      responseChunkStreamLane_at _ _ _ _ _ hsmall]

/-- Allow a slice to start below row zero, with the missing lanes set to zero. -/
def responseSignedChunkSlice (width size : ℕ) (readChunk : ℕ → ℕ) (start : ℤ) : ℕ :=
  if 0 ≤ start then responseUnsignedChunkSlice width size readChunk start.toNat
  else readChunk 0 <<< (width * (-start).toNat)

theorem responseSignedChunkSlice_lane (width size : ℕ) (readChunk : ℕ → ℕ) (start : ℤ) (k : ℕ)
    (hk : k < size) :
    responseWordLane width (responseSignedChunkSlice width size readChunk start) k =
      if 0 ≤ start + (k : ℤ) then responseChunkStreamLane width size readChunk (start + (k : ℤ)).toNat else 0 := by
  by_cases h : 0 ≤ start
  · have hp : 0 ≤ start + (k : ℤ) := by positivity
    rw [responseSignedChunkSlice, ite_eq_left h, ite_eq_left hp, responseUnsignedChunkSlice_lane _ _ _ _ _ hk]
    have he : (start + (k : ℤ)).toNat = start.toNat + k := by omega
    rw [he]
  · let d := (-start).toNat
    have hd : (d : ℤ) = -start := by dsimp [d]; omega
    rw [responseSignedChunkSlice, ite_eq_right h]
    change responseWordLane width (readChunk 0 <<< (width * d)) k = _
    by_cases hlt : k < d
    · rw [responseWordLane_shiftLeft_of_lt _ _ _ _ hlt, ite_eq_right (by omega)]
    · have hp : 0 ≤ start + (k : ℤ) := by omega
      have hsum : k = d + (k - d) := by omega
      have he : (start + (k : ℤ)).toNat = k - d := by omega
      rw [ite_eq_left hp, he]
      have hLane := responseWordLane_shiftLeft width (readChunk 0) d (k - d)
      rw [← hsum] at hLane
      rw [hLane, show k - d = 0 * size + (k - d) by simp,
        responseChunkStreamLane_at _ _ _ _ _ (show k - d < size by omega)]
      simp

/-- A mask for a power-of-two number of rows, described by its row predicate. -/
def responseChunkSelection (width power : ℕ) (keep : ℕ → Bool) : ℕ :=
  responseJoinWordChunks width 1 (fun k => if keep k then (1 <<< width) - 1 else 0) 0 power

theorem responseChunkSelection_lane (width power : ℕ) (keep : ℕ → Bool) (k : ℕ)
    (hk : k < 2^power) :
    responseWordLane width (responseChunkSelection width power keep) k =
      if keep k then 2^width - 1 else 0 := by
  unfold responseChunkSelection
  rw [responseJoinWordChunks_lane width 1 (by decide) _ 0 power k (by simpa only [one_mul] using hk)]
  simp only [Nat.div_one, Nat.mod_one, zero_add]
  cases keep k
  · simp [responseWordLane]
  · simp only [ite_true, responseWordLane, Nat.mul_zero, Nat.shiftRight_zero, Nat.shiftLeft_eq,
      Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos _) (by decide))

/-- Select the destination pattern and pull the corresponding source word into this chunk. -/
def responseChunkWindowWord (width power run patterns src dst base : ℕ) (readChunk : ℕ → ℕ) : ℕ :=
  let start : ℤ := (base : ℤ) + (src : ℤ) * run - (dst : ℤ) * run
  let keep := fun k : ℕ => decide ((base + k) / run % patterns = dst)
  responseSignedChunkSlice width (2^power) readChunk start &&& responseChunkSelection width power keep

theorem responseChunkWindowWord_lane (width power run patterns src dst base : ℕ)
    (readChunk : ℕ → ℕ) (k : ℕ) (hk : k < 2^power) :
    responseWordLane width (responseChunkWindowWord width power run patterns src dst base readChunk) k =
      if (base + k) / run % patterns = dst then
        responseChunkStreamLane width (2^power) readChunk (responseWindowNeighbor run patterns (base + k) src)
      else 0 := by
  unfold responseChunkWindowWord
  let keep := decide ((base + k) / run % patterns = dst)
  have hKeep : responseWordLane width (responseChunkSelection width power
      (fun j => decide ((base + j) / run % patterns = dst))) k =
        if keep then 2^width - 1 else 0 := responseChunkSelection_lane _ _ _ _ hk
  rw [responseWordLane_mask width _ _ k keep hKeep]
  by_cases h : (base + k) / run % patterns = dst
  · have hs := responseWindowNeighbor_self (run := run) (patterns := patterns) (row := base + k)
    rw [h] at hs
    have hLe : dst * run ≤ base + k := by
      unfold responseWindowNeighbor at hs
      simp only [Nat.add_mul] at hs
      omega
    have he : (base : ℤ) + (src : ℤ) * run - (dst : ℤ) * run + (k : ℤ) =
        (responseWindowNeighbor run patterns (base + k) src : ℤ) := by
      rw [responseWindowNeighbor_move, h, Nat.cast_add, Nat.cast_sub hLe, Nat.cast_add,
        Nat.cast_mul, Nat.cast_mul]
      ring
    simp only [keep, h, decide_true, ite_true]
    rw [responseSignedChunkSlice_lane _ _ _ _ _ hk, he, ite_eq_left (Int.natCast_nonneg _),
      Int.toNat_natCast]
  · simp [keep, h]

end QMA1D

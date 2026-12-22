import QMA1D.ResponseRowPacking

/-! A local stencil term changes the pattern in one window of consecutive bits. -/

namespace QMA1D

/-- Replace a window digit, retaining the index of the period and the offset within its run. -/
def responseWindowNeighbor (run patterns row source : ℕ) : ℕ :=
  (row / (patterns * run) * patterns + source) * run + row % run

private theorem responseWindowNeighbor_div_run {run patterns row source : ℕ}
    (hRun : 0 < run) :
    responseWindowNeighbor run patterns row source / run =
      row / (patterns * run) * patterns + source := by
  unfold responseWindowNeighbor
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hRun]
  rw [Nat.div_eq_of_lt (Nat.mod_lt row hRun), Nat.zero_add]

theorem responseWindowNeighbor_mod_run {run patterns row source : ℕ} :
    responseWindowNeighbor run patterns row source % run = row % run := by
  unfold responseWindowNeighbor
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]

theorem responseWindowNeighbor_pattern {run patterns row source : ℕ}
    (hRun : 0 < run) (hSource : source < patterns) :
    responseWindowNeighbor run patterns row source / run % patterns = source := by
  rw [responseWindowNeighbor_div_run hRun, Nat.add_comm,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hSource]

theorem responseWindowNeighbor_lt {run patterns power row source : ℕ}
    (hRun : 0 < run) (hSource : source < patterns)
    (hRow : row < patterns * run * 2^power) :
    responseWindowNeighbor run patterns row source < patterns * run * 2^power := by
  have hp := Nat.div_lt_of_lt_mul hRow
  have hBlock := Nat.mul_le_mul_right patterns (Nat.succ_le_of_lt hp)
  have hStart : row / (patterns * run) * patterns + source < 2^power * patterns := by
    rw [Nat.succ_mul] at hBlock
    omega
  have hEnd := Nat.mul_le_mul_right run (Nat.succ_le_of_lt hStart)
  rw [Nat.succ_mul] at hEnd
  rw [show patterns * run * 2^power = 2^power * patterns * run by ac_rfl]
  unfold responseWindowNeighbor
  have hr := Nat.mod_lt row hRun
  omega

theorem responseWindowNeighbor_self {run patterns row : ℕ} :
    responseWindowNeighbor run patterns row (row / run % patterns) = row := by
  have hq : row / (patterns * run) = (row / run) / patterns := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
  have hmid : row / run / patterns * patterns + row / run % patterns = row / run := by
    simpa only [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div (row / run) patterns
  unfold responseWindowNeighbor
  rw [hq, hmid]
  simpa only [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div row run

theorem responseWindowNeighbor_move {run patterns row source : ℕ} :
    responseWindowNeighbor run patterns row source =
      row - (row / run % patterns) * run + source * run := by
  have h := responseWindowNeighbor_self (run := run) (patterns := patterns) (row := row)
  unfold responseWindowNeighbor at h ⊢
  simp only [Nat.add_mul] at h ⊢
  omega

/-- Pull all lanes having the source digit to the corresponding rows with the destination digit. -/
def responseRouteWindow (width run patterns power src dst word : ℕ) : ℕ :=
  let inputMask := responseWindowLaneMask width run patterns src power
  let outputMask := responseWindowLaneMask width run patterns dst power
  responseMoveSelectedWord width (src * run) (dst * run) word inputMask &&& outputMask

theorem responseRouteWindow_lane (width run patterns power src dst word row : ℕ)
    (hRun : 0 < run) (hSrc : src < patterns) (hDst : dst < patterns)
    (hRow : row < patterns * run * 2^power) :
    responseWordLane width (responseRouteWindow width run patterns power src dst word) row =
      if row / run % patterns = dst then
        responseWordLane width word (responseWindowNeighbor run patterns row src)
      else 0 := by
  unfold responseRouteWindow
  have hOutput := responseWindowLaneMask_lane width run patterns dst power row hRun hDst
  rw [responseWordLane_mask width _ _ row (decide (row / run % patterns = dst))]
  · by_cases h : row / run % patterns = dst
    · simp only [h, decide_true, ite_true]
      let tail := (row / (patterns * run) * patterns) * run + row % run
      have hDstRow : row = dst * run + tail := by
        have hSelf := responseWindowNeighbor_self (row := row) (run := run) (patterns := patterns)
        rw [h] at hSelf
        rw [← hSelf]
        unfold responseWindowNeighbor
        dsimp only [tail]
        rw [Nat.add_mul]
        ac_rfl
      have hSrcRow : responseWindowNeighbor run patterns row src = src * run + tail := by
        unfold responseWindowNeighbor
        dsimp only [tail]
        rw [Nat.add_mul]
        ac_rfl
      have hMove := responseMoveSelectedWord_lane width (src * run) (dst * run) word
        (responseWindowLaneMask width run patterns src power) tail
      rw [← hDstRow, ← hSrcRow] at hMove
      rw [hMove, responseWindowLaneMask_lane _ _ _ _ _ _ hRun hSrc,
        responseWindowNeighbor_pattern hRun hSrc, ite_eq_left
          ⟨responseWindowNeighbor_lt hRun hSrc hRow, rfl⟩,
        Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_mod _ _
    · simp [h]
  · simpa [hRow] using hOutput

end QMA1D

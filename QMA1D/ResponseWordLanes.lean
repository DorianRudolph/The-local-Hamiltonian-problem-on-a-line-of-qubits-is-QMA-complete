import Mathlib.Data.Nat.Bitwise

/-! Mask and shift fixed-width row lanes in a multirow witness word. -/

namespace QMA1D

/-- Extract a lane of width `width` bits, numbered from the least significant lane. -/
def responseWordLane (width word row : ℕ) : ℕ :=
  (word >>> (width * row)) % 2^width

theorem responseWordLane_and (width x y row : ℕ) :
    responseWordLane width (x &&& y) row =
      responseWordLane width x row &&& responseWordLane width y row := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [responseWordLane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_land]
  cases decide (i < width) <;> simp

/-- A mask lane containing either all ones or all zeroes keeps or clears the entire row. -/
theorem responseWordLane_mask (width word mask row : ℕ) (keep : Bool)
    (h : responseWordLane width mask row = if keep then 2^width - 1 else 0) :
    responseWordLane width (word &&& mask) row =
      if keep then responseWordLane width word row else 0 := by
  rw [responseWordLane_and, h]
  cases keep
  · simp
  · simp [Nat.and_two_pow_sub_one_eq_mod, responseWordLane]

theorem responseWordLane_shiftRight (width word offset row : ℕ) :
    responseWordLane width (word >>> (width * offset)) row =
      responseWordLane width word (offset + row) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [responseWordLane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  rw [Nat.mul_add, Nat.add_assoc]

/-- Shifting a word left by whole lanes preserves each lane at its new row index. -/
theorem responseWordLane_shiftLeft (width word offset row : ℕ) :
    responseWordLane width (word <<< (width * offset)) (offset + row) =
      responseWordLane width word row := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [responseWordLane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, Nat.mul_add, Nat.add_assoc]
  have h : width * offset ≤ width * offset + (width * row + i) := Nat.le_add_right _ _
  simp [h]

/-- Repeat a segment (2^power) times, doubling the word at each step. -/
def responseRepeatWord (span word : ℕ) : ℕ → ℕ
  | 0 => word
  | power + 1 =>
    let half := responseRepeatWord span word power
    half ||| (half <<< (span * 2^power))

theorem responseRepeatWord_bit (span word power i : ℕ) (hWord : word < 2^span) :
    (responseRepeatWord span word power).testBit i =
      (decide (i < span * 2^power) && word.testBit (i % span)) := by
  induction power generalizing i with
  | zero =>
    simp only [responseRepeatWord, pow_zero, Nat.mul_one]
    by_cases h : i < span
    · simp [h, Nat.mod_eq_of_lt h]
    · have hFalse := Nat.testBit_lt_two_pow
        (hWord.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_of_not_gt h)))
      simp [h, hFalse]
  | succ p ih =>
    simp only [responseRepeatWord, Nat.testBit_lor, Nat.testBit_shiftLeft, ih,
      Nat.pow_succ, ← Nat.mul_assoc]
    let d := span * 2^p
    change (decide (i < d) && word.testBit (i % span) ||
      (decide (d ≤ i) && (decide (i - d < d) && word.testBit ((i - d) % span)))) =
      (decide (i < d * 2) && word.testBit (i % span))
    by_cases h : i < d
    · have h₂ : i < d * 2 := by omega
      simp [h, h₂, Nat.not_le_of_lt h]
    · have hd : d ≤ i := Nat.le_of_not_gt h
      have h₂ : i - d < d ↔ i < d * 2 := by omega
      have hm : (i - d) % span = i % span := by
        calc
          _ = (i - d + span * 2^p) % span := (Nat.add_mul_mod_self_left _ _ _).symm
          _ = _ := by rw [show span * 2^p = d from rfl, Nat.sub_add_cancel hd]
      simp [h, hd, h₂, hm]

private theorem responseLane_bitIndex_lt {width row limit i : ℕ} (hi : i < width) :
    width * row + i < width * limit ↔ row < limit := by
  constructor
  · intro h
    by_contra! hRows
    have := Nat.mul_le_mul_left width hRows
    omega
  · intro h
    have hRows := Nat.mul_le_mul_left width (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hRows
    omega

private theorem responseLane_bitIndex_mod {width period row i : ℕ} (hp : 0 < period)
    (hi : i < width) : (width * row + i) % (width * period) = width * (row % period) + i := by
  have h := (responseLane_bitIndex_lt hi).2 (Nat.mod_lt row hp)
  conv_lhs => lhs; lhs; rw [← Nat.mod_add_div row period]
  rw [Nat.mul_add, add_right_comm, ← Nat.mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

/-- Every lane in the repeated word equals the corresponding lane of the original segment. -/
theorem responseWordLane_repeat (width period word power row : ℕ) (hp : 0 < period)
    (hWord : word < 2^(width * period)) :
    responseWordLane width (responseRepeatWord (width * period) word power) row =
      if row < period * 2^power then responseWordLane width word (row % period) else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [responseWordLane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    responseRepeatWord_bit _ _ _ _ hWord, Nat.mul_assoc]
  by_cases hi : i < width
  · simp only [responseLane_bitIndex_mod hp hi, responseLane_bitIndex_lt hi]
    split <;> simp [*]
  · split <;> simp [hi]

/-- The mask that keeps all lanes from `first` through `first + count - 1`. -/
def responseLaneRunMask (width first count : ℕ) : ℕ :=
  ((1 <<< (width * count)) - 1) <<< (width * first)

theorem responseLaneRunMask_eq (width first count : ℕ) :
    responseLaneRunMask width first count = (2^(width * count) - 1) <<< (width * first) := by
  simp only [responseLaneRunMask, Nat.shiftLeft_eq, Nat.one_mul]

theorem responseWordLane_runMask (width first count row : ℕ) :
    responseWordLane width (responseLaneRunMask width first count) row =
      if first ≤ row ∧ row < first + count then 2^width - 1 else 0 := by
  by_cases h : first ≤ row
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [responseLaneRunMask_eq, responseWordLane_shiftLeft]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [responseWordLane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one, Nat.le_add_right, true_and, Nat.add_lt_add_iff_left]
    by_cases hi : i < width
    · simp only [responseLane_bitIndex_lt hi]
      split <;> simp [*]
    · split <;> simp [hi]
  · have hlt : row < first := Nat.lt_of_not_ge h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [responseWordLane, responseLaneRunMask_eq, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, Nat.testBit_shiftLeft, h, false_and, ite_false]
    by_cases hi : i < width
    · have hbit := (responseLane_bitIndex_lt hi).2 hlt
      simp [hi, Nat.not_le_of_lt hbit]
    · simp [hi]

theorem responseLaneRunMask_lt {width first count period : ℕ} (h : first + count ≤ period) :
    responseLaneRunMask width first count < 2^(width * period) := by
  rw [responseLaneRunMask_eq, Nat.shiftLeft_eq]
  have hlt : 2^(width * count) - 1 < 2^(width * count) :=
    Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  calc
    _ < 2^(width * count) * 2^(width * first) :=
      Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos _)
    _ = 2^(width * (first + count)) := by rw [Nat.mul_add, pow_add, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left width h)

/-- A run of whole rows repeated in every segment of a word. -/
def responsePeriodicLaneMask (width period first count power : ℕ) : ℕ :=
  responseRepeatWord (width * period) (responseLaneRunMask width first count) power

theorem responsePeriodicLaneMask_lane (width period first count power row : ℕ)
    (hp : 0 < period) (hRun : first + count ≤ period) :
    responseWordLane width (responsePeriodicLaneMask width period first count power) row =
      if row < period * 2^power ∧ first ≤ row % period ∧ row % period < first + count
        then 2^width - 1 else 0 := by
  rw [responsePeriodicLaneMask, responseWordLane_repeat _ _ _ _ _ hp (responseLaneRunMask_lt hRun),
    responseWordLane_runMask]
  by_cases h : row < period * 2^power <;> simp [h]

/-- Mask the source lanes and translate them by a whole number of rows. -/
def responseMoveSelectedWord (width src dst word mask : ℕ) : ℕ :=
  if src ≤ dst then (word &&& mask) <<< (width * (dst - src))
  else (word &&& mask) >>> (width * (src - dst))

theorem responseMoveSelectedWord_lane (width src dst word mask k : ℕ) :
    responseWordLane width (responseMoveSelectedWord width src dst word mask) (dst + k) =
      responseWordLane width word (src + k) &&& responseWordLane width mask (src + k) := by
  by_cases h : src ≤ dst
  · rw [responseMoveSelectedWord, ite_eq_left h,
      show dst + k = (dst - src) + (src + k) by omega, responseWordLane_shiftLeft,
      responseWordLane_and]
  · rw [responseMoveSelectedWord, ite_eq_right h, responseWordLane_shiftRight,
      show (src - dst) + (dst + k) = src + k by omega, responseWordLane_and]

theorem responseWindowIndex_eq (n run patterns : ℕ) (hRun : 0 < run) (hp : 0 < patterns) :
    (n % (patterns * run)) / run = n / run % patterns := by
  have hd : n / run = (n % (patterns * run)) / run + patterns * (n / (patterns * run)) := by
    conv_lhs => lhs; rw [← Nat.mod_add_div n (patterns * run)]
    rw [Nat.mul_comm patterns run, Nat.mul_assoc, Nat.add_mul_div_left _ _ hRun]
  have hl : (n % (patterns * run)) / run < patterns := by
    apply Nat.div_lt_of_lt_mul
    rw [Nat.mul_comm run patterns]
    exact Nat.mod_lt _ (Nat.mul_pos hp hRun)
  rw [hd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]

/-- Select rows having a prescribed pattern in a consecutive window of physical bits.
For a window beginning at bit `low`, `run` is (2^low). -/
def responseWindowLaneMask (width run patterns pattern power : ℕ) : ℕ :=
  responsePeriodicLaneMask width (patterns * run) (pattern * run) run power

theorem responseWindowLaneMask_lane (width run patterns pattern power row : ℕ)
    (hRun : 0 < run) (hPattern : pattern < patterns) :
    responseWordLane width (responseWindowLaneMask width run patterns pattern power) row =
      if row < (patterns * run) * 2^power ∧ row / run % patterns = pattern
        then 2^width - 1 else 0 := by
  have hp := Nat.zero_lt_of_lt hPattern
  have hFit : pattern * run + run ≤ patterns * run := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hPattern)
  rw [responseWindowLaneMask, responsePeriodicLaneMask_lane _ _ _ _ _ _
    (Nat.mul_pos hp hRun) hFit]
  have hSel : (pattern * run ≤ row % (patterns * run) ∧
      row % (patterns * run) < pattern * run + run) ↔ row / run % patterns = pattern := by
    rw [← responseWindowIndex_eq row run patterns hRun hp, Nat.div_eq_iff hRun]
    omega
  simp only [hSel]

end QMA1D

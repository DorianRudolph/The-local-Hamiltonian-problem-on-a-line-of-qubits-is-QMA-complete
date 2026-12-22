import QMA1D.HNNExecutablePath

/-! The active label sweeps across one block, applying the nearest-neighbor gates in order. -/

namespace QMA1D

def hnnGateSweepConfiguration (width start t : ℕ) (j : ℕ) : HNNLabel :=
  if j < start then .dead
  else
    let k := j-start
    if k = t then .active
    else if k < t then
      if k = 0 then .dead else if k % 2 = 0 then .idle else .data
    else if 2*width ≤ k+1 then .unborn
    else if k % 2 = 0 then .data
    else .idle

def hnnGateSweepRule (width t : ℕ) : HNNRule :=
  if t = 0 then .startActive
  else if t % 2 = 1 then .gate
  else if t+2 = 2*width then .finishActive
  else .moveActive

theorem hnnGateSweep_initial (width : ℕ) :
    hnnGateSweepConfiguration width 0 0 = hnnInitialConfiguration width := by
  funext j
  simp [hnnGateSweepConfiguration, hnnInitialConfiguration]

private theorem hnnGateSweep_fromPair (width start t : ℕ) (hw : 2 ≤ width) (ht : t+1 < 2*width) :
    (hnnGateSweepConfiguration width start t (start+t),
      hnnGateSweepConfiguration width start t (start+t+1)) = (hnnGateSweepRule width t).rewrite.fromPair := by
  have hFirst : ¬start+t < start := by omega
  have hNext : ¬start+t+1 < start := by omega
  have hIndex : start+t+1-start = t+1 := by omega
  have hDifferent : t+1 ≠ t := by omega
  have hLess : ¬t+1 < t := by omega
  simp only [hnnGateSweepConfiguration, hFirst, hNext, ite_false, Nat.add_sub_cancel_left,
    hIndex, ite_true, hDifferent, hLess, hnnGateSweepRule]
  by_cases h0 : t = 0
  · subst t
    have hFar : ¬2*width ≤ 2 := by omega
    simp [HNNRule.rewrite, hFar]
  · by_cases hOdd : t % 2 = 1
    · have hNextEven : (t+1)%2 = 0 := by omega
      have hFar : ¬ 2*width ≤ t+1+1 := by omega
      simp [HNNRule.rewrite, h0, hOdd, hNextEven, hFar]
    · have hNextOdd : ¬(t+1)%2 = 0 := by omega
      by_cases hLast : t+2 = 2*width
      · have hNear : 2*width ≤ t+1+1 := by omega
        simp [HNNRule.rewrite, h0, hOdd, hLast, hNear]
      · have hFar : ¬ 2*width ≤ t+1+1 := by omega
        simp [HNNRule.rewrite, h0, hOdd, hLast, hNextOdd, hFar]

private theorem hnnGateSweep_toPair (width start t : ℕ) (ht : t+1 < 2*width) :
    (hnnGateSweepConfiguration width start (t+1) (start+t),
      hnnGateSweepConfiguration width start (t+1) (start+t+1)) = (hnnGateSweepRule width t).rewrite.toPair := by
  have hFirst : ¬start+t < start := by omega
  have hNext : ¬start+t+1 < start := by omega
  have hIndex : start+t+1-start = t+1 := by omega
  have hDifferent : t ≠ t+1 := by omega
  simp only [hnnGateSweepConfiguration, hFirst, hNext, ite_false, Nat.add_sub_cancel_left,
    hIndex, ite_true, hDifferent, Nat.lt_succ_self, hnnGateSweepRule]
  by_cases h0 : t = 0
  · simp [HNNRule.rewrite, h0]
  · by_cases hOdd : t % 2 = 1
    · have hEven : ¬t % 2 = 0 := by omega
      simp [HNNRule.rewrite, h0, hOdd, hEven]
    · have hEven : t % 2 = 0 := by omega
      by_cases hLast : t+2 = 2*width <;>
        simp [HNNRule.rewrite, h0, hOdd, hLast, hEven]

theorem hnnGateSweep_rewrite (width start t : ℕ) (ht : t+1 < 2*width) :
    hnnRewriteAt (hnnGateSweepConfiguration width start t) (start+t) (hnnGateSweepRule width t).rewrite.toPair =
      hnnGateSweepConfiguration width start (t+1) := by
  funext j
  have hPair := hnnGateSweep_toPair width start t ht
  by_cases h : j = start+t
  · subst j
    exact (hnnRewriteAt_left _ _ _).trans (congrArg Prod.fst hPair).symm
  · by_cases h' : j = (start+t)+1
    · subst j
      exact (hnnRewriteAt_right _ _ _).trans (congrArg Prod.snd hPair).symm
    · rw [hnnRewriteAt_other _ _ _ h h']
      by_cases hStart : j < start
      · simp [hnnGateSweepConfiguration, hStart]
      · have hT : j-start ≠ t := by omega
        have hT' : j-start ≠ t+1 := by omega
        have hLt : j-start < t ↔ j-start < t+1 := by omega
        simp only [hnnGateSweepConfiguration, hStart, ite_false, hT, hT', hLt]

private theorem hnnGateSweep_atBond (width round t : ℕ) (hw : 2 ≤ width) (ht : t+1 < 2*width) :
    (hnnGateSweepRule width t).atBond width (2*width*round+t) = true := by
  have hStartEven : (2*width*round)%2 = 0 := by
    rw [Nat.mul_assoc, Nat.mul_mod_right]
  have hEven : (2*width*round+t)%2 = t%2 := by
    rw [Nat.add_mod, hStartEven, zero_add, Nat.mod_mod]
  have hMod (k : ℕ) : (2*width*round+t+k) % (2*width) = (t+k) % (2*width) := by
    rw [Nat.add_assoc, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
  have hMod₀ : (2*width*round+t)%(2*width) = t := by
    simpa only [add_zero, Nat.mod_eq_of_lt (by omega : t < 2*width)] using hMod 0
  have hMod₁ : (2*width*round+t+1)%(2*width) = t+1 := by rw [hMod, Nat.mod_eq_of_lt ht]
  have hMod₂ : (2*width*round+t+2)%(2*width) = 0 ↔ t+2 = 2*width := by
    rw [hMod]
    by_cases h : t+2 = 2*width
    · simp [h]
    · rw [Nat.mod_eq_of_lt (by omega : t+2 < 2*width)]
      simp [h]
  unfold hnnGateSweepRule
  by_cases h0 : t = 0
  · simp [h0, HNNRule.atBond, hnnBondPosition, hStartEven]
  · by_cases hOdd : t%2 = 1
    · simp [h0, hOdd, HNNRule.atBond, hnnBondPosition, hEven, hMod₁]
    · have he : t%2 = 0 := by omega
      by_cases hLast : t+2 = 2*width <;>
        simp [h0, hOdd, hLast, HNNRule.atBond, hnnBondPosition, hEven, he, hMod₀, hMod₂]

/-- Every gate-sweep transition is an applicable rule of the local computation. -/
theorem hnnGateSweep_step (width round length t : ℕ) (hw : 2 ≤ width)
    (ht : t+1 < 2*width) (hLength : 2*width*(round+1) ≤ length) :
    (hnnGateSweepRule width t).forwardApplicable width length
      (hnnGateSweepConfiguration width (2*width*round) t) (2*width*round+t) := by
  have hIndex : 2*width*round+t+1 < length := by
    rw [Nat.mul_succ] at hLength
    omega
  refine ⟨hIndex, hnnGateSweep_atBond width round t hw ht,
    hnnGateSweep_fromPair width _ t hw ht, ?_, ?_⟩
  all_goals
    intro x h
    unfold hnnGateSweepRule at h
    (repeat' split at h) <;> simp [HNNRule.rewrite] at h

end QMA1D

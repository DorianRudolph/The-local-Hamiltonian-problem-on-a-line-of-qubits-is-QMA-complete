import QMA1D.HNNForwardUniqueness

/-! Reversing the chain interchanges the left and right conventions of the clock. -/

namespace QMA1D

def HNNLabel.reverse : HNNLabel → HNNLabel
  | .dead => .unborn
  | .unborn => .dead
  | x => x

def HNNBondPosition.reverse : HNNBondPosition → HNNBondPosition
  | .firstPair => .lastPair
  | .lastPair => .firstPair
  | pos => pos

def HNNRule.reverse : HNNRule → HNNRule
  | .startActive => .finishActive
  | .finishActive => .startActive
  | .moveFirst => .moveLast
  | .moveLast => .moveFirst
  | .createBoundaryPusher => .removeBoundaryPusher
  | .removeBoundaryPusher => .createBoundaryPusher
  | .createInteriorPusher => .removeInteriorPusher
  | .removeInteriorPusher => .createInteriorPusher
  | r => r

@[simp] theorem hnnLabel_reverse_reverse (x : HNNLabel) : x.reverse.reverse = x := by cases x <;> rfl

@[simp] theorem hnnRule_reverse_reverse (r : HNNRule) : r.reverse.reverse = r := by cases r <;> rfl

def hnnReversePair (p : HNNPair) : HNNPair := (p.2.reverse,p.1.reverse)

theorem hnnRule_reverse_pairs (r : HNNRule) :
    r.reverse.rewrite.fromPair = hnnReversePair r.rewrite.toPair ∧
      r.reverse.rewrite.toPair = hnnReversePair r.rewrite.fromPair := by
  cases r <;> decide

theorem hnnRule_reverse_guards (r : HNNRule) :
    r.reverse.rewrite.leftGuard = r.rewrite.rightGuard.map HNNLabel.reverse ∧
      r.reverse.rewrite.rightGuard = r.rewrite.leftGuard.map HNNLabel.reverse := by
  cases r <;> decide

private theorem hnnAllowedPair_reverse (pos : HNNBondPosition) (p : HNNPair) :
    hnnAllowedPair pos.reverse (hnnReversePair p) = hnnAllowedPair pos p := by
  rcases p with ⟨a,b⟩
  cases pos <;> cases a <;> cases b <;> rfl

private theorem mod_zero_iff_of_add_dvd {m a b : ℕ} (h : m ∣ a+b) :
    a%m = 0 ↔ b%m = 0 := by
  simp only [← Nat.dvd_iff_mod_eq_zero]
  exact ⟨fun ha => (Nat.dvd_add_iff_right ha).mpr h, fun hb => (Nat.dvd_add_iff_left hb).mpr h⟩

theorem hnnBondPosition_reverse (width rounds i : ℕ) (hw : 2 ≤ width)
    (hi : i+1 < 2*width*rounds) :
    hnnBondPosition width (2*width*rounds-2-i) = (hnnBondPosition width i).reverse := by
  let length := 2*width*rounds
  let j := length-2-i
  have hSum : j+2+i = length := by dsimp only [j]; omega
  have hDiv : 2*width ∣ length := ⟨rounds,rfl⟩
  have hp : (j%2) = i%2 := by
    have hEven : 2 ∣ length := ⟨width*rounds, Nat.mul_assoc ..⟩
    have h := mod_zero_iff_of_add_dvd (m := 2) (a := j+2) (b := i) (by rwa [hSum])
    omega
  have hFirst : (j+2)%(2*width) = 0 ↔ i%(2*width) = 0 :=
    mod_zero_iff_of_add_dvd (by rwa [hSum])
  have hLast : j%(2*width) = 0 ↔ (i+2)%(2*width) = 0 :=
    mod_zero_iff_of_add_dvd (by rwa [show j+(i+2) = length by omega])
  have hDivider : (j+1)%(2*width) = 0 ↔ (i+1)%(2*width) = 0 :=
    mod_zero_iff_of_add_dvd (by rwa [show j+1+(i+1) = length by omega])
  have hExclusive : ¬ (i%(2*width) = 0 ∧ (i+2)%(2*width) = 0) := by
    rintro ⟨ha,hb⟩
    have h := (mod_zero_iff_of_add_dvd (Nat.dvd_of_mod_eq_zero hb)).mp ha
    rw [Nat.mod_eq_of_lt (by omega : 2 < 2*width)] at h
    contradiction
  change hnnBondPosition width j = (hnnBondPosition width i).reverse
  simp only [hnnBondPosition, hp, hFirst, hLast, hDivider]
  by_cases he : i%2 = 0
  · by_cases hf : i%(2*width) = 0
    · have hl : ¬(i+2)%(2*width) = 0 := fun h => hExclusive ⟨hf,h⟩
      simp [he,hf,hl,HNNBondPosition.reverse]
    · by_cases hl : (i+2)%(2*width) = 0 <;> simp [he,hf,hl,HNNBondPosition.reverse]
  · by_cases hb : (i+1)%(2*width) = 0 <;> simp [he,hb,HNNBondPosition.reverse]

def hnnReverseConfiguration (length : ℕ) (c : ℕ → HNNLabel) : ℕ → HNNLabel :=
  fun i => (c (length-1-i)).reverse

theorem hnnReverseConfiguration_allowed {width rounds : ℕ} {c : ℕ → HNNLabel}
    (hw : 2 ≤ width) (h : HNNLocallyAllowed width (2*width*rounds) c) :
    HNNLocallyAllowed width (2*width*rounds) (hnnReverseConfiguration (2*width*rounds) c) := by
  let length := 2*width*rounds
  have hLeft (x : HNNLabel) : hnnLeftAllowed x.reverse = hnnRightAllowed x := by cases x <;> rfl
  have hRight (x : HNNLabel) : hnnRightAllowed x.reverse = hnnLeftAllowed x := by cases x <;> rfl
  refine ⟨by simpa only [hnnReverseConfiguration, Nat.sub_zero, hLeft] using h.2.1, ?_, ?_⟩
  · simpa only [hnnReverseConfiguration, Nat.sub_self, hRight] using h.1
  · intro j hj
    let i := length-2-j
    have hi : i+1 < length := by dsimp only [i]; omega
    have hPos := hnnBondPosition_reverse width rounds i hw hi
    have hRev : length-2-i = j := by dsimp only [i]; omega
    have hR : length-1-j = i+1 := by dsimp only [i]; omega
    have hL : length-1-(j+1) = i := by dsimp only [i]; omega
    change hnnBondPosition width (length-2-i) = _ at hPos
    rw [hRev] at hPos
    change hnnAllowedPair (hnnBondPosition width j)
      ((c (length-1-j)).reverse,(c (length-1-(j+1))).reverse) = true
    rw [hPos,hR,hL]
    exact (hnnAllowedPair_reverse (hnnBondPosition width i) (c i,c (i+1))).trans (h.2.2 i hi)

private theorem hnnRuleAtPosition_reverse (r : HNNRule) (pos : HNNBondPosition) :
    hnnRuleAtPosition r.reverse pos.reverse = hnnRuleAtPosition r pos := by
  cases r <;> cases pos <;> rfl

theorem hnnRule_reverse_involutive : Function.Involutive HNNRule.reverse := by
  intro r
  cases r <;> rfl

def HNNRule.backwardApplicable (r : HNNRule) (width length : ℕ) (c : ℕ → HNNLabel) (i : ℕ) : Prop :=
  i+1 < length ∧ r.atBond width i = true ∧ (c i,c (i+1)) = r.rewrite.toPair ∧
    (∀ x, r.rewrite.leftGuard = some x → 0 < i ∧ c (i-1) = x) ∧
    (∀ x, r.rewrite.rightGuard = some x → i+2 < length ∧ c (i+2) = x)

theorem hnnBackwardApplicable_reverse {width rounds i : ℕ} {c : ℕ → HNNLabel} {r : HNNRule}
    (hw : 2 ≤ width) (h : r.backwardApplicable width (2*width*rounds) c i) :
    r.reverse.forwardApplicable width (2*width*rounds) (hnnReverseConfiguration (2*width*rounds) c)
      (2*width*rounds-2-i) := by
  let length := 2*width*rounds
  let j := length-2-i
  obtain ⟨hi, hPos, hPair, hLeft, hRight⟩ := h
  have hI : i+1 < length := hi
  change r.reverse.forwardApplicable width length (hnnReverseConfiguration length c) j
  refine ⟨by dsimp only [j]; omega, ?_, ?_, ?_, ?_⟩
  · rw [← hnnRule_atPosition, hnnBondPosition_reverse width rounds i hw hi,
      hnnRuleAtPosition_reverse, hnnRule_atPosition]
    exact hPos
  · have hJ : length-1-j = i+1 := by dsimp only [j]; omega
    have hJ' : length-1-(j+1) = i := by dsimp only [j]; omega
    simp only [hnnReverseConfiguration, hJ, hJ', (hnnRule_reverse_pairs r).1]
    exact congrArg hnnReversePair hPair
  · intro x hx
    rw [(hnnRule_reverse_guards r).1] at hx
    obtain ⟨y, hy, hx'⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨hSize, hLabel⟩ := hRight y hy
    have hSite : length-1-(j-1) = i+2 := by dsimp only [j]; omega
    refine ⟨by dsimp only [j]; omega, ?_⟩
    simp only [hnnReverseConfiguration, hSite, hLabel, hx']
  · intro x hx
    rw [(hnnRule_reverse_guards r).2] at hx
    obtain ⟨y, hy, hx'⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨hSize, hLabel⟩ := hLeft y hy
    have hSite : length-1-(j+2) = i-1 := by dsimp only [j]; omega
    refine ⟨by dsimp only [j]; omega, ?_⟩
    simp only [hnnReverseConfiguration, hSite, hLabel, hx']

/-- Every zero-penalty configuration has at most one applicable backward rule. -/
theorem hnnBackwardApplicable_unique {width rounds i j : ℕ} {c : ℕ → HNNLabel} {r s : HNNRule}
    (hw : 2 ≤ width) (h : HNNLocallyAllowed width (2*width*rounds) c)
    (hr : r.backwardApplicable width (2*width*rounds) c i)
    (hs : s.backwardApplicable width (2*width*rounds) c j) : i = j ∧ r = s := by
  have hr' := hnnBackwardApplicable_reverse hw hr
  have hs' := hnnBackwardApplicable_reverse hw hs
  have hR := hnnReverseConfiguration_allowed hw h
  rw [Nat.mul_assoc] at hr' hs' hR
  have hMatches := hnnForwardApplicable_unique hR hr' hs'
  exact ⟨by have := hMatches.1; have := hr.1; have := hs.1; rw [Nat.mul_assoc] at *; omega,
    hnnRule_reverse_involutive.injective hMatches.2⟩

end QMA1D

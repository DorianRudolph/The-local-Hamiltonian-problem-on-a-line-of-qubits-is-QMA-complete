import QMA1D.HNNClockRank

/-! Phase restrictions for the forward computation rules. -/

namespace QMA1D

theorem hnnPairPhase_before_right_data : ∀ a b : HNNLabel,
    hnnWithinLabelsAllowed (a,b) = true → (b = .dead ∨ b = .data) → hnnPairPhase (a,b) ≤ 1 := by
  decide

theorem hnnNoMarker_of_phase_jump {width k : ℕ} {c : ℕ → HNNLabel}
    (h : HNNLocallyAllowed width (2*k) c) {t : ℕ} (ht : t+1 < k)
    (hLow : hnnConfigurationPhase c t ≤ 1) (hHigh : 3 ≤ hnnConfigurationPhase c (t+1)) :
    ∀ q < 2*k, (c q).isMarker ≠ true := by
  intro q hq hMarker
  have hPhase := hnnLocallyAllowed_marker_phase h hq hMarker
  by_cases hBefore : q/2 ≤ t
  · have hh := hnnConfigurationPhase_monotone h hBefore (by omega : t < k)
    omega
  · have hh := hnnConfigurationPhase_monotone h (by omega : t+1 ≤ q/2) (by omega : q/2 < k)
    omega

def HNNRule.movesReadyQubit : HNNRule → Bool
  | .moveFirst | .moveMiddle | .moveLast | .moveOnly => true
  | _ => false

private theorem hnnRule_ready_data {r : HNNRule} (h : r.movesReadyQubit = true) :
    r.changesDivider = false ∧
      r.rewrite.fromPair.1 = .data ∧ (r.rewrite.fromPair.2 = .idle ∨ r.rewrite.fromPair.2 = .unborn) ∧
      (r.rewrite.leftGuard = some .dead ∨ r.rewrite.leftGuard = some .data) := by
  cases r <;> simp [HNNRule.movesReadyQubit, HNNRule.changesDivider, HNNRule.rewrite] at h ⊢

private theorem hnnReadyRule_phase_jump {width k i : ℕ} {c : ℕ → HNNLabel} (r : HNNRule)
    (h : HNNLocallyAllowed width (2*k) c) (hApplic : r.forwardApplicable width (2*k) c i)
    (hReady : r.movesReadyQubit = true) :
    0 < i/2 ∧ i % 2 = 0 ∧ i/2 < k ∧ hnnConfigurationPhase c (i/2-1) ≤ 1 ∧
      hnnConfigurationPhase c (i/2) = 3 := by
  obtain ⟨hEven, hDataL, hDataR, hGuard⟩ := hnnRule_ready_data hReady
  obtain ⟨hi, hPos, hPair, hLeft, _⟩ := hApplic
  have hParity := hnnRule_bond_parity r width i hPos
  rw [hEven, Bool.toNat_false] at hParity
  have hL : 0 < i ∧ (c (i-1) = .dead ∨ c (i-1) = .data) := by
    rcases hGuard with hd | hd
    · exact ⟨(hLeft _ hd).1, Or.inl (hLeft _ hd).2⟩
    · exact ⟨(hLeft _ hd).1, Or.inr (hLeft _ hd).2⟩
  have hIdx : 2*(i/2-1)+1 = i-1 := by omega
  have hI : 2*(i/2)=i := by omega
  have hLpos : 2*(i/2-1)+1 < 2*k := by omega
  have hPrev := hnnWithinLabelsAllowed_of_bond width (2*(i/2-1)) _ (by omega)
    (h.2.2 (2*(i/2-1)) hLpos)
  have hPrevPhase := hnnPairPhase_before_right_data _ _ hPrev (by rw [hIdx]; exact hL.2)
  refine ⟨by omega, hParity, by omega, hPrevPhase, ?_⟩
  have hL : c i = .data := (congrArg Prod.fst hPair).trans hDataL
  have hR : c (i+1) = r.rewrite.fromPair.2 := congrArg Prod.snd hPair
  rw [hnnConfigurationPhase, hI, hL, hR]
  rcases hDataR with hDataR | hDataR <;> rw [hDataR] <;> rfl

theorem hnnReadyRule_position_unique {width k i j : ℕ} {c : ℕ → HNNLabel}
    {r s : HNNRule} (h : HNNLocallyAllowed width (2*k) c)
    (hr : r.forwardApplicable width (2*k) c i) (hs : s.forwardApplicable width (2*k) c j)
    (hReadyR : r.movesReadyQubit = true) (hReadyS : s.movesReadyQubit = true) : i = j := by
  obtain ⟨hi, he, hiK, hiLow, hiHigh⟩ := hnnReadyRule_phase_jump r h hr hReadyR
  obtain ⟨hj, he', hjK, hjLow, hjHigh⟩ := hnnReadyRule_phase_jump s h hs hReadyS
  rcases lt_trichotomy i j with hij | hij | hij
  · have hMono := hnnConfigurationPhase_monotone h (by omega : i/2 ≤ j/2-1)
      (by omega : j/2-1 < k)
    omega
  · exact hij
  · have hMono := hnnConfigurationPhase_monotone h (by omega : j/2 ≤ i/2-1)
      (by omega : i/2-1 < k)
    omega

theorem hnnReadyRule_no_marker {width k i : ℕ} {c : ℕ → HNNLabel} {r : HNNRule}
    (h : HNNLocallyAllowed width (2*k) c) (hr : r.forwardApplicable width (2*k) c i)
    (hReady : r.movesReadyQubit = true) : ∀ q < 2*k, (c q).isMarker ≠ true := by
  obtain ⟨hi, _, hiK, hPrev, hCur⟩ := hnnReadyRule_phase_jump r h hr hReady
  exact hnnNoMarker_of_phase_jump h (t := i/2-1) (by omega) hPrev (by rwa [show i/2-1+1 = i/2 by omega, hCur])

private theorem hnnInteriorPusher_phase_jump {width k i : ℕ} {c : ℕ → HNNLabel}
    (h : HNNLocallyAllowed width (2*k) c)
    (hr : HNNRule.createInteriorPusher.forwardApplicable width (2*k) c i) :
    i/2+1 < k ∧ hnnConfigurationPhase c (i/2) ≤ 1 ∧ hnnConfigurationPhase c (i/2+1) = 4 := by
  obtain ⟨hi, hPos, hPair, _, hRight⟩ := hr
  have hParity : i % 2 = 1 := hnnRule_bond_parity _ _ _ hPos
  obtain ⟨hi₂, hUnborn⟩ := hRight .unborn rfl
  have hData : c i = .data := congrArg Prod.fst hPair
  have hNext : c (i+1) = .unborn := congrArg Prod.snd hPair
  have hiL : 2*(i/2)+1 = i := by omega
  have hiR : 2*(i/2+1) = i+1 := by omega
  have hPairLeft := hnnWithinLabelsAllowed_of_bond width (2*(i/2)) _ (by omega)
    (h.2.2 (2*(i/2)) (by omega))
  have hLow := hnnPairPhase_before_right_data _ _ hPairLeft (Or.inr (by rwa [hiL]))
  refine ⟨by omega, hLow, ?_⟩
  rw [hnnConfigurationPhase, hiR, hNext, hUnborn]
  rfl

theorem hnnInteriorPusher_no_marker {width k i : ℕ} {c : ℕ → HNNLabel}
    (h : HNNLocallyAllowed width (2*k) c)
    (hr : HNNRule.createInteriorPusher.forwardApplicable width (2*k) c i) :
    ∀ q < 2*k, (c q).isMarker ≠ true := by
  obtain ⟨ht, hLow, hHigh⟩ := hnnInteriorPusher_phase_jump h hr
  exact hnnNoMarker_of_phase_jump h ht hLow (by omega)

theorem hnnInteriorPusher_position_unique {width k i j : ℕ} {c : ℕ → HNNLabel}
    (h : HNNLocallyAllowed width (2*k) c)
    (hr : HNNRule.createInteriorPusher.forwardApplicable width (2*k) c i)
    (hs : HNNRule.createInteriorPusher.forwardApplicable width (2*k) c j) : i = j := by
  have he : i%2 = 1 := hnnRule_bond_parity _ _ _ hr.2.1
  have he' : j%2 = 1 := hnnRule_bond_parity _ _ _ hs.2.1
  obtain ⟨hi, hLow, hHigh⟩ := hnnInteriorPusher_phase_jump h hr
  obtain ⟨hj, hLow', hHigh'⟩ := hnnInteriorPusher_phase_jump h hs
  rcases lt_trichotomy i j with hij | hij | hij
  · have hMono := hnnConfigurationPhase_monotone h (by omega : i/2+1 ≤ j/2) (by omega : j/2 < k)
    omega
  · exact hij
  · have hMono := hnnConfigurationPhase_monotone h (by omega : j/2+1 ≤ i/2) (by omega : i/2 < k)
    omega

theorem hnnInteriorPusher_excludes_readyRule {width k i j : ℕ} {c : ℕ → HNNLabel} {r : HNNRule}
    (h : HNNLocallyAllowed width (2*k) c)
    (hr : HNNRule.createInteriorPusher.forwardApplicable width (2*k) c i)
    (hs : r.forwardApplicable width (2*k) c j) (hReady : r.movesReadyQubit = true) : False := by
  obtain ⟨hi, hLow, hHigh⟩ := hnnInteriorPusher_phase_jump h hr
  obtain ⟨_, _, hj, _, hPhase⟩ := hnnReadyRule_phase_jump r h hs hReady
  by_cases hLe : j/2 ≤ i/2
  · have hMono := hnnConfigurationPhase_monotone h hLe (by omega : i/2 < k)
    omega
  · have hMono := hnnConfigurationPhase_monotone h (by omega : i/2+1 ≤ j/2) hj
    omega

def hnnRuleAtPosition (r : HNNRule) (pos : HNNBondPosition) : Bool :=
  let withinPair := pos == .interiorPair || pos == .firstPair || pos == .lastPair
  let divider := pos == .interiorDivider || pos == .blockDivider
  match r with
  | .gate => pos == .interiorDivider
  | .moveActive => pos == .interiorPair
  | .startActive => pos == .firstPair
  | .finishActive => pos == .lastPair
  | .moveFirst => pos == .interiorPair || pos == .lastPair
  | .moveMiddle | .moveOnly | .pushIdle => withinPair
  | .moveLast => pos == .firstPair || pos == .interiorPair
  | .createBoundaryPusher | .removeBoundaryPusher => pos == .blockDivider
  | .createInteriorPusher | .removeInteriorPusher => pos == .interiorDivider
  | .pushData => divider

theorem hnnRule_atPosition (r : HNNRule) (width i : ℕ) :
    hnnRuleAtPosition r (hnnBondPosition width i) = r.atBond width i := by
  by_cases he : i % 2 = 0
  · by_cases hf : i % (2*width) = 0
    · cases r <;> simp [hnnRuleAtPosition, HNNRule.atBond, hnnBondPosition, he, hf]
    · by_cases hl : (i+2) % (2*width) = 0 <;>
        cases r <;> simp [hnnRuleAtPosition, HNNRule.atBond, hnnBondPosition, he, hf, hl]
  · have ho : i % 2 = 1 := by omega
    by_cases hb : (i+1) % (2*width) = 0 <;>
      cases r <;> simp [hnnRuleAtPosition, HNNRule.atBond, hnnBondPosition, ho, hb]

private def hnnGuardConflict (x y : Option HNNLabel) : Bool :=
  match x, y with
  | some a, some b => a != b
  | _, _ => false

private theorem hnnGuardConflict_false_of_same_label {a b : Option HNNLabel} {x : HNNLabel}
    (ha : ∀ q, a = some q → x = q) (hb : ∀ q, b = some q → x = q) :
    hnnGuardConflict a b = false := by
  cases a with
  | none => rfl
  | some a =>
    cases b with
    | none => rfl
    | some b =>
      have h : a = b := (ha a rfl).symm.trans (hb b rfl)
      simp [hnnGuardConflict, h]

private theorem hnnSamePosition_rule_table : ∀ r s pos,
    hnnRuleAtPosition r pos = true → hnnRuleAtPosition s pos = true →
    r.rewrite.fromPair = s.rewrite.fromPair →
    r = s ∨ hnnGuardConflict r.rewrite.leftGuard s.rewrite.leftGuard = true ∨
      hnnGuardConflict r.rewrite.rightGuard s.rewrite.rightGuard = true := by
  decide

theorem hnnRule_unique_at_position {width length i : ℕ} {c : ℕ → HNNLabel} {r s : HNNRule}
    (hr : r.forwardApplicable width length c i) (hs : s.forwardApplicable width length c i) : r = s := by
  obtain ⟨_, hRpos, hRfrom, hRl, hRr⟩ := hr
  obtain ⟨_, hSpos, hSfrom, hSl, hSr⟩ := hs
  have hL : hnnGuardConflict r.rewrite.leftGuard s.rewrite.leftGuard = false :=
    hnnGuardConflict_false_of_same_label
      (fun q hq => (hRl q hq).2) (fun q hq => (hSl q hq).2)
  have hR : hnnGuardConflict r.rewrite.rightGuard s.rewrite.rightGuard = false :=
    hnnGuardConflict_false_of_same_label
      (fun q hq => (hRr q hq).2) (fun q hq => (hSr q hq).2)
  have h := hnnSamePosition_rule_table r s (hnnBondPosition width i)
    (by rwa [hnnRule_atPosition]) (by rwa [hnnRule_atPosition]) (hRfrom.symm.trans hSfrom)
  simpa only [hL, hR, Bool.false_eq_true, or_false] using h

private def hnnRuleSourceMarker (r : HNNRule) : Option ℕ :=
  if r.rewrite.fromPair.1.isMarker then some 0
  else if r.rewrite.fromPair.2.isMarker then some 1 else none

private theorem hnnRule_sourceMarker_cases (r : HNNRule) :
    hnnRuleSourceMarker r = some 0 ∨ hnnRuleSourceMarker r = some 1 ∨
      r.movesReadyQubit = true ∨ r = .createInteriorPusher := by
  cases r <;> decide

private theorem hnnRule_leftMarker (r : HNNRule) (h : hnnRuleSourceMarker r = some 0) :
    r.rewrite.fromPair.1.isMarker = true := by
  cases r <;> first | decide | (simp [hnnRuleSourceMarker, HNNRule.rewrite, HNNLabel.isMarker] at h)

private theorem hnnRule_rightMarker (r : HNNRule) (h : hnnRuleSourceMarker r = some 1) :
    r.rewrite.fromPair.2 = .pusher ∧ r.rewrite.fromPair.1 ≠ .dead := by
  cases r <;> first | decide | (simp [hnnRuleSourceMarker, HNNRule.rewrite, HNNLabel.isMarker] at h)

private theorem hnnRule_leftPusher_guard (r : HNNRule) (h : r.rewrite.fromPair.1 = .pusher) :
    r.rewrite.leftGuard = some .dead := by
  cases r <;> first | decide | (simp [HNNRule.rewrite] at h)

private theorem hnnMarkerRules_position_unique {width k i j : ℕ} {c : ℕ → HNNLabel} {r s : HNNRule}
    (hLocal : HNNLocallyAllowed width (2*k) c)
    (hr : r.forwardApplicable width (2*k) c i) (hs : s.forwardApplicable width (2*k) c j)
    (hrMark : hnnRuleSourceMarker r = some 0 ∨ hnnRuleSourceMarker r = some 1)
    (hsMark : hnnRuleSourceMarker s = some 0 ∨ hnnRuleSourceMarker s = some 1) : i = j := by
  have hRi : c i = r.rewrite.fromPair.1 := congrArg Prod.fst hr.2.2.1
  have hRi' : c (i+1) = r.rewrite.fromPair.2 := congrArg Prod.snd hr.2.2.1
  have hSj : c j = s.rewrite.fromPair.1 := congrArg Prod.fst hs.2.2.1
  have hSj' : c (j+1) = s.rewrite.fromPair.2 := congrArg Prod.snd hs.2.2.1
  have hi := hr.1
  have hj := hs.1
  rcases hrMark with hrL | hrR <;> rcases hsMark with hsL | hsR
  · exact hnnLocallyAllowed_marker_unique hLocal (by omega) (by omega)
      (by rw [hRi]; exact hnnRule_leftMarker r hrL) (by rw [hSj]; exact hnnRule_leftMarker s hsL)
  · obtain ⟨hPusher, hSNotDead⟩ := hnnRule_rightMarker s hsR
    have hAt : i = j+1 := hnnLocallyAllowed_marker_unique hLocal (by omega) hj
      (by rw [hRi]; exact hnnRule_leftMarker r hrL) (by simp [hSj',hPusher,HNNLabel.isMarker])
    have hRPusher : r.rewrite.fromPair.1 = .pusher := hRi.symm.trans (hAt ▸ hSj'.trans hPusher)
    have hDead := (hr.2.2.2.1 .dead (hnnRule_leftPusher_guard r hRPusher)).2
    rw [show i-1 = j by omega, hSj] at hDead
    exact (hSNotDead hDead).elim
  · obtain ⟨hPusher, hRNotDead⟩ := hnnRule_rightMarker r hrR
    have hAt : i+1 = j := hnnLocallyAllowed_marker_unique hLocal hi (by omega)
      (by simp [hRi',hPusher,HNNLabel.isMarker]) (by rw [hSj]; exact hnnRule_leftMarker s hsL)
    have hSPusher : s.rewrite.fromPair.1 = .pusher := hSj.symm.trans (hAt ▸ hRi'.trans hPusher)
    have hDead := (hs.2.2.2.1 .dead (hnnRule_leftPusher_guard s hSPusher)).2
    rw [show j-1 = i by omega, hRi] at hDead
    exact (hRNotDead hDead).elim
  · obtain ⟨hR, _⟩ := hnnRule_rightMarker r hrR
    obtain ⟨hS, _⟩ := hnnRule_rightMarker s hsR
    have h := hnnLocallyAllowed_marker_unique hLocal hi hj
      (by simp [hRi', hR, HNNLabel.isMarker]) (by simp [hSj', hS, HNNLabel.isMarker])
    omega

private theorem hnnMarkerRule_has_marker {width k i : ℕ} {c : ℕ → HNNLabel} {r : HNNRule}
    (h : r.forwardApplicable width (2*k) c i)
    (hMark : hnnRuleSourceMarker r = some 0 ∨ hnnRuleSourceMarker r = some 1) :
    ∃ j < 2*k, (c j).isMarker = true := by
  rcases hMark with hL | hR
  · have hLabel : c i = r.rewrite.fromPair.1 := congrArg Prod.fst h.2.2.1
    refine ⟨i, by have := h.1; omega, ?_⟩
    rw [hLabel]
    exact hnnRule_leftMarker r hL
  · have hPusher := (hnnRule_rightMarker r hR).1
    have hLabel : c (i+1) = r.rewrite.fromPair.2 := congrArg Prod.snd h.2.2.1
    exact ⟨i+1, h.1, by simp [hLabel,hPusher,HNNLabel.isMarker]⟩

/-- Every zero-penalty configuration has at most one applicable forward rule. -/
theorem hnnForwardApplicable_unique {width k i j : ℕ} {c : ℕ → HNNLabel} {r s : HNNRule}
    (h : HNNLocallyAllowed width (2*k) c)
    (hr : r.forwardApplicable width (2*k) c i) (hs : s.forwardApplicable width (2*k) c j) :
    i = j ∧ r = s := by
  have hType (r : HNNRule) :
      (hnnRuleSourceMarker r = some 0 ∨ hnnRuleSourceMarker r = some 1) ∨
        r.movesReadyQubit = true ∨ r = .createInteriorPusher := by
    have ht := hnnRule_sourceMarker_cases r
    tauto
  have hPos : i = j := by
    rcases hType r with hR | hR | rfl <;> rcases hType s with hS | hS | rfl
    · exact hnnMarkerRules_position_unique h hr hs hR hS
    · obtain ⟨q,hq,hM⟩ := hnnMarkerRule_has_marker hr hR
      exact (hnnReadyRule_no_marker h hs hS q hq hM).elim
    · obtain ⟨q,hq,hM⟩ := hnnMarkerRule_has_marker hr hR
      exact (hnnInteriorPusher_no_marker h hs q hq hM).elim
    · obtain ⟨q,hq,hM⟩ := hnnMarkerRule_has_marker hs hS
      exact (hnnReadyRule_no_marker h hr hR q hq hM).elim
    · exact hnnReadyRule_position_unique h hr hs hR hS
    · exact (hnnInteriorPusher_excludes_readyRule h hs hr hR).elim
    · obtain ⟨q,hq,hM⟩ := hnnMarkerRule_has_marker hs hS
      exact (hnnInteriorPusher_no_marker h hr q hq hM).elim
    · exact (hnnInteriorPusher_excludes_readyRule h hr hs hS).elim
    · exact hnnInteriorPusher_position_unique h hr hs
  subst j
  exact ⟨rfl, hnnRule_unique_at_position hr hs⟩

end QMA1D

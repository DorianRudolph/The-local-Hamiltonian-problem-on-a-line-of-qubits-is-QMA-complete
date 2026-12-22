import QMA1D.HNNClockReversal

/-! The diagonal projectors in equations (24)–(39) of the eight-state construction. -/

namespace QMA1D

private def hnnIsDivider (pos : HNNBondPosition) : Bool :=
  pos == .interiorDivider || pos == .blockDivider

/-- A forward diagonal projector tests one adjacent pair. The two repeated projectors
for the four variants of rule 3 appear only once. -/
def hnnForwardDiagonalAt (pos : HNNBondPosition) : HNNPair → Bool
  | (.active,.data) | (.data,.unborn) => pos == .interiorDivider
  | (.active,.idle) => pos == .interiorPair || pos == .firstPair
  | (.active,.unborn) => pos == .lastPair || pos == .blockDivider
  | (.data,.pusher) | (.data,.data) | (.dead,.data) => hnnIsDivider pos
  | (.idle,.pusher) | (.dead,.pusher) => !hnnIsDivider pos
  | _ => false

def hnnBackwardDiagonalAt (pos : HNNBondPosition) (p : HNNPair) : Bool :=
  hnnForwardDiagonalAt pos.reverse (hnnReversePair p)

def hnnForwardDiagonal (width : ℕ) (c : ℕ → HNNLabel) (i : ℕ) : Bool :=
  hnnForwardDiagonalAt (hnnBondPosition width i) (c i,c (i+1))

def hnnBackwardDiagonal (width : ℕ) (c : ℕ → HNNLabel) (i : ℕ) : Bool :=
  hnnBackwardDiagonalAt (hnnBondPosition width i) (c i,c (i+1))

private theorem hnnActive_forward_diagonal : ∀ (pos : HNNBondPosition) (x : HNNLabel),
    hnnAllowedPair pos (.active,x) = true → hnnForwardDiagonalAt pos (.active,x) = true := by decide

private theorem hnnPusher_forward_diagonal : ∀ (pos : HNNBondPosition) (x : HNNLabel),
    hnnAllowedPair pos (x,.pusher) = true → hnnForwardDiagonalAt pos (x,.pusher) = true := by decide

private theorem hnnDead_allowed_right : ∀ (pos : HNNBondPosition) (x : HNNLabel),
    hnnAllowedPair pos (.dead,x) = true → x ≠ .dead → x.isMarker = false → x = .data := by decide

private theorem hnnData_right_on_divider : ∀ (pos : HNNBondPosition),
    hnnIsDivider pos = true → hnnAllowedPair pos (.dead,.data) = true →
      hnnForwardDiagonalAt pos (.dead,.data) = true := by decide

private theorem hnnWithinLabelsAllowed_phase_progress : ∀ (a b : HNNLabel),
    hnnWithinLabelsAllowed (a,b) = true → a.isMarker = false → b.isMarker = false →
    hnnPairPhase (a,b) ≤ 1 ∨ hnnPairPhase (a,b) = 3 ∨ hnnPairPhase (a,b) = 4 := by decide

private theorem hnnWithinLabelsAllowed_phase_ready : ∀ (a b : HNNLabel),
    hnnWithinLabelsAllowed (a,b) = true → hnnPairPhase (a,b) = 3 → a = .data := by decide

private theorem hnnWithinLabelsAllowed_phase_unborn : ∀ (a b : HNNLabel),
    hnnWithinLabelsAllowed (a,b) = true → hnnPairPhase (a,b) = 4 → a = .unborn := by decide

private theorem hnnWithinLabelsAllowed_done : ∀ (a b : HNNLabel),
    hnnWithinLabelsAllowed (a,b) = true → hnnPairPhase (a,b) = 1 → b = .data := by decide

private theorem hnnWithinLabelsAllowed_done_iff : ∀ (a b : HNNLabel),
    hnnWithinLabelsAllowed (a,b) = true → (hnnPairPhase (a,b) = 1 ↔ b = .data) := by decide

private theorem hnnWithinLabelsAllowed_terminal_unborn : ∀ (a b : HNNLabel),
    hnnWithinLabelsAllowed (a,b) = true → hnnRightAllowed b = true → b.isMarker = false →
      hnnPairPhase (a,b) ≠ 1 := by decide

private theorem hnnDataOnDivider_forward_diagonal : ∀ (pos : HNNBondPosition) (x : HNNLabel),
    hnnIsDivider pos = true → hnnAllowedPair pos (.data,x) = true →
      (x = .data ∨ x = .unborn) → hnnForwardDiagonalAt pos (.data,x) = true := by decide

private theorem hnnBondPosition_isDivider (width i : ℕ) (hi : i%2 = 1) :
    hnnIsDivider (hnnBondPosition width i) = true := by
  simp only [hnnBondPosition, hi, Nat.one_ne_zero, ite_false]
  split <;> decide

private theorem hnnAllowedConfiguration_pair {width k : ℕ} {c : ℕ → HNNLabel}
    (h : HNNLocallyAllowed width (2*k) c) {t : ℕ} (ht : t < k) :
    hnnWithinLabelsAllowed (c (2*t),c (2*t+1)) = true :=
  hnnWithinLabelsAllowed_of_bond width (2*t) _ (by omega) (h.2.2 (2*t) (by omega))

/-- A locally allowed configuration without a final active marker has a forward
diagonal projection, even if its forward transition leaves the allowed subspace. -/
theorem hnnForwardDiagonal_exists {width k : ℕ} {c : ℕ → HNNLabel}
    (hk : 0 < k) (h : HNNLocallyAllowed width (2*k) c) (hEnd : c (2*k-1) ≠ .active) :
    ∃ i, i+1 < 2*k ∧ hnnForwardDiagonal width c i = true := by
  by_cases hMarker : ∃ q < 2*k, (c q).isMarker = true
  · obtain ⟨q,hq,hMq⟩ := hMarker
    have hCases : c q = .active ∨ c q = .pusher := by
      cases hQ : c q <;> simp_all [HNNLabel.isMarker]
    rcases hCases with hActive | hPusher
    · have hlt : q+1 < 2*k := by
        have hNe : q ≠ 2*k-1 := fun hq' => hEnd (hq' ▸ hActive)
        omega
      refine ⟨q, hlt, ?_⟩
      unfold hnnForwardDiagonal
      rw [hActive]
      exact hnnActive_forward_diagonal _ _ (by simpa only [hActive] using h.2.2 q hlt)
    · have hq₀ : 0 < q := by
        by_contra hn
        have hQ : q = 0 := by omega
        subst q
        have hHead := h.1
        simp [hPusher, hnnLeftAllowed] at hHead
      refine ⟨q-1, by omega, ?_⟩
      have hI : q-1+1 = q := by omega
      unfold hnnForwardDiagonal
      rw [hI,hPusher]
      exact hnnPusher_forward_diagonal _ _ (by simpa only [hI,hPusher] using h.2.2 (q-1) (by omega))
  · have hNo (q : ℕ) (hq : q < 2*k) : (c q).isMarker = false := by
      cases hQ : (c q).isMarker
      · rfl
      · exact (hMarker ⟨q,hq,hQ⟩).elim
    have h0 : c 0 = .dead := by
      have hN := hNo 0 (by omega)
      have hL := h.1
      cases hC : c 0 <;> simp_all [HNNLabel.isMarker, hnnLeftAllowed]
    have hLast : c (2*k-1) ≠ .dead := by
      intro hBad
      have hR := h.2.1
      simp [hnnRightAllowed, hBad] at hR
    have hDeadExists : ∃ q, c q ≠ .dead := ⟨2*k-1,hLast⟩
    let q := Nat.find hDeadExists
    have hq : q < 2*k := lt_of_le_of_lt (Nat.find_min' hDeadExists hLast) (by omega)
    have hqN : c q ≠ .dead := Nat.find_spec hDeadExists
    have hq₀ : 0 < q := by
      by_contra hq'
      have he : q = 0 := by omega
      exact hqN (he ▸ h0)
    have hD : c (q-1) = .dead := by
      by_contra hn
      exact Nat.find_min hDeadExists (by omega : q-1 < q) hn
    have hI : q-1+1 = q := by omega
    have hData : c q = .data := hnnDead_allowed_right (hnnBondPosition width (q-1)) _
      (by simpa only [hI,hD] using h.2.2 (q-1) (by omega)) hqN (hNo q hq)
    by_cases hE : q%2 = 0
    · refine ⟨q-1, by omega, ?_⟩
      unfold hnnForwardDiagonal
      rw [hI,hD,hData]
      exact hnnData_right_on_divider _ (hnnBondPosition_isDivider _ _ (by omega))
        (by simpa only [hI,hD,hData] using h.2.2 (q-1) (by omega))
    · let t := q/2
      have ht : t < k := by dsimp only [t]; omega
      have hQ : 2*t+1 = q := by dsimp only [t]; omega
      have hStart : hnnConfigurationPhase c t = 1 :=
        (hnnWithinLabelsAllowed_done_iff _ _ (hnnAllowedConfiguration_pair h ht)).mpr
          (by rwa [hQ])
      have hNoEnd : hnnConfigurationPhase c (k-1) ≠ 1 := by
        apply hnnWithinLabelsAllowed_terminal_unborn _ _ (hnnAllowedConfiguration_pair h (by omega))
        · rw [show 2*(k-1)+1 = 2*k-1 by omega]
          exact h.2.1
        · rw [show 2*(k-1)+1 = 2*k-1 by omega]
          exact hNo _ (by omega)
      have hExists : ∃ u, t ≤ u ∧ hnnConfigurationPhase c u ≠ 1 := ⟨k-1, by omega, hNoEnd⟩
      let u := Nat.find hExists
      obtain ⟨hTU, hUneq⟩ : t ≤ u ∧ hnnConfigurationPhase c u ≠ 1 := Nat.find_spec hExists
      have hu : u < k := lt_of_le_of_lt (Nat.find_min' hExists ⟨by omega,hNoEnd⟩) (by omega)
      have htU : t < u := by
        by_contra! hUT
        have hEq : u = t := by omega
        exact hUneq (by rwa [hEq])
      have hDone : hnnConfigurationPhase c (u-1) = 1 := by
        by_contra hBad
        exact Nat.find_min hExists (by omega : u-1 < u) ⟨by omega,hBad⟩
      let i := 2*u-1
      have hRight : i+1=2*u := by dsimp only [i]; omega
      have hPrev : 2*(u-1)+1=i := by dsimp only [i]; omega
      have hLeftData : c i = .data := by
        rw [← hPrev]
        exact hnnWithinLabelsAllowed_done _ _ (hnnAllowedConfiguration_pair h (by omega)) hDone
      have hPhase := hnnWithinLabelsAllowed_phase_progress _ _ (hnnAllowedConfiguration_pair h hu)
        (hNo _ (by omega)) (hNo _ (by omega))
      change hnnConfigurationPhase c u ≤ 1 ∨ hnnConfigurationPhase c u = 3 ∨
        hnnConfigurationPhase c u = 4 at hPhase
      have hM := hnnConfigurationPhase_monotone h (by omega : t ≤ u) hu
      have hRightLabel : c (2*u) = .data ∨ c (2*u) = .unborn := by
        rcases hPhase with hPhase | hPhase | hPhase
        · rw [hStart] at hM
          exact (hUneq (le_antisymm hPhase hM)).elim
        · exact Or.inl (hnnWithinLabelsAllowed_phase_ready _ _ (hnnAllowedConfiguration_pair h hu) hPhase)
        · exact Or.inr (hnnWithinLabelsAllowed_phase_unborn _ _ (hnnAllowedConfiguration_pair h hu) hPhase)
      have hi : i+1 < 2*k := by omega
      refine ⟨i,hi,?_⟩
      unfold hnnForwardDiagonal
      rw [hLeftData,hRight]
      exact hnnDataOnDivider_forward_diagonal _ _ (hnnBondPosition_isDivider _ _ (by dsimp only [i]; omega))
        (by simpa only [hLeftData,hRight] using h.2.2 i hi) hRightLabel

private theorem hnnForwardDiagonalAt_shapes : ∀ (pos : HNNBondPosition) (a b : HNNLabel),
    hnnForwardDiagonalAt pos (a,b) = true →
      a = .active ∨ b = .pusher ∨ (hnnIsDivider pos = true ∧
        (a = .dead ∨ a = .data) ∧ (b = .data ∨ b = .unborn)) := by decide

private theorem hnnDivider_index_odd (width i : ℕ) (h : hnnIsDivider (hnnBondPosition width i) = true) :
    i%2 = 1 := by
  by_contra hn
  have he : i%2 = 0 := by omega
  unfold hnnBondPosition at h
  simp only [he, ite_true] at h
  split at h
  · simp [hnnIsDivider] at h
  · split at h <;> simp [hnnIsDivider] at h

private theorem hnnWithinLabelsAllowed_phase_data_first : ∀ b : HNNLabel,
    hnnWithinLabelsAllowed (.data,b) = true → hnnPairPhase (.data,b) = 3 := by decide

private theorem hnnWithinLabelsAllowed_phase_unborn_first : ∀ b : HNNLabel,
    hnnWithinLabelsAllowed (.unborn,b) = true → hnnPairPhase (.unborn,b) = 4 := by decide

private theorem hnnForwardDiagonal_unmarked_jump {width k i : ℕ} {c : ℕ → HNNLabel}
    (h : HNNLocallyAllowed width (2*k) c) (hi : i+1 < 2*k)
    (hDiv : hnnIsDivider (hnnBondPosition width i) = true)
    (hL : c i = .dead ∨ c i = .data) (hR : c (i+1) = .data ∨ c (i+1) = .unborn) :
    i/2+1 < k ∧ hnnConfigurationPhase c (i/2) ≤ 1 ∧ 3 ≤ hnnConfigurationPhase c (i/2+1) := by
  have hOdd := hnnDivider_index_odd width i hDiv
  have hLpos : 2*(i/2)+1 = i := by omega
  have hRpos : 2*(i/2+1) = i+1 := by omega
  have hPL := hnnAllowedConfiguration_pair h (t := i/2) (by omega)
  have hPR := hnnAllowedConfiguration_pair h (t := i/2+1) (by omega)
  refine ⟨by omega, ?_, ?_⟩
  · have hLow : hnnConfigurationPhase c (i/2) ≤ 1 := by
      apply hnnPairPhase_before_right_data _ _ hPL
      rwa [hLpos]
    exact hLow
  · rcases hR with hData | hUnborn
    · rw [hRpos,hData] at hPR
      unfold hnnConfigurationPhase
      rw [hRpos,hData, hnnWithinLabelsAllowed_phase_data_first _ hPR]
    · rw [hRpos,hUnborn] at hPR
      unfold hnnConfigurationPhase
      rw [hRpos,hUnborn, hnnWithinLabelsAllowed_phase_unborn_first _ hPR]
      decide

/-- In the locally allowed subspace, a configuration has at most one forward diagonal projector. -/
theorem hnnForwardDiagonal_position_unique {width k i j : ℕ} {c : ℕ → HNNLabel}
    (h : HNNLocallyAllowed width (2*k) c) (hi : i+1 < 2*k) (hj : j+1 < 2*k)
    (hI : hnnForwardDiagonal width c i = true) (hJ : hnnForwardDiagonal width c j = true) : i = j := by
  have hShapes (i : ℕ) (hi : i+1 < 2*k) (hI : hnnForwardDiagonal width c i = true) :
      (c i = .active ∨ c (i+1) = .pusher) ∨
        (i%2 = 1 ∧ i/2+1 < k ∧ hnnConfigurationPhase c (i/2) ≤ 1 ∧
          3 ≤ hnnConfigurationPhase c (i/2+1)) := by
    rcases hnnForwardDiagonalAt_shapes _ _ _ hI with hA | hP | ⟨hDiv,hL,hR⟩
    · exact Or.inl (Or.inl hA)
    · exact Or.inl (Or.inr hP)
    · exact Or.inr ⟨hnnDivider_index_odd _ _ hDiv, hnnForwardDiagonal_unmarked_jump h hi hDiv hL hR⟩
  have hSomeMarker (i : ℕ) (hi : i+1 < 2*k) (hM : c i = .active ∨ c (i+1) = .pusher) :
      ∃ q < 2*k, (c q).isMarker = true := by
    rcases hM with hA | hP
    · exact ⟨i, by omega, by simp [hA,HNNLabel.isMarker]⟩
    · exact ⟨i+1, hi, by simp [hP,HNNLabel.isMarker]⟩
  rcases hShapes i hi hI with hMI | ⟨hoI,hiK,hLowI,hHighI⟩ <;>
    rcases hShapes j hj hJ with hMJ | ⟨hoJ,hjK,hLowJ,hHighJ⟩
  · rcases hMI with hAI | hPI <;> rcases hMJ with hAJ | hPJ
    · exact hnnLocallyAllowed_marker_unique h (by omega) (by omega)
        (by simp [hAI,HNNLabel.isMarker]) (by simp [hAJ,HNNLabel.isMarker])
    · have hEq : i = j+1 := hnnLocallyAllowed_marker_unique h (by omega) hj
        (by simp [hAI,HNNLabel.isMarker]) (by simp [hPJ,HNNLabel.isMarker])
      rw [hEq,hPJ] at hAI
      contradiction
    · have hEq : i+1 = j := hnnLocallyAllowed_marker_unique h hi (by omega)
        (by simp [hPI,HNNLabel.isMarker]) (by simp [hAJ,HNNLabel.isMarker])
      rw [hEq,hAJ] at hPI
      contradiction
    · have hEq : i+1 = j+1 := hnnLocallyAllowed_marker_unique h hi hj
        (by simp [hPI,HNNLabel.isMarker]) (by simp [hPJ,HNNLabel.isMarker])
      omega
  · obtain ⟨q,hq,hMq⟩ := hSomeMarker i hi hMI
    exact (hnnNoMarker_of_phase_jump h hjK hLowJ hHighJ q hq hMq).elim
  · obtain ⟨q,hq,hMq⟩ := hSomeMarker j hj hMJ
    exact (hnnNoMarker_of_phase_jump h hiK hLowI hHighI q hq hMq).elim
  · rcases lt_trichotomy i j with hij | hij | hij
    · have hMono := hnnConfigurationPhase_monotone h (by omega : i/2+1 ≤ j/2) (by omega : j/2 < k)
      omega
    · exact hij
    · have hMono := hnnConfigurationPhase_monotone h (by omega : j/2+1 ≤ i/2) (by omega : i/2 < k)
      omega

theorem hnnForwardDiagonal_absent_at_final {width k : ℕ} {c : ℕ → HNNLabel}
    (h : HNNLocallyAllowed width (2*k) c) (hEnd : c (2*k-1) = .active) :
    ∀ i, i+1 < 2*k → hnnForwardDiagonal width c i = false := by
  intro i hi
  cases hSel : hnnForwardDiagonal width c i
  · rfl
  · rcases hnnForwardDiagonalAt_shapes _ _ _ hSel with hA | hP | ⟨hD,hL,hR⟩
    · have he := hnnLocallyAllowed_marker_unique h (show i < 2*k by omega) (show 2*k-1 < 2*k by omega)
        (by simp [hA,HNNLabel.isMarker]) (by simp [hEnd,HNNLabel.isMarker])
      omega
    · have he : i+1=2*k-1 := hnnLocallyAllowed_marker_unique h hi (show 2*k-1 < 2*k by omega)
        (by simp [hP,HNNLabel.isMarker]) (by simp [hEnd,HNNLabel.isMarker])
      rw [he,hEnd] at hP
      contradiction
    · obtain ⟨hiK,hLow,hHigh⟩ := hnnForwardDiagonal_unmarked_jump h hi hD hL hR
      exact (hnnNoMarker_of_phase_jump h hiK hLow hHigh (2*k-1) (by omega)
        (by simp [hEnd,HNNLabel.isMarker])).elim

private def hnnForwardProjectorOnLeft (r : HNNRule) : Bool :=
  r.movesReadyQubit || r == .removeBoundaryPusher || r == .removeInteriorPusher

private theorem hnnForwardProjection_center_table : ∀ (r : HNNRule) (pos : HNNBondPosition),
    hnnForwardProjectorOnLeft r = false → hnnRuleAtPosition r pos = true →
      hnnForwardDiagonalAt pos r.rewrite.fromPair = true := by decide

private theorem hnnForwardProjection_left_guard (r : HNNRule) (h : hnnForwardProjectorOnLeft r = true) :
    r.rewrite.leftGuard.isSome = true := by
  cases r <;> simp [hnnForwardProjectorOnLeft, HNNRule.movesReadyQubit, HNNRule.rewrite] at h ⊢

private theorem hnnForwardProjection_left_table : ∀ (r : HNNRule) (pos : HNNBondPosition) (x : HNNLabel),
    hnnForwardProjectorOnLeft r = true → r.rewrite.leftGuard = some x →
    hnnIsDivider pos = !r.changesDivider → hnnForwardDiagonalAt pos (x,r.rewrite.fromPair.1) = true := by
  decide

theorem hnnForwardDiagonal_of_applicable {width length i : ℕ} {c : ℕ → HNNLabel} {r : HNNRule}
    (h : r.forwardApplicable width length c i) :
    ∃ j, j+1 < length ∧ hnnForwardDiagonal width c j = true := by
  obtain ⟨hi,hAt,hPair,hLeft,_⟩ := h
  cases hUse : hnnForwardProjectorOnLeft r
  · refine ⟨i,hi,?_⟩
    change hnnForwardDiagonalAt (hnnBondPosition width i) (c i,c (i+1)) = true
    rw [hPair]
    exact hnnForwardProjection_center_table _ _ hUse (by rwa [hnnRule_atPosition])
  · obtain ⟨x,hGuard⟩ := Option.isSome_iff_exists.mp (hnnForwardProjection_left_guard r hUse)
    obtain ⟨hiPos,hLabel⟩ := hLeft x hGuard
    have hI : i-1+1=i := by omega
    have hP : c i = r.rewrite.fromPair.1 := congrArg Prod.fst hPair
    have hParity := hnnRule_bond_parity r width i hAt
    have hDiv : hnnIsDivider (hnnBondPosition width (i-1)) = !r.changesDivider := by
      cases hCD : r.changesDivider
      · simp only [hCD, Bool.toNat_false] at hParity
        exact hnnBondPosition_isDivider _ _ (by omega)
      · simp only [hCD, Bool.toNat_true] at hParity
        have he : (i-1)%2 = 0 := by omega
        simp only [hnnBondPosition, he, ite_true, Bool.not_true]
        split
        · rfl
        · split <;> rfl
    refine ⟨i-1,by omega,?_⟩
    unfold hnnForwardDiagonal
    rw [hI,hLabel,hP]
    exact hnnForwardProjection_left_table _ _ _ hUse hGuard hDiv

def hnnForwardDiagonalCount (width length : ℕ) (c : ℕ → HNNLabel) : ℕ :=
  ∑ i ∈ Finset.range (length-1), (hnnForwardDiagonal width c i).toNat

theorem hnnForwardDiagonalCount_exact {width k : ℕ} {c : ℕ → HNNLabel}
    (hk : 0 < k) (h : HNNLocallyAllowed width (2*k) c) :
    hnnForwardDiagonalCount width (2*k) c = if c (2*k-1) = .active then 0 else 1 := by
  unfold hnnForwardDiagonalCount
  by_cases hEnd : c (2*k-1) = .active
  · rw [ite_eq_left hEnd]
    exact Finset.sum_eq_zero fun i hi => by
      rw [hnnForwardDiagonal_absent_at_final h hEnd i (by have := Finset.mem_range.mp hi; omega)]
      rfl
  · obtain ⟨i,hi,hDi⟩ := hnnForwardDiagonal_exists hk h hEnd
    rw [ite_eq_right hEnd, Finset.sum_eq_single i]
    · rw [hDi]
      rfl
    · intro j hj hji
      cases hDj : hnnForwardDiagonal width c j
      · rfl
      · exact (hji (hnnForwardDiagonal_position_unique h (by have := Finset.mem_range.mp hj; omega) hi hDj hDi)).elim
    · intro hi'
      exact (hi' (Finset.mem_range.mpr (by omega))).elim

theorem hnnBackwardDiagonal_reverse (width rounds i : ℕ) (c : ℕ → HNNLabel)
    (hw : 2 ≤ width) (hi : i+1 < 2*width*rounds) :
    hnnForwardDiagonal width (hnnReverseConfiguration (2*width*rounds) c) (2*width*rounds-2-i) =
      hnnBackwardDiagonal width c i := by
  let length := 2*width*rounds
  let j := length-2-i
  have hI : i+1 < length := hi
  have hL : length-1-j = i+1 := by dsimp only [j]; omega
  have hR : length-1-(j+1) = i := by dsimp only [j]; omega
  change hnnForwardDiagonal width (hnnReverseConfiguration length c) j = _
  simp only [hnnForwardDiagonal, hnnBackwardDiagonal, hnnBackwardDiagonalAt,
    hnnReverseConfiguration, hL,hR, hnnReversePair]
  rw [hnnBondPosition_reverse width rounds i hw hi]

def hnnBackwardDiagonalCount (width length : ℕ) (c : ℕ → HNNLabel) : ℕ :=
  ∑ i ∈ Finset.range (length-1), (hnnBackwardDiagonal width c i).toNat

theorem hnnBackwardDiagonalCount_exact {width rounds : ℕ} {c : ℕ → HNNLabel}
    (hw : 2 ≤ width) (hr : 0 < rounds)
    (h : HNNLocallyAllowed width (2*width*rounds) c) :
    hnnBackwardDiagonalCount width (2*width*rounds) c = if c 0 = .active then 0 else 1 := by
  let length := 2*width*rounds
  let d := hnnReverseConfiguration length c
  have hD : HNNLocallyAllowed width (2*(width*rounds)) d := by
    rw [← Nat.mul_assoc]
    exact hnnReverseConfiguration_allowed hw h
  have hEq : hnnBackwardDiagonalCount width length c = hnnForwardDiagonalCount width length d := by
    unfold hnnBackwardDiagonalCount hnnForwardDiagonalCount
    rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    have hRev (i : Fin (length-1)) : i.rev.val = length-2-i.val := by
      rw [Fin.val_rev]
      omega
    calc
      _ = ∑ i : Fin (length-1), (hnnForwardDiagonal width d i.rev.val).toNat := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hRev]
        exact congrArg Bool.toNat (hnnBackwardDiagonal_reverse width rounds i.val c hw
          (by have := i.isLt; omega)).symm
      _ = _ := (Equiv.sum_comp (Fin.revPerm (n := length-1))
        (fun i => (hnnForwardDiagonal width d i.val).toNat))
  rw [hEq, show length = 2*(width*rounds) from Nat.mul_assoc ..,
    hnnForwardDiagonalCount_exact (Nat.mul_pos (by omega) hr) hD]
  have hSame : d (2*(width*rounds)-1) = (c 0).reverse := by
    change (c (length-1-(2*(width*rounds)-1))).reverse = _
    rw [show length = 2*(width*rounds) from Nat.mul_assoc .., Nat.sub_self]
  rw [hSame]
  cases h0 : c 0 <;> rfl

end QMA1D

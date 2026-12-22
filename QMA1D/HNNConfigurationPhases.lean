import QMA1D.HNNConfiguration

/-! The local penalty table enforces an ordered sequence of computation phases. -/

namespace QMA1D

def hnnWithinLabelsAllowed (p : HNNPair) : Bool :=
  hnnAllowedPair .interiorPair p || hnnAllowedPair .firstPair p || hnnAllowedPair .lastPair p

def hnnAcrossLabelsAllowed (p : HNNPair) : Bool :=
  hnnAllowedPair .interiorDivider p || hnnAllowedPair .blockDivider p

/-- In Table 3, the dead, done, active, ready and unborn pairs occur in this order. -/
def hnnPairPhase : HNNPair → ℕ
  | (.dead, .dead) => 0
  | (.dead, .data) | (.idle, .data) => 1
  | (.dead, .active) | (.dead, .pusher) | (.active, .idle) | (.idle, .pusher) |
    (.pusher, .idle) | (.idle, .active) | (.active, .unborn) | (.pusher, .unborn) => 2
  | (.data, .idle) | (.data, .unborn) => 3
  | (.unborn, .unborn) => 4
  | _ => 5

def HNNLabel.isMarker (x : HNNLabel) : Bool := x == .active || x == .pusher

theorem hnnPairPhase_marker : ∀ a b : HNNLabel,
    hnnWithinLabelsAllowed (a,b) = true →
      ((a.isMarker || b.isMarker) = true ↔ hnnPairPhase (a,b) = 2) ∧
      ¬ (a.isMarker = true ∧ b.isMarker = true) := by
  decide

private theorem hnnPairPhase_order : ∀ a b c d : HNNLabel,
    hnnWithinLabelsAllowed (a,b) = true →
    hnnAcrossLabelsAllowed (b,c) = true →
    hnnWithinLabelsAllowed (c,d) = true →
    hnnPairPhase (a,b) ≤ hnnPairPhase (c,d) ∧
      (hnnPairPhase (a,b) = 2 → 2 < hnnPairPhase (c,d)) := by
  decide

def HNNLocallyAllowed (width length : ℕ) (c : ℕ → HNNLabel) : Prop :=
  hnnLeftAllowed (c 0) = true ∧ hnnRightAllowed (c (length-1)) = true ∧
    ∀ i, i+1 < length → hnnAllowedPair (hnnBondPosition width i) (c i, c (i+1)) = true

def hnnConfigurationPhase (c : ℕ → HNNLabel) (i : ℕ) : ℕ := hnnPairPhase (c (2*i), c (2*i+1))

theorem hnnWithinLabelsAllowed_of_bond (width i : ℕ) (p : HNNPair) (he : i % 2 = 0)
    (h : hnnAllowedPair (hnnBondPosition width i) p = true) : hnnWithinLabelsAllowed p = true := by
  simp only [hnnBondPosition, he, ite_true] at h
  unfold hnnWithinLabelsAllowed
  split at h
  · simp [h]
  · split at h <;> simp [h]

theorem hnnAcrossLabelsAllowed_of_bond (width i : ℕ) (p : HNNPair) (he : i % 2 = 1)
    (h : hnnAllowedPair (hnnBondPosition width i) p = true) : hnnAcrossLabelsAllowed p = true := by
  simp only [hnnBondPosition, he, Nat.one_ne_zero, ite_false] at h
  unfold hnnAcrossLabelsAllowed
  split at h <;> simp [h]

private theorem hnnConfigurationPhase_step {width k : ℕ} {c : ℕ → HNNLabel}
    (h : HNNLocallyAllowed width (2*k) c) (i : ℕ) (hi : i+1 < k) :
    hnnConfigurationPhase c i ≤ hnnConfigurationPhase c (i+1) ∧
      (hnnConfigurationPhase c i = 2 → 2 < hnnConfigurationPhase c (i+1)) := by
  have hl := hnnWithinLabelsAllowed_of_bond width (2*i) _ (by omega) (h.2.2 (2*i) (by omega))
  have hm := hnnAcrossLabelsAllowed_of_bond width (2*i+1) _ (by omega) (h.2.2 (2*i+1) (by omega))
  have hr := hnnWithinLabelsAllowed_of_bond width (2*(i+1)) _ (by omega) (h.2.2 (2*(i+1)) (by omega))
  rw [show 2*i+1+1 = 2*(i+1) by omega] at hm
  exact hnnPairPhase_order _ _ _ _ hl hm hr

theorem hnnConfigurationPhase_monotone {width k : ℕ} {c : ℕ → HNNLabel}
    (h : HNNLocallyAllowed width (2*k) c) {i j : ℕ} (hij : i ≤ j) (hj : j < k) :
    hnnConfigurationPhase c i ≤ hnnConfigurationPhase c j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (ih (Nat.lt_of_succ_lt hj)).trans (hnnConfigurationPhase_step h j hj).1

theorem hnnConfigurationPhase_active_unique {width k : ℕ} {c : ℕ → HNNLabel}
    (h : HNNLocallyAllowed width (2*k) c) {i j : ℕ} (hi : i < k) (hj : j < k)
    (ha : hnnConfigurationPhase c i = 2) (hb : hnnConfigurationPhase c j = 2) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · have hs := (hnnConfigurationPhase_step h i (by omega)).2 ha
    have hm := hnnConfigurationPhase_monotone h (show i+1 ≤ j by omega) hj
    omega
  · exact hij
  · have hs := (hnnConfigurationPhase_step h j (by omega)).2 hb
    have hm := hnnConfigurationPhase_monotone h (show j+1 ≤ i by omega) hi
    omega

theorem hnnLocallyAllowed_marker_phase {width k : ℕ} {c : ℕ → HNNLabel}
    (h : HNNLocallyAllowed width (2*k) c) {q : ℕ} (hq : q < 2*k) (hm : (c q).isMarker = true) :
    hnnConfigurationPhase c (q/2) = 2 := by
  have hp := hnnWithinLabelsAllowed_of_bond width (2*(q/2)) _ (by omega)
    (h.2.2 (2*(q/2)) (by omega))
  apply (hnnPairPhase_marker _ _ hp).1.mp
  have hParity : q = 2*(q/2) ∨ q = 2*(q/2)+1 := by omega
  rcases hParity with hParity | hParity
  · rw [hParity] at hm
    simp [hm]
  · rw [hParity] at hm
    simp [hm]

/-- Every configuration with zero local penalty has at most one active-qubit or pusher marker. -/
theorem hnnLocallyAllowed_marker_unique {width k : ℕ} {c : ℕ → HNNLabel}
    (h : HNNLocallyAllowed width (2*k) c) {i j : ℕ} (hi : i < 2*k) (hj : j < 2*k)
    (ha : (c i).isMarker = true) (hb : (c j).isMarker = true) : i = j := by
  have he := hnnConfigurationPhase_active_unique h (by omega : i/2 < k) (by omega : j/2 < k)
    (hnnLocallyAllowed_marker_phase h hi ha) (hnnLocallyAllowed_marker_phase h hj hb)
  have hPair := hnnWithinLabelsAllowed_of_bond width (2*(i/2)) _ (by omega)
    (h.2.2 (2*(i/2)) (by omega))
  have hNeither := (hnnPairPhase_marker _ _ hPair).2
  by_contra hij
  have hCases : (i = 2*(i/2) ∧ j = 2*(i/2)+1) ∨ (i = 2*(i/2)+1 ∧ j = 2*(i/2)) := by omega
  rcases hCases with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁] at ha
    rw [h₂] at hb
    exact hNeither ⟨ha, hb⟩
  · rw [h₁] at ha
    rw [h₂] at hb
    exact hNeither ⟨hb, ha⟩

end QMA1D

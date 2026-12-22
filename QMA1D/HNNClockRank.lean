import QMA1D.HNNRewriteGuards

/-! A polynomially bounded rank for the locally allowed eight-state computation clock. -/

namespace QMA1D

def hnnHasQubitBefore (c : ℕ → HNNLabel) (i : ℕ) : Bool :=
  (List.range i).any fun j => (c j).hasQubit

theorem hnnHasQubitBefore_spec (c : ℕ → HNNLabel) (i : ℕ) :
    hnnHasQubitBefore c i = true ↔ ∃ j < i, (c j).hasQubit = true := by
  simp [hnnHasQubitBefore, List.any_eq_true]

def hnnMarkerWeight (length : ℕ) (c : ℕ → HNNLabel) (i : ℕ) : ℕ :=
  match c i with
  | .active => length+2+i
  | .pusher => if hnnHasQubitBefore c i then 4*length-i else length-i
  | _ => 0

def hnnMarkerScore (length : ℕ) (c : ℕ → HNNLabel) : ℕ :=
  let score := ∑ i ∈ Finset.range length, hnnMarkerWeight length c i
  if score = 0 then length+1 else score

def hnnClockRank (length : ℕ) (c : ℕ → HNNLabel) : ℕ :=
  (4*length+3)*hnnQubitPositionSum length c + hnnMarkerScore length c

private theorem hnnMarkerWeight_zero (length : ℕ) (c : ℕ → HNNLabel) (i : ℕ)
    (h : (c i).isMarker ≠ true) : hnnMarkerWeight length c i = 0 := by
  unfold hnnMarkerWeight
  cases hCi : c i <;> simp_all [HNNLabel.isMarker]

private theorem hnnMarkerWeight_pos (length : ℕ) (c : ℕ → HNNLabel) (i : ℕ)
    (hi : i < length) (h : (c i).isMarker = true) : 0 < hnnMarkerWeight length c i := by
  unfold hnnMarkerWeight
  cases hCi : c i <;> simp_all [HNNLabel.isMarker] <;> split <;> omega

private theorem hnnMarkerWeight_bound (length : ℕ) (c : ℕ → HNNLabel) (i : ℕ)
    (hi : i < length) : hnnMarkerWeight length c i ≤ 4*length+2 := by
  unfold hnnMarkerWeight
  cases hCi : c i <;> simp_all <;> (try split) <;> omega

theorem hnnMarkerScore_of_marker {width k : ℕ} {c : ℕ → HNNLabel}
    (h : HNNLocallyAllowed width (2*k) c) {i : ℕ} (hi : i < 2*k) (hMarker : (c i).isMarker = true) :
    hnnMarkerScore (2*k) c = hnnMarkerWeight (2*k) c i := by
  unfold hnnMarkerScore
  have hSum : (∑ j ∈ Finset.range (2*k), hnnMarkerWeight (2*k) c j) = hnnMarkerWeight (2*k) c i := by
    rw [Finset.sum_eq_single i]
    · intro j hj hji
      exact hnnMarkerWeight_zero _ _ _ (fun hM =>
        hji (hnnLocallyAllowed_marker_unique h (Finset.mem_range.mp hj) hi hM hMarker))
    · intro hNot
      exact (hNot (Finset.mem_range.mpr hi)).elim
  rw [hSum, ite_eq_right (hnnMarkerWeight_pos _ _ _ hi hMarker).ne']

theorem hnnMarkerScore_without_marker (length : ℕ) (c : ℕ → HNNLabel)
    (h : ∀ i < length, (c i).isMarker ≠ true) : hnnMarkerScore length c = length+1 := by
  have hSum : (∑ j ∈ Finset.range length, hnnMarkerWeight length c j) = 0 :=
    Finset.sum_eq_zero fun j hj => hnnMarkerWeight_zero _ _ _ (h j (Finset.mem_range.mp hj))
  simp [hnnMarkerScore, hSum]

theorem hnnMarkerScore_bound {width k : ℕ} {c : ℕ → HNNLabel}
    (h : HNNLocallyAllowed width (2*k) c) :
    hnnMarkerScore (2*k) c ≤ 4*(2*k)+2 := by
  by_cases hm : ∃ i < 2*k, (c i).isMarker = true
  · obtain ⟨i,hi,hM⟩ := hm
    rw [hnnMarkerScore_of_marker h hi hM]
    exact hnnMarkerWeight_bound _ _ _ hi
  · rw [hnnMarkerScore_without_marker _ _ (fun i hi hM => hm ⟨i,hi,hM⟩)]
    omega

/-- Locality and the unique marker keep the rank bounded cubically in the chain length. -/
theorem hnnClockRank_bound {width k : ℕ} {c : ℕ → HNNLabel}
    (h : HNNLocallyAllowed width (2*k) c) :
    hnnClockRank (2*k) c ≤ (4*(2*k)+3)*(2*k)^2+4*(2*k)+2 := by
  have hPos : hnnQubitPositionSum (2*k) c ≤ (2*k)^2 := by
    unfold hnnQubitPositionSum
    calc
      _ ≤ ∑ _ ∈ Finset.range (2*k), 2*k := by
        apply Finset.sum_le_sum
        intro i hi
        cases (c i).hasQubit <;> simp [Nat.le_of_lt (Finset.mem_range.mp hi)]
      _ = _ := by simp [pow_two]
  unfold hnnClockRank
  have hS := hnnMarkerScore_bound h
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ hPos) hS).trans_eq (by ring)

/-- Each rule that advances a data qubit strictly increases the clock rank. -/
theorem hnnClockRank_increases_of_data_move (r : HNNRule) {width k i : ℕ}
    {c : ℕ → HNNLabel}
    (h : HNNLocallyAllowed width (2*k) c)
    (hi : i+1 < 2*k) (hPair : (c i,c (i+1)) = r.rewrite.fromPair)
    (hMove : r.movesQubit = true) :
    hnnClockRank (2*k) c < hnnClockRank (2*k) (hnnRewriteAt c i r.rewrite.toPair) := by
  have hPos := hnnRewriteAt_qubitPositionSum r (2*k) c i hi hPair
  simp only [hMove, Bool.toNat_true] at hPos
  have hS := hnnMarkerScore_bound h
  unfold hnnClockRank
  rw [hPos, Nat.mul_add, mul_one]
  omega

private theorem hnn_dead_predecessor : ∀ (pos : HNNBondPosition) (x : HNNLabel),
    hnnAllowedPair pos (x,.dead) = true → x = .dead := by decide

theorem hnnBeforeDead_allDead {width length : ℕ} {c : ℕ → HNNLabel}
    (h : HNNLocallyAllowed width length c) {i : ℕ} (hi : i < length) (hDead : c i = .dead) :
    ∀ j ≤ i, c j = .dead := by
  induction i with
  | zero =>
    intro j hj
    have : j = 0 := by omega
    rwa [this]
  | succ i ih =>
    intro j hj
    by_cases hj' : j = i+1
    · rwa [hj']
    · have hPair := h.2.2 i hi
      rw [hDead] at hPair
      exact ih (by omega) (hnn_dead_predecessor _ _ hPair) j (by omega)

private theorem hnnMarkerScore_active {width k : ℕ} {c : ℕ → HNNLabel}
    (h : HNNLocallyAllowed width (2*k) c) {i : ℕ} (hi : i < 2*k) (hActive : c i = .active) :
    hnnMarkerScore (2*k) c = 2*k+2+i := by
  rw [hnnMarkerScore_of_marker h hi (by simp [HNNLabel.isMarker, hActive]), hnnMarkerWeight, hActive]

private theorem hnnMarkerScore_pusher {width k : ℕ} {c : ℕ → HNNLabel}
    (h : HNNLocallyAllowed width (2*k) c) {i : ℕ} (hi : i < 2*k) (hPusher : c i = .pusher) :
    hnnMarkerScore (2*k) c = if hnnHasQubitBefore c i then 4*(2*k)-i else 2*k-i := by
  rw [hnnMarkerScore_of_marker h hi (by simp [HNNLabel.isMarker, hPusher]), hnnMarkerWeight, hPusher]

private theorem hnnHasQubitBefore_false_of_dead {width length : ℕ} {c : ℕ → HNNLabel} {i : ℕ}
    (h : HNNLocallyAllowed width length c) (hi : 0 < i) (hSize : i < length)
    (hDead : c (i-1) = .dead) : hnnHasQubitBefore c i = false := by
  by_contra ht
  obtain ⟨j, hj, hQ⟩ := (hnnHasQubitBefore_spec c i).mp (by simpa using ht)
  have hD := hnnBeforeDead_allDead h (by omega : i-1 < length) hDead j (by omega)
  simp [hD, HNNLabel.hasQubit] at hQ

private theorem hnnNoMarker_after_remove {width k i : ℕ} {c : ℕ → HNNLabel}
    (h : HNNLocallyAllowed width (2*k) c) (hi : i+1 < 2*k) (hPusher : c i = .pusher) :
    ∀ j < 2*k, (hnnRewriteAt c i (.dead,.data) j).isMarker ≠ true := by
  intro j hj
  by_cases hL : j = i
  · simp [hL, HNNLabel.isMarker]
  · by_cases hR : j = i+1
    · simp [hR, HNNLabel.isMarker]
    · rw [hnnRewriteAt_other _ _ _ hL hR]
      intro hjM
      exact hL (hnnLocallyAllowed_marker_unique h hj (by omega) hjM (by simp [hPusher, HNNLabel.isMarker]))

private theorem hnnHasQubitBefore_push_idle (c : ℕ → HNNLabel) (i : ℕ) (h : c i = .idle) :
    hnnHasQubitBefore (hnnRewriteAt c i (.pusher,.idle)) i = hnnHasQubitBefore c (i+1) := by
  apply Bool.eq_iff_iff.mpr
  simp only [hnnHasQubitBefore_spec]
  constructor
  · rintro ⟨j, hj, hQ⟩
    rw [hnnRewriteAt_other _ _ _ (by omega) (by omega)] at hQ
    exact ⟨j, by omega, hQ⟩
  · rintro ⟨j, hj, hQ⟩
    have hNe : j ≠ i := by
      rintro rfl
      simp [h, HNNLabel.hasQubit] at hQ
    refine ⟨j, by omega, ?_⟩
    rw [hnnRewriteAt_other _ _ _ hNe (by omega)]
    exact hQ

private theorem hnnMarkerScore_increases_of_marker_move (r : HNNRule) {width k i : ℕ}
    {c : ℕ → HNNLabel}
    (h : HNNLocallyAllowed width (2*k) c)
    (hA : r.forwardApplicable width (2*k) c i)
    (hMove : r.movesQubit = false)
    (hNext : HNNLocallyAllowed width (2*k) (hnnRewriteAt c i r.rewrite.toPair)) :
    hnnMarkerScore (2*k) c < hnnMarkerScore (2*k) (hnnRewriteAt c i r.rewrite.toPair) := by
  obtain ⟨hi, _, hPair, hLeft, _⟩ := hA
  have hOldL : c i = r.rewrite.fromPair.1 := congrArg Prod.fst hPair
  have hOldR : c (i+1) = r.rewrite.fromPair.2 := congrArg Prod.snd hPair
  have hNewL := hnnRewriteAt_left c i r.rewrite.toPair
  have hNewR := hnnRewriteAt_right c i r.rewrite.toPair
  have hI : i < 2*k := by omega
  cases r <;> simp only [HNNRule.movesQubit, Bool.true_eq_false] at hMove <;> try contradiction
  · rw [hnnMarkerScore_active h hI hOldL, hnnMarkerScore_active hNext hi hNewR]
    omega
  · rw [hnnMarkerScore_active h hI hOldL, hnnMarkerScore_pusher hNext hi hNewR]
    have hBefore : hnnHasQubitBefore (hnnRewriteAt c i (.data,.pusher)) (i+1) = true :=
      (hnnHasQubitBefore_spec _ _).mpr ⟨i, by omega, by simp [HNNLabel.hasQubit]⟩
    change 2*k+2+i < if hnnHasQubitBefore (hnnRewriteAt c i (.data,.pusher)) (i+1) then _ else _
    rw [ite_eq_left hBefore]
    omega
  · rw [hnnMarkerScore_pusher hNext hi hNewR]
    have hBefore : hnnHasQubitBefore (hnnRewriteAt c i (.data,.pusher)) (i+1) = true :=
      (hnnHasQubitBefore_spec _ _).mpr ⟨i, by omega, by simp [HNNLabel.hasQubit]⟩
    change hnnMarkerScore (2*k) c < if hnnHasQubitBefore (hnnRewriteAt c i (.data,.pusher)) (i+1) then _ else _
    rw [ite_eq_left hBefore]
    have hNone : ∀ j < 2*k, (c j).isMarker ≠ true := by
      intro j hj hjM
      have hBad := hnnLocallyAllowed_marker_unique hNext (by omega : i+1 < 2*k) hj
        (by simp [HNNLabel.isMarker, hNewR, HNNRule.rewrite])
        (show (hnnRewriteAt c i (.data,.pusher) j).isMarker = true by
          rw [hnnRewriteAt_other _ _ _ ?_ ?_]
          · exact hjM
          · rintro rfl; simp [hOldL, HNNRule.rewrite, HNNLabel.isMarker] at hjM
          · rintro rfl; simp [hOldR, HNNRule.rewrite, HNNLabel.isMarker] at hjM)
      rw [← hBad] at hjM
      simp [hOldR, HNNRule.rewrite, HNNLabel.isMarker] at hjM
    rw [hnnMarkerScore_without_marker _ _ hNone]
    omega
  · rw [hnnMarkerScore_pusher h hi hOldR, hnnMarkerScore_pusher hNext hI hNewL]
    change (if hnnHasQubitBefore c (i+1) then _ else _) <
      if hnnHasQubitBefore (hnnRewriteAt c i (.pusher,.idle)) i then _ else _
    rw [hnnHasQubitBefore_push_idle c i hOldL]
    split <;> omega
  · rw [hnnMarkerScore_pusher h hI hOldL, hnnMarkerScore_active hNext hi hNewR]
    obtain ⟨hPos, hDead⟩ := hLeft .dead rfl
    rw [hnnHasQubitBefore_false_of_dead h hPos hI hDead]
    simp
    omega
  · have hNo := hnnNoMarker_after_remove h hi hOldL
    rw [hnnMarkerScore_pusher h hI hOldL]
    change _ < hnnMarkerScore (2*k) (hnnRewriteAt c i (.dead,.data))
    rw [hnnMarkerScore_without_marker _ _ hNo]
    obtain ⟨hPos, hDead⟩ := hLeft .dead rfl
    rw [hnnHasQubitBefore_false_of_dead h hPos hI hDead]
    simp

theorem hnnClockRank_increases (r : HNNRule) {width k i : ℕ} {c : ℕ → HNNLabel}
    (h : HNNLocallyAllowed width (2*k) c)
    (hA : r.forwardApplicable width (2*k) c i)
    (hNext : HNNLocallyAllowed width (2*k) (hnnRewriteAt c i r.rewrite.toPair)) :
    hnnClockRank (2*k) c < hnnClockRank (2*k) (hnnRewriteAt c i r.rewrite.toPair) := by
  cases hM : r.movesQubit
  · have hScore := hnnMarkerScore_increases_of_marker_move r h hA hM hNext
    have hPos := hnnRewriteAt_qubitPositionSum r (2*k) c i hA.1 hA.2.2.1
    simp only [hM, Bool.toNat_false, add_zero] at hPos
    unfold hnnClockRank
    rw [hPos]
    exact Nat.add_lt_add_left hScore _
  · exact hnnClockRank_increases_of_data_move r h hA.1 hA.2.2.1 hM

/-- Every consecutive path that stays inside the locally allowed configurations
has polynomial length, including paths of the wrong qubit count. -/
theorem hnnAllowedPath_length_bound (width k n : ℕ) (c : ℕ → ℕ → HNNLabel)
    (hLocal : ∀ t ≤ n, HNNLocallyAllowed width (2*k) (c t))
    (hSteps : ∀ t < n, ∃ (i : ℕ) (r : HNNRule), r.forwardApplicable width (2*k) (c t) i ∧
      c (t+1) = hnnRewriteAt (c t) i r.rewrite.toPair) :
    n ≤ (4*(2*k)+3)*(2*k)^2+4*(2*k)+2 := by
  have hRank (t : ℕ) (ht : t ≤ n) : t ≤ hnnClockRank (2*k) (c t) := by
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      obtain ⟨i,r,ha,hr⟩ := hSteps t ht
      have hLocalNext : HNNLocallyAllowed width (2*k) (hnnRewriteAt (c t) i r.rewrite.toPair) := by
        rw [← hr]
        exact hLocal (t+1) ht
      have hInc := hnnClockRank_increases r (hLocal t (by omega)) ha hLocalNext
      rw [← hr] at hInc
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt hInc)
  exact (hRank n le_rfl).trans (hnnClockRank_bound (hLocal n le_rfl))

end QMA1D

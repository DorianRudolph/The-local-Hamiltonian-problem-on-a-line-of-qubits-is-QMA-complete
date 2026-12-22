import QMA1D.HNNClockReversal
import QMA1D.HNNGateSweep

/-! The form of every locally allowed configuration with a free initial endpoint. -/

namespace QMA1D

set_option maxHeartbeats 1300000

private theorem hnnInitial_first_pair : ∀ a : HNNLabel,
    hnnAllowedPair .firstPair (.active,a) = true → a = .idle := by
  decide

private theorem hnnInitial_ready_pair : ∀ a b : HNNLabel,
    hnnWithinLabelsAllowed (a,b) = true → 2 < hnnPairPhase (a,b) →
      (a = .data ∨ a = .unborn) ∧ (b = .idle ∨ b = .unborn) := by
  decide

private theorem hnnInitial_idle_follower : ∀ a : HNNLabel,
    hnnAcrossLabelsAllowed (.idle,a) = true → a ≠ .unborn := by
  decide

private theorem hnnInitial_unborn_follower : ∀ pos : HNNBondPosition, ∀ a : HNNLabel,
    hnnAllowedPair pos (.unborn,a) = true → a = .unborn := by
  decide

theorem hnnInitialEndpoint_normal_form {width k : ℕ} {c : ℕ → HNNLabel}
    (hk : 2 ≤ k) (h : HNNLocallyAllowed width (2*k) c)
    (hActive : c 0 = .active) :
    ∃ ℓ, 2 ≤ ℓ ∧ ℓ ≤ k ∧ ∀ j < 2*k, c j = hnnInitialConfiguration ℓ j := by
  have hFirstBond : hnnBondPosition width 0 = .firstPair := by simp [hnnBondPosition]
  have hFirst := h.2.2 0 (by omega)
  rw [hFirstBond,hActive] at hFirst
  have hIdle := hnnInitial_first_pair (c 1) hFirst
  have hFinal : c (2*k-1) = .unborn := by
    have hEnd := h.2.1
    cases hLast : c (2*k-1) <;> simp [hLast,hnnRightAllowed] at hEnd ⊢
    have h0 : (c 0).isMarker = true := by simp [hActive,HNNLabel.isMarker]
    have h1 : (c (2*k-1)).isMarker = true := by simp [hLast,HNNLabel.isMarker]
    have hEq := hnnLocallyAllowed_marker_unique h (by omega) (by omega) h0 h1
    omega
  have hExists : ∃ t, c (2*t+1) = .unborn :=
    ⟨k-1, by rwa [show 2*(k-1)+1 = 2*k-1 by omega]⟩
  let t := Nat.find hExists
  have ht : c (2*t+1) = .unborn := Nat.find_spec hExists
  have htB : t ≤ k-1 := Nat.find_min' hExists (by rwa [show 2*(k-1)+1 = 2*k-1 by omega])
  have ht0 : 0 < t := by
    by_contra! hZero
    have ht' : t = 0 := by omega
    simp [ht',hIdle] at ht
  have hReady (i : ℕ) (hi : 0 < i) (hi' : i < k) := by
    have hn : (c 0).isMarker = true := by simp [hActive,HNNLabel.isMarker]
    have h0 := hnnLocallyAllowed_marker_phase h (by omega) hn
    change hnnConfigurationPhase c 0 = 2 at h0
    have hMob := hnnConfigurationPhase_monotone h (show 0 ≤ i by omega) hi'
    have hn₂ : hnnConfigurationPhase c i ≠ 2 := by
      intro hAt
      exact (Nat.ne_of_lt hi) (hnnConfigurationPhase_active_unique h (by omega) hi' h0 hAt)
    have hp : 2 < hnnConfigurationPhase c i := by omega
    exact hnnInitial_ready_pair (c (2*i)) (c (2*i+1))
      (hnnWithinLabelsAllowed_of_bond width (2*i) _ (by omega) (h.2.2 (2*i) (by omega))) hp
  have hOdd (i : ℕ) (hi : i < t) : c (2*i+1) = .idle := by
    by_cases h0 : i=0
    · simpa [h0] using hIdle
    · have hn : c (2*i+1) ≠ .unborn := Nat.find_min hExists hi
      exact ((hReady i (by omega) (by omega)).2.resolve_right hn)
  have hEven (i : ℕ) (hi : 0 < i) (hlt : i ≤ t) : c (2*i) = .data := by
    have hPrev := hOdd (i-1) (by omega)
    have hP : 2*(i-1)+1 = 2*i-1 := by omega
    rw [hP] at hPrev
    have hAcross := hnnAcrossLabelsAllowed_of_bond width (2*i-1) _ (by omega)
      (h.2.2 (2*i-1) (by omega))
    rw [hPrev,show 2*i-1+1 = 2*i by omega] at hAcross
    exact (hReady i hi (by omega)).1.resolve_right (hnnInitial_idle_follower _ hAcross)
  have hTail (j : ℕ) (hj : 2*t+1 ≤ j) (hL : j < 2*k) : c j = .unborn := by
    induction j, hj using Nat.le_induction with
    | base => exact ht
    | succ j _ ih =>
      have hB := h.2.2 j hL
      rw [ih (by omega)] at hB
      exact hnnInitial_unborn_follower _ _ hB
  refine ⟨t+1, by omega, by omega, fun j hj => ?_⟩
  by_cases h0 : j=0
  · simp [h0,hActive,hnnInitialConfiguration]
  by_cases hLarge : 2*(t+1) ≤ j+1
  · simpa [hnnInitialConfiguration,h0,hLarge] using hTail j (by omega) hj
  · by_cases hParity : j%2=0
    · have hJ : j=2*(j/2) := by omega
      have hData := hEven (j/2) (by omega) (by omega)
      rw [← hJ] at hData
      simpa [hnnInitialConfiguration,h0,hLarge,hParity] using hData
    · have hJ : j=2*(j/2)+1 := by omega
      have hData := hOdd (j/2) (by omega)
      rw [← hJ] at hData
      simpa [hnnInitialConfiguration,h0,hLarge,hParity] using hData

private theorem hnnGateSweep_prefix_step {width carriers k t : ℕ} {c : ℕ → HNNLabel}
    (hw : 2 ≤ width) (hc : 2 ≤ carriers) (hwk : width ≤ k) (hck : carriers ≤ k)
    (htw : t+2 < 2*width) (htc : t+2 < 2*carriers)
    (hAgree : ∀ i < 2*k, c i = hnnGateSweepConfiguration carriers 0 t i) :
    (hnnGateSweepRule carriers t).forwardApplicable width (2*k) c t := by
  have hC := hnnGateSweep_step carriers 0 (2*k) t hc (by omega) (by omega)
  have hW := hnnGateSweep_step width 0 (2*k) t hw (by omega) (by omega)
  simp only [Nat.mul_zero,zero_add] at hC hW
  have hRule : hnnGateSweepRule carriers t = hnnGateSweepRule width t := by
    simp [hnnGateSweepRule, show t+2 ≠ 2*width by omega, show t+2 ≠ 2*carriers by omega]
  refine ⟨by omega,hRule ▸ hW.2.1, ?_, ?_, ?_⟩
  · rw [hAgree t (by omega),hAgree (t+1) (by omega)]
    exact hC.2.2.1
  · intro l hl
    obtain ⟨hi,hl'⟩ := hC.2.2.2.1 l hl
    exact ⟨hi,(hAgree (t-1) (by omega)).trans hl'⟩
  · intro l hl
    obtain ⟨hi,hl'⟩ := hC.2.2.2.2 l hl
    exact ⟨hi,(hAgree (t+2) hi).trans hl'⟩

private theorem hnnGateSweep_wrong_width_forbidden {width carriers : ℕ}
    (hw : 2 ≤ width) (hc : 2 ≤ carriers) (hne : carriers ≠ width) :
    let t := 2*min width carriers-2
    let c := hnnGateSweepConfiguration carriers 0 t
    hnnAllowedPair (hnnBondPosition width t) (c t,c (t+1)) = false := by
  let t := 2*min width carriers-2
  let c := hnnGateSweepConfiguration carriers 0 t
  change hnnAllowedPair (hnnBondPosition width t) (c t,c (t+1)) = false
  have hA : c t = .active := by simp [c,hnnGateSweepConfiguration]
  rw [hA]
  rcases lt_or_gt_of_ne hne with hSmall | hLarge
  · have hT : t = 2*carriers-2 := by simp [t,min_eq_right hSmall.le]
    have hN : c (t+1) = .unborn := by
      simp [c,hnnGateSweepConfiguration,show t+2 ≥ 2*carriers by omega]
    have hEven : t%2=0 := by omega
    have hmod : t%(2*width) = t := Nat.mod_eq_of_lt (by omega)
    have hmod' : (t+2)%(2*width) = t+2 := Nat.mod_eq_of_lt (by omega)
    simp [hN,hnnBondPosition,hEven,hmod,hmod',show t ≠ 0 by omega,hnnAllowedPair]
  · have hT : t = 2*width-2 := by simp [t,min_eq_left hLarge.le]
    have hN : c (t+1) = .idle := by
      simp [c,hnnGateSweepConfiguration,show ¬(t+2 ≥ 2*carriers) by omega,
        show ¬((t+1)%2=0) by omega]
    have hEven : t%2=0 := by omega
    have hmod : t%(2*width) = t := Nat.mod_eq_of_lt (by omega)
    have hmod' : (t+2)%(2*width) = 0 := by rw [show t+2 = 2*width by omega,Nat.mod_self]
    simp [hN,hnnBondPosition,hEven,hmod,hmod',show t ≠ 0 by omega,hnnAllowedPair]

/-- A locally allowed path with both free endpoints must start with the correct carrier count. -/
theorem hnnFreeEndpoints_initial {width k n : ℕ} {c : ℕ → ℕ → HNNLabel}
    (hw : 2 ≤ width) (hwk : width ≤ k)
    (hLocal : ∀ t ≤ n, HNNLocallyAllowed width (2*k) (c t))
    (hSteps : ∀ t < n, ∃ (i : ℕ) (r : HNNRule), r.forwardApplicable width (2*k) (c t) i ∧
      c (t+1) = hnnRewriteAt (c t) i r.rewrite.toPair)
    (hLeft : c 0 0 = .active) (hRight : c n (2*k-1) = .active) :
    ∀ j < 2*k, c 0 j = hnnInitialConfiguration width j := by
  obtain ⟨carriers,hc,hck,hInit⟩ := hnnInitialEndpoint_normal_form (by omega) (hLocal 0 (by omega)) hLeft
  by_cases he : carriers = width
  · rwa [he] at hInit
  exfalso
  let cut := 2*min width carriers-2
  have hCutW : cut+2 ≤ 2*width := by
    have h := min_le_left width carriers
    omega
  have hCutC : cut+2 ≤ 2*carriers := by
    have h := min_le_right width carriers
    omega
  have hPrefix (t : ℕ) (ht : t ≤ n) (ht' : t ≤ cut) :
      ∀ j < 2*k, c t j = hnnGateSweepConfiguration carriers 0 t j := by
    induction t with
    | zero => rw [hnnGateSweep_initial]; exact hInit
    | succ t ih =>
      have hPrev := ih (by omega) (by omega)
      obtain ⟨i,r,hA,hR⟩ := hSteps t (by omega)
      have hExpected := hnnGateSweep_prefix_step hw hc hwk hck (by omega) (by omega) hPrev
      obtain ⟨hi,hr⟩ := hnnForwardApplicable_unique (hLocal t (by omega)) hA hExpected
      subst i r
      intro j hj
      rw [hR, ← hnnGateSweep_rewrite carriers 0 t (by omega)]
      simp only [zero_add]
      by_cases hJ : j=t
      · subst j
        simp only [hnnRewriteAt_left]
      · by_cases hJ' : j=t+1
        · subst j
          simp only [hnnRewriteAt_right]
        · rw [hnnRewriteAt_other _ _ _ hJ hJ',hnnRewriteAt_other _ _ _ hJ hJ']
          exact hPrev j hj
  by_cases hN : cut ≤ n
  · have hBond := (hLocal cut hN).2.2 cut (by omega)
    rw [hPrefix cut hN le_rfl _ (by omega),hPrefix cut hN le_rfl _ (by omega),
      hnnGateSweep_wrong_width_forbidden hw hc he] at hBond
    cases hBond
  · have hAtN := hPrefix n le_rfl (by omega) n (by omega)
    have hMark : (c n n).isMarker = true := by
      simp [hAtN,hnnGateSweepConfiguration,HNNLabel.isMarker]
    have hFinal : (c n (2*k-1)).isMarker = true := by simp [hRight,HNNLabel.isMarker]
    have := hnnLocallyAllowed_marker_unique (hLocal n le_rfl) (by omega) (by omega) hMark hFinal
    omega

end QMA1D

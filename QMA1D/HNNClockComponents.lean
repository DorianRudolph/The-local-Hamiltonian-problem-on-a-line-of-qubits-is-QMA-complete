import QMA1D.HNNCompleteHistory
import QMA1D.ClockPathComponents
import QMA1D.HNNPropagationDiagonals

/-! The permitted configuration graph of the eight-state chain has bounded path components. -/

namespace QMA1D

set_option maxHeartbeats 1500000

abbrev HNNAllowedClock (width rounds : ℕ) :=
  {c : ℕ → HNNLabel // HNNLocallyAllowed width (2*width*rounds) c ∧
    ∀ j, 2*width*rounds ≤ j → c j = .unborn}

def hnnClockStep {width rounds : ℕ} (a b : HNNAllowedClock width rounds) : Prop :=
  ∃ (i : ℕ) (r : HNNRule), r.forwardApplicable width (2*width*rounds) a.val i ∧
    b.val = hnnRewriteAt a.val i r.rewrite.toPair

private theorem hnnRewriteAt_undo (c : ℕ → HNNLabel) (i : ℕ) (p : HNNPair) :
    hnnRewriteAt (hnnRewriteAt c i p) i (c i,c (i+1))=c := by
  funext j
  by_cases hj : j=i
  · subst j
    rw [hnnRewriteAt_left]
  · by_cases hj' : j=i+1
    · subst j
      rw [hnnRewriteAt_right]
    · rw [hnnRewriteAt_other _ _ _ hj hj',hnnRewriteAt_other _ _ _ hj hj']

theorem hnnForwardApplicable_backward {width length i : ℕ} {a : ℕ → HNNLabel} {r : HNNRule}
    (h : r.forwardApplicable width length a i) :
    r.backwardApplicable width length (hnnRewriteAt a i r.rewrite.toPair) i := by
  obtain ⟨hb,hAt,_,hl,hr⟩ := h
  refine ⟨hb,hAt,by simp only [hnnRewriteAt_left,hnnRewriteAt_right,Prod.mk.eta],?_,?_⟩
  · intro l hp
    obtain ⟨hI,hL⟩ := hl l hp
    exact ⟨hI,(hnnRewriteAt_other _ _ _ (by omega) (by omega)).trans hL⟩
  · intro l hp
    obtain ⟨hI,hR⟩ := hr l hp
    exact ⟨hI,(hnnRewriteAt_other _ _ _ (by omega) (by omega)).trans hR⟩

theorem hnnClockStep_unique_next {width rounds : ℕ} {a b c : HNNAllowedClock width rounds}
    (hb : hnnClockStep a b) (hc : hnnClockStep a c) : b=c := by
  obtain ⟨i,r,hI,hR⟩ := hb
  obtain ⟨j,s,hJ,hS⟩ := hc
  have hP := a.property.1
  simp only [Nat.mul_assoc] at hI hJ hP
  obtain ⟨hi,hr⟩ := hnnForwardApplicable_unique hP hI hJ
  subst j s
  exact Subtype.ext (hR.trans hS.symm)

theorem hnnClockStep_unique_prev {width rounds : ℕ} (hw : 2 ≤ width) {a b c : HNNAllowedClock width rounds}
    (ha : hnnClockStep a c) (hb : hnnClockStep b c) : a=b := by
  obtain ⟨i,r,hI,hR⟩ := ha
  obtain ⟨j,s,hJ,hS⟩ := hb
  have hI' := hnnForwardApplicable_backward hI
  have hJ' := hnnForwardApplicable_backward hJ
  rw [← hR] at hI'
  rw [← hS] at hJ'
  obtain ⟨hi,hr⟩ := hnnBackwardApplicable_unique hw c.property.1 hI' hJ'
  subst j s
  have hUndoA : hnnRewriteAt c.val i r.rewrite.fromPair = a.val := by
    rw [hR,← hI.2.2.1,hnnRewriteAt_undo]
  have hUndoB : hnnRewriteAt c.val i r.rewrite.fromPair = b.val := by
    rw [hS,← hJ.2.2.1,hnnRewriteAt_undo]
  exact Subtype.ext (hUndoA.symm.trans hUndoB)

private noncomputable def hnnClockChoose {C : Type*} (P : C → Prop) : Option C := by
  classical
  exact if h : ∃ x, P x then some (Classical.choose h) else none

private theorem hnnClockChoose_spec {C : Type*} (P : C → Prop) (hU : ∀ x y, P x → P y → x=y) (x : C) :
    hnnClockChoose P = some x ↔ P x := by
  classical
  unfold hnnClockChoose
  split
  · rename_i h
    have hP := Classical.choose_spec h
    refine ⟨fun hX => (Option.some.inj hX) ▸ hP, fun hx => congrArg some (hU _ _ hP hx)⟩
  · rename_i h
    refine ⟨by simp,fun hx => (h ⟨x,hx⟩).elim⟩

noncomputable def hnnClockGraph (width rounds : ℕ) (hw : 2 ≤ width) : ClockPathGraph (HNNAllowedClock width rounds) where
  next a := hnnClockChoose (hnnClockStep a)
  prev b := hnnClockChoose (fun a => hnnClockStep a b)
  rank a := hnnClockRank (2*width*rounds) a.val
  rankLimit := let L := 2*width*rounds; (4*L+3)*L^2+4*L+2
  rank_le a := by
    have h := a.property.1
    simp only [Nat.mul_assoc] at h ⊢
    exact hnnClockRank_bound h
  inverse a b := by
    rw [hnnClockChoose_spec _ (fun _ _ => hnnClockStep_unique_next),
      hnnClockChoose_spec _ (fun _ _ => hnnClockStep_unique_prev hw)]
  increases a b h := by
    obtain ⟨i,r,hA,hR⟩ := (hnnClockChoose_spec _ (fun _ _ => hnnClockStep_unique_next) b).mp h
    have h := a.property.1
    have hb := b.property.1
    rw [hR] at hb
    simp only [Nat.mul_assoc] at hA h hb ⊢
    rw [hR]
    exact hnnClockRank_increases r h hA hb

theorem hnnClockGraph_next_iff {width rounds : ℕ} (hw : 2 ≤ width)
    (a b : HNNAllowedClock width rounds) : (hnnClockGraph width rounds hw).next a=some b ↔ hnnClockStep a b :=
  hnnClockChoose_spec _ (fun _ _ => hnnClockStep_unique_next) _

theorem hnnClockGraph_prev_iff {width rounds : ℕ} (hw : 2 ≤ width)
    (a b : HNNAllowedClock width rounds) : (hnnClockGraph width rounds hw).prev b=some a ↔ hnnClockStep a b :=
  hnnClockChoose_spec _ (fun _ _ => hnnClockStep_unique_prev hw) _

private theorem hnnClockForward_not_final {width rounds i : ℕ} {a : ℕ → HNNLabel} {r : HNNRule}
    (hLocal : HNNLocallyAllowed width (2*width*rounds) a)
    (h : r.forwardApplicable width (2*width*rounds) a i) : a (2*width*rounds-1) ≠ .active := by
  intro hEnd
  obtain ⟨j,hj,hD⟩ := hnnForwardDiagonal_of_applicable h
  simp only [Nat.mul_assoc] at hLocal hj hEnd
  rw [hnnForwardDiagonal_absent_at_final hLocal hEnd j hj] at hD
  cases hD

theorem hnnClockGraph_next_none_at_final {width rounds : ℕ} (hw : 2 ≤ width)
    (a : HNNAllowedClock width rounds) (ha : a.val (2*width*rounds-1)=.active) :
    (hnnClockGraph width rounds hw).next a=none := by
  cases h : (hnnClockGraph width rounds hw).next a with
  | none => rfl
  | some b =>
    obtain ⟨i,r,hA,_⟩ := (hnnClockGraph_next_iff hw a b).mp h
    exact (hnnClockForward_not_final a.property.1 hA ha).elim

theorem hnnClockGraph_prev_none_at_initial {width rounds : ℕ} (hw : 2 ≤ width) (hr : 0<rounds)
    (a : HNNAllowedClock width rounds) (ha : a.val 0=.active) : (hnnClockGraph width rounds hw).prev a=none := by
  cases h : (hnnClockGraph width rounds hw).prev a with
  | none => rfl
  | some b =>
    obtain ⟨i,r,hA,hR⟩ := (hnnClockGraph_prev_iff hw b a).mp h
    have h' := hnnForwardApplicable_backward hA
    rw [← hR] at h'
    have hF := hnnBackwardApplicable_reverse hw h'
    have hE : hnnReverseConfiguration (2*width*rounds) a.val (2*width*rounds-1)=.active := by
      simp [hnnReverseConfiguration,ha,HNNLabel.reverse]
    exact (hnnClockForward_not_final (hnnReverseConfiguration_allowed hw a.property.1) hF hE).elim

theorem hnnClockGraph_follow_run {width rounds : ℕ} (hw : 2 ≤ width)
    {a : HNNAllowedClock width rounds} {c : ℕ → HNNLabel}
    (h : HNNAllowedRun width (2*width*rounds) a.val c) :
    ∃ (b : HNNAllowedClock width rounds) (n : ℕ), b.val=c ∧ (hnnClockGraph width rounds hw).follow a n=some b := by
  induction h with
  | refl => exact ⟨a,0,rfl,rfl⟩
  | @extend d i r hRun hA hLocal _ ih =>
    obtain ⟨b,n,hB,hN⟩ := ih
    have hTail (j : ℕ) (hj : 2*width*rounds≤j) : hnnRewriteAt d i r.rewrite.toPair j=.unborn := by
      have hI := hA.1
      rw [hnnRewriteAt_other _ _ _ (by omega) (by omega),← hB]
      exact b.property.2 j hj
    let b' : HNNAllowedClock width rounds := ⟨_,hLocal,hTail⟩
    refine ⟨b',n+1,rfl,?_⟩
    rw [ClockPathGraph.follow,hN]
    apply (hnnClockGraph_next_iff hw b b').mpr
    exact ⟨i,r,hB ▸ hA,by rw [hB]⟩

theorem hnnClockGraph_two_free_ends {width rounds : ℕ} (hw : 2 ≤ width) (hr : 0<rounds)
    (a : HNNAllowedClock width rounds) (hStart : a.val 0=.active)
    (hEnd : ((hnnClockGraph width rounds hw).pathVertex a ((hnnClockGraph width rounds hw).pathEndIndex a)).val
      (2*width*rounds-1)=.active) :
    a.val=hnnInitialConfiguration width := by
  let g := hnnClockGraph width rounds hw
  let n := g.pathEndIndex a
  let c (t : ℕ) := (g.pathVertex a t).val
  have hLocal (t : ℕ) (_ : t≤n) : HNNLocallyAllowed width (2*(width*rounds)) (c t) := by
    simpa only [Nat.mul_assoc] using (g.pathVertex a t).property.1
  have hStep (t : ℕ) (ht : t<n) : ∃ (i : ℕ) (r : HNNRule), r.forwardApplicable width (2*(width*rounds)) (c t) i ∧
      c (t+1) = hnnRewriteAt (c t) i r.rewrite.toPair := by
    have hNext := g.pathVertex_next a t ht
    have h := (hnnClockGraph_next_iff hw _ _).mp hNext
    simpa only [hnnClockStep,Nat.mul_assoc,c] using h
  have hW : width≤width*rounds := by
    simpa using Nat.mul_le_mul_left width (show 1≤rounds by omega)
  have hCorrect := hnnFreeEndpoints_initial hw hW hLocal hStep (by simpa only [c,ClockPathGraph.pathVertex_zero] using hStart)
    (by simpa only [c,n,g,Nat.mul_assoc] using hEnd)
  funext j
  by_cases hj : j<2*width*rounds
  · simpa only [c,ClockPathGraph.pathVertex_zero] using hCorrect j (by simpa only [Nat.mul_assoc] using hj)
  · rw [a.property.2 j (by omega)]
    have hL : 2*width≤2*width*rounds := Nat.le_mul_of_pos_right _ hr
    simp [hnnInitialConfiguration,show j≠0 by omega,show 2*width≤j+1 by omega]

theorem hnnClockGraph_legalPath {width rounds : ℕ} (hw : 2 ≤ width) (hr : 0<rounds) :
    ∃ a : HNNAllowedClock width rounds, a.val=hnnInitialConfiguration width ∧
      (hnnClockGraph width rounds hw).prev a=none ∧
      ((hnnClockGraph width rounds hw).pathVertex a ((hnnClockGraph width rounds hw).pathEndIndex a)).val
        (2*width*rounds-1)=.active := by
  let L := 2*width*rounds
  let g := hnnClockGraph width rounds hw
  have hW : 2*width≤L := Nat.le_mul_of_pos_right _ hr
  have hIn := hnnGateSweepConfiguration_allowed width 0 L 0 hw (by omega) (by simpa using hW)
  simp only [Nat.mul_zero,hnnGateSweep_initial] at hIn
  let a : HNNAllowedClock width rounds := ⟨hnnInitialConfiguration width,hIn,fun j hj => by
    simp [hnnInitialConfiguration,show j≠0 by omega,show 2*width≤j+1 by omega]⟩
  obtain ⟨c,hC,hRun⟩ := hnnCompleteHistory width rounds hw hr
  obtain ⟨b,n,hB,hN⟩ := hnnClockGraph_follow_run hw (a := a) hRun
  have hN' : g.follow a n=some b := hN
  have hE : b.val (L-1)=.active := by rw [hB]; exact hC
  have hTerminal : g.next b=none := hnnClockGraph_next_none_at_final hw b hE
  have hEq : n=g.pathEndIndex a := by
    have hLe := g.follow_implies_le_end hN'
    by_contra! h
    have hNext : g.follow a (n+1)=none := by rw [ClockPathGraph.follow,hN']; exact hTerminal
    obtain ⟨d,hD⟩ := g.follow_exists_to_end a (n+1) (by omega)
    rw [hD] at hNext
    cases hNext
  refine ⟨a,rfl,hnnClockGraph_prev_none_at_initial hw hr a (by simp [a,hnnInitialConfiguration]),?_⟩
  change (g.pathVertex a (g.pathEndIndex a)).val (L-1)=.active
  rw [← hEq,ClockPathGraph.pathVertex,hN']
  exact hE

end QMA1D

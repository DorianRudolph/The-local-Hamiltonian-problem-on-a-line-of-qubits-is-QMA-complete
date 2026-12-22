import QMA1D.HNNGateAddresses

/-! Legal paths consist of the gate sweeps separated by gate-free shifts. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000

noncomputable section

attribute [local irreducible] hnnClockGraph

def hnnClockStepWith {width rounds : ℕ} (P : HNNRule → Prop) (a b : HNNAllowedClock width rounds) : Prop :=
  ∃ (i : ℕ) (r : HNNRule), r.forwardApplicable width (2*width*rounds) a.val i ∧
    b.val = hnnRewriteAt a.val i r.rewrite.toPair ∧ P r

theorem hnnClockGraph_follow_rule_run {width rounds : ℕ} (hw : 2≤width) {P : HNNRule → Prop}
    {a : HNNAllowedClock width rounds} {c : ℕ → HNNLabel}
    (h : HNNAllowedRunWith width (2*width*rounds) P a.val c) :
    let g := hnnClockGraph width rounds hw
    ∃ (b : HNNAllowedClock width rounds) (n : ℕ), b.val=c ∧ g.follow a n=some b ∧
      ∀ k<n, ∃ d d', g.follow a k=some d ∧ g.follow a (k+1)=some d' ∧ hnnClockStepWith P d d' := by
  let g := hnnClockGraph width rounds hw
  change ∃ b n, b.val=c ∧ g.follow a n=some b ∧ _ 
  induction h with
  | refl => exact ⟨a,0,rfl,rfl,fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
  | @extend d i r hRun hA hLocal hRule ih =>
    obtain ⟨b,n,hB,hN,hSteps⟩ := ih
    have hTail (j : ℕ) (hj : 2*width*rounds≤j) : hnnRewriteAt d i r.rewrite.toPair j=.unborn := by
      have hI := hA.1
      rw [hnnRewriteAt_other _ _ _ (by omega) (by omega),← hB]
      exact b.property.2 j hj
    let b' : HNNAllowedClock width rounds := ⟨_,hLocal,hTail⟩
    have hA' : r.forwardApplicable width (2*width*rounds) b.val i := hB ▸ hA
    have hR : b'.val=hnnRewriteAt b.val i r.rewrite.toPair := by rw [hB]
    have hNB : g.follow a (n+1)=some b' := by
      rw [ClockPathGraph.follow,hN]
      exact (hnnClockGraph_next_iff hw b b').mpr ⟨i,r,hA',hR⟩
    refine ⟨b',n+1,rfl,hNB,fun k hk => ?_⟩
    by_cases hK : k<n
    · exact hSteps k hK
    · have hEq : k=n := by omega
      subst k
      exact ⟨b,b',hN,hNB,i,r,hA',hR,hRule⟩

theorem hnnClockGateSweep_follow {width rounds round : ℕ} (hw : 2≤width) (hr : round<rounds)
    (a : HNNAllowedClock width rounds)
    (hA : a.val=hnnGateSweepConfiguration width (2*width*round) 0)
    (t : ℕ) (ht : t<2*width) :
    ∃ b : HNNAllowedClock width rounds,
      (hnnClockGraph width rounds hw).follow a t=some b ∧
      b.val=hnnGateSweepConfiguration width (2*width*round) t := by
  let g := hnnClockGraph width rounds hw
  have hL : 2*width*(round+1)≤2*width*rounds := Nat.mul_le_mul_left _ (by omega)
  induction t with
  | zero => exact ⟨a,rfl,hA⟩
  | succ t ih =>
    obtain ⟨b,hN,hB⟩ := ih (by omega)
    let r := hnnGateSweepRule width t
    let i := 2*width*round+t
    have hStep : r.forwardApplicable width (2*width*rounds) b.val i :=
      hB ▸ hnnGateSweep_step width round (2*width*rounds) t hw ht hL
    have hC : hnnRewriteAt b.val i r.rewrite.toPair=hnnGateSweepConfiguration width (2*width*round) (t+1) := by
      rw [hB]
      exact hnnGateSweep_rewrite width (2*width*round) t ht
    have hLocal := hnnGateSweepConfiguration_allowed width round (2*width*rounds) (t+1) hw ht hL
    have hTail (j : ℕ) (hj : 2*width*rounds≤j) : hnnRewriteAt b.val i r.rewrite.toPair j=.unborn := by
      have hI := hStep.1
      rw [hnnRewriteAt_other _ _ _ (by omega) (by omega)]
      exact b.property.2 j hj
    let c : HNNAllowedClock width rounds := ⟨_, hC.symm ▸ hLocal,hTail⟩
    refine ⟨c,?_ ,hC⟩
    rw [ClockPathGraph.follow,hN]
    exact (hnnClockGraph_next_iff hw b c).mpr ⟨i,r,hStep,rfl⟩

theorem hnnClockGateSweep_follow_step {width rounds round : ℕ} (hw : 2≤width) (hr : round<rounds)
    (a : HNNAllowedClock width rounds) (hA : a.val=hnnGateSweepConfiguration width (2*width*round) 0)
    (t : ℕ) (ht : t+1<2*width) :
    let g := hnnClockGraph width rounds hw
    ∃ b c : HNNAllowedClock width rounds,
      g.follow a t=some b ∧ g.follow a (t+1)=some c ∧
      b.val=hnnGateSweepConfiguration width (2*width*round) t ∧
      (hnnGateSweepRule width t).forwardApplicable width (2*width*rounds) b.val (2*width*round+t) ∧
      c.val=hnnRewriteAt b.val (2*width*round+t) (hnnGateSweepRule width t).rewrite.toPair := by
  obtain ⟨b,hB,hBV⟩ := hnnClockGateSweep_follow hw hr a hA t (by omega)
  obtain ⟨c,hC,hCV⟩ := hnnClockGateSweep_follow hw hr a hA (t+1) ht
  refine ⟨b,c,hB,hC,hBV,?_ ,?_⟩
  · rw [hBV]
    exact hnnGateSweep_step width round (2*width*rounds) t hw ht (Nat.mul_le_mul_left _ (by omega))
  · rw [hBV,hCV,hnnGateSweep_rewrite width _ t ht]

theorem hnnClockBetweenRounds_follow {width rounds round : ℕ} (hw : 2≤width) (hr : round+1<rounds)
    (a : HNNAllowedClock width rounds)
    (hA : a.val=hnnGateSweepConfiguration width (2*width*round) (2*width-1)) :
    let g := hnnClockGraph width rounds hw
    ∃ (b : HNNAllowedClock width rounds) (n : ℕ),
      b.val=hnnGateSweepConfiguration width (2*width*(round+1)) 0 ∧ g.follow a n=some b ∧
      ∀ k<n, ∃ d d', g.follow a k=some d ∧ g.follow a (k+1)=some d' ∧
        hnnClockStepWith (fun r => r≠.gate) d d' :=
  hnnClockGraph_follow_rule_run hw
    (hA.symm ▸ hnnBetweenRounds_run width round (2*width*rounds) hw (Nat.mul_le_mul_left _ (by omega)))

end
end QMA1D

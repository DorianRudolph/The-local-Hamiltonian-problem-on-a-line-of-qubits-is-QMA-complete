import QMA1D.HNNWireGates
import QMA1D.ClockPathEnergyComponents

/-! Every legal clock edge is either an administrative move or a scheduled circuit gate. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

noncomputable section

attribute [local irreducible] hnnClockGraph

def hnnScheduledClockStep {width rounds : ℕ} (a b : HNNAllowedClock width rounds) : Prop :=
  hnnClockStepWith (fun r => r≠.gate) a b ∨
    ∃ (round t : ℕ), round<rounds ∧ t+1<2*width ∧ t%2=1 ∧
      a.val=hnnGateSweepConfiguration width (2*width*round) t ∧
      HNNRule.gate.forwardApplicable width (2*width*rounds) a.val (2*width*round+t) ∧
      b.val=hnnRewriteAt a.val (2*width*round+t) HNNRule.gate.rewrite.toPair

namespace ClockPathGraph

def FollowsWith {C : Type*} (g : ClockPathGraph C) (P : C → C → Prop) (a b : C) (n : ℕ) : Prop :=
  g.follow a n=some b ∧ ∀ k<n, ∃ u v, g.follow a k=some u ∧ g.follow a (k+1)=some v ∧ P u v

theorem FollowsWith.zero {C : Type*} {g : ClockPathGraph C} {P : C → C → Prop} (a : C) :
    g.FollowsWith P a a 0 :=
  ⟨rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem FollowsWith.trans {C : Type*} {g : ClockPathGraph C} {P : C → C → Prop}
    {a b c : C} {n m : ℕ} (h : g.FollowsWith P a b n) (h' : g.FollowsWith P b c m) :
    g.FollowsWith P a c (n+m) := by
  refine ⟨?_,?_⟩
  · rw [g.follow_add,h.1]
    exact h'.1
  · intro k hk
    by_cases hK : k<n
    · exact h.2 k hK
    · let j := k-n
      obtain ⟨u,v,hU,hV,hP⟩ := h'.2 j (by dsimp only [j]; omega)
      have hEq : k=n+j := by dsimp only [j]; omega
      refine ⟨u,v,?_ ,?_ ,hP⟩
      · rw [hEq,g.follow_add,h.1]; exact hU
      · rw [hEq,Nat.add_assoc,g.follow_add,h.1]; exact hV

end ClockPathGraph

theorem hnnGateSweep_scheduled {width rounds round : ℕ} (hw : 2≤width) (hr : round<rounds)
    (a : HNNAllowedClock width rounds) (hA : a.val=hnnGateSweepConfiguration width (2*width*round) 0) :
    let g := hnnClockGraph width rounds hw
    ∃ b, b.val=hnnGateSweepConfiguration width (2*width*round) (2*width-1) ∧
      g.FollowsWith hnnScheduledClockStep a b (2*width-1) := by
  obtain ⟨b,hB,hBV⟩ := hnnClockGateSweep_follow hw hr a hA (2*width-1) (by omega)
  refine ⟨b,hBV,hB,fun k hk => ?_⟩
  obtain ⟨u,v,hU,hV,hUV,hApplic,hShape⟩ := hnnClockGateSweep_follow_step hw hr a hA k (by omega)
  refine ⟨u,v,hU,hV,?_⟩
  by_cases hOdd : k%2=1
  · have hRule : hnnGateSweepRule width k=.gate := by
      simp [hnnGateSweepRule,hOdd,show k≠0 by omega]
    exact Or.inr ⟨round,k,hr,by omega,hOdd,hUV,hRule ▸ hApplic,hRule ▸ hShape⟩
  · have hRule : hnnGateSweepRule width k≠.gate := by
      by_cases h0 : k=0 <;> by_cases hf : k+2=2*width <;> simp [hnnGateSweepRule,hOdd,h0,hf]
    exact Or.inl ⟨_,_,hApplic,hShape,hRule⟩

theorem hnnLegalPath_scheduled {width rounds : ℕ} (hw : 2≤width) (hr : 0<rounds)
    (s : HNNAllowedClock width rounds) (hS : s.val=hnnInitialConfiguration width) :
    let g := hnnClockGraph width rounds hw
    g.FollowsWith hnnScheduledClockStep s (g.pathVertex s (g.pathEndIndex s)) (g.pathEndIndex s) := by
  let g := hnnClockGraph width rounds hw
  have hStart (r : ℕ) (hR : r<rounds) :
      ∃ (c : HNNAllowedClock width rounds) (k : ℕ),
      c.val=hnnGateSweepConfiguration width (2*width*r) 0 ∧ g.FollowsWith hnnScheduledClockStep s c k := by
    induction r with
    | zero =>
      refine ⟨s,0,?_ ,ClockPathGraph.FollowsWith.zero s⟩
      rwa [Nat.mul_zero,hnnGateSweep_initial]
    | succ r ih =>
      obtain ⟨c,k,hC,hRun⟩ := ih (by omega)
      obtain ⟨d,hD,hSweep⟩ := hnnGateSweep_scheduled hw (by omega : r<rounds) c hC
      obtain ⟨e,j,hE,hFollow,hSteps⟩ := hnnClockBetweenRounds_follow hw hR d hD
      have hShift : g.FollowsWith hnnScheduledClockStep d e j := by
        refine ⟨hFollow,fun i hi => ?_⟩
        obtain ⟨u,v,hU,hV,hS⟩ := hSteps i hi
        exact ⟨u,v,hU,hV,Or.inl hS⟩
      exact ⟨e,_,hE,(hRun.trans hSweep).trans hShift⟩
  obtain ⟨c,k,hC,hRun⟩ := hStart (rounds-1) (by omega)
  obtain ⟨d,hD,hSweep⟩ := hnnGateSweep_scheduled hw (by omega : rounds-1<rounds) c hC
  let n := k+(2*width-1)
  have hTrace : g.FollowsWith hnnScheduledClockStep s d n := hRun.trans hSweep
  have hD' : d.val (2*width*rounds-1)=.active := by
    have hRound : rounds=(rounds-1)+1 := by omega
    have hEq : 2*width*rounds-1=2*width*(rounds-1)+(2*width-1) := by
      conv_lhs => rw [hRound,Nat.mul_succ]
      omega
    rw [hD,hEq]
    simp [hnnGateSweepConfiguration]
  have hLast : g.next d=none := hnnClockGraph_next_none_at_final hw d hD'
  have hn : n=g.pathEndIndex s := by
    apply le_antisymm (g.follow_implies_le_end hTrace.1)
    by_contra! h
    obtain ⟨a,hA⟩ := g.follow_exists_to_end s (n+1) (Nat.succ_le_of_lt h)
    rw [ClockPathGraph.follow,hTrace.1,Option.bind_some,hLast] at hA
    cases hA
  have hd : g.pathVertex s n=d := by rw [ClockPathGraph.pathVertex,hTrace.1]; rfl
  change g.FollowsWith hnnScheduledClockStep s (g.pathVertex s (g.pathEndIndex s)) (g.pathEndIndex s)
  rw [← hn,hd]
  exact hTrace

theorem hnnLegalPath_edge_scheduled {width rounds : ℕ} (hw : 2≤width) (hr : 0<rounds)
    (s : (hnnClockGraph width rounds hw).PathStart) (hS : s.val.val=hnnInitialConfiguration width)
    (k : Fin ((hnnClockGraph width rounds hw).pathEndIndex s.val)) :
    let e := (hnnClockGraph width rounds hw).componentEdge s k
    hnnScheduledClockStep e.source e.target := by
  let g := hnnClockGraph width rounds hw
  let e := g.componentEdge s k
  obtain ⟨u,v,hU,hV,h⟩ := (hnnLegalPath_scheduled hw hr s.val hS).2 k.val k.isLt
  have hu : e.source=u := by change g.pathVertex s.val k.val=u; rw [ClockPathGraph.pathVertex,hU]; rfl
  have hv : e.target=v := by change g.pathVertex s.val (k.val+1)=v; rw [ClockPathGraph.pathVertex,hV]; rfl
  change hnnScheduledClockStep e.source e.target
  rwa [hu,hv]

end
end QMA1D

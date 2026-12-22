import QMA1D.HNNCircuitSweepSemantics

/-! Running the clock with a padded gate schedule agrees with running the given circuit. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

noncomputable section

attribute [local irreducible] hnnClockGraph

def hnnWireInstructionMatrix {width : ℕ} (a : Fin (width-1) × Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin width → Bool) (Fin width → Bool) ℂ :=
  if a.2=1 then 1 else hnnWireAdjacentMatrix a.2 a.1.val

def hnnEvaluateAdjacentCircuit {width : ℕ} (gates : List (Fin (width-1) × Matrix (Fin 4) (Fin 4) ℂ))
    (v : EuclideanSpace ℂ (Fin width → Bool)) : EuclideanSpace ℂ (Fin width → Bool) :=
  gates.foldl (fun w a => WithLp.toLp 2 ((hnnWireInstructionMatrix a).mulVec w.ofLp)) v

theorem hnnWireEvaluation_scheduled_sweep {width : ℕ} (hw : 2≤width)
    (gates : List (Fin (width-1) × Matrix (Fin 4) (Fin 4) ℂ)) (r : Fin gates.length)
    (s : (hnnClockGraph width (gates.length+1) hw).PathStart) (hs : s.val.val=hnnInitialConfiguration width)
    (v : EuclideanSpace ℂ (Fin width → Bool)) (start : ℕ) (a : HNNAllowedClock width (gates.length+1))
    (hStart : (hnnClockGraph width (gates.length+1) hw).follow s.val start=some a)
    (hA : a.val=hnnGateSweepConfiguration width (2*width*(r.val+1)) 0)
    (hEnd : start+(2*width-1)≤(hnnClockGraph width (gates.length+1) hw).pathEndIndex s.val) :
    let E := hnnLegalPathWireEvaluation hw (show 0<gates.length+1 from by omega) (hnnScheduledGateMatrix gates) s hs v
    E (start+(2*width-1)) hEnd =
      WithLp.toLp 2 ((hnnWireInstructionMatrix gates[r.val]).mulVec (E start (by omega)).ofLp) := by
  let k := 2*gates[r.val].1.val+1
  have hk : k<2*width-1 := by
    have := gates[r.val].1.isLt
    dsimp only [k]
    omega
  have h := hnnWireEvaluation_one_instruction hw (show 0<gates.length+1 from by omega) (hnnScheduledGateMatrix gates)
    s hs v start (2*width-1) k hEnd (hnnWireInstructionMatrix gates[r.val])
  refine (h ?_).trans (ite_eq_left hk)
  intro i hi
  have hR : r.val+1<gates.length+1 := Nat.succ_lt_succ r.isLt
  have hStep := hnnWireStep_at_sweep hw hR (hnnScheduledGateMatrix gates) s hs start a hStart hA i
    (by omega) (by omega)
  dsimp only at hStep
  have hSlot :
      hnnScheduledGateMatrix gates ⟨2*width*(r.val+1)+i,by
        have hWidth := Nat.mul_le_mul_left (2*width) (show r.val+2≤gates.length+1 by omega)
        rw [show r.val+2=(r.val+1)+1 by omega,Nat.mul_succ] at hWidth
        omega⟩ =
      if i=k then gates[r.val].2 else 1 := by
    rw [hnnScheduledGateMatrix]
    change (hnnWireGateSlot width gates (2*width*(r.val+1)+i)).getD 1=_
    rw [hnnWireGateSlot_later width hw gates r i (by omega)]
    change (if i=k then some gates[r.val].2 else none).getD 1=_
    split <;> rfl
  rw [hStep,hSlot]
  by_cases hI : i=k
  · have hOdd : k%2=1 := by dsimp only [k]; omega
    have hIndex : k/2=gates[r.val].1.val := by dsimp only [k]; omega
    by_cases hG : gates[r.val].2=1 <;> simp [hI,hOdd,hIndex,hnnWireInstructionMatrix,hG]
  · simp [hI]

theorem hnnWireEvaluation_padding_sweep {width : ℕ} (hw : 2≤width)
    (gates : List (Fin (width-1) × Matrix (Fin 4) (Fin 4) ℂ))
    (s : (hnnClockGraph width (gates.length+1) hw).PathStart) (hs : s.val.val=hnnInitialConfiguration width)
    (v : EuclideanSpace ℂ (Fin width → Bool))
    (hEnd : 2*width-1≤(hnnClockGraph width (gates.length+1) hw).pathEndIndex s.val) :
    hnnLegalPathWireEvaluation hw (show 0<gates.length+1 from by omega) (hnnScheduledGateMatrix gates) s hs v (2*width-1) hEnd=v := by
  have h := hnnWireEvaluation_one_instruction hw (show 0<gates.length+1 from by omega) (hnnScheduledGateMatrix gates)
    s hs v 0 (2*width-1) (2*width-1) (by simpa only [zero_add] using hEnd) 1
  simp only [lt_self_iff_false,ite_false,hnnLegalPathWireEvaluation,zero_add] at h
  apply h
  intro i hi
  have hA : s.val.val=hnnGateSweepConfiguration width (2*width*0) 0 := by
    rwa [Nat.mul_zero,hnnGateSweep_initial]
  have hStep := hnnWireStep_at_sweep hw (show 0<gates.length+1 from by omega) (hnnScheduledGateMatrix gates) s hs
    0 s.val rfl hA i (by omega) (by simp only [zero_add]; omega)
  have hId : hnnScheduledGateMatrix gates ⟨2*width*0+i,by
      have hh := Nat.le_mul_of_pos_right (2*width) (show 0<gates.length+1 from by omega)
      simp only [Nat.mul_zero,zero_add]
      omega⟩=1 :=
    hnnScheduledGateMatrix_first gates _ (by simp only [Nat.mul_zero,zero_add]; omega)
  simpa only [hId,ne_eq,not_true_eq_false,and_false,ite_false,zero_add,if_neg (Nat.ne_of_lt hi)] using hStep

theorem hnnRunVerifierWires_schedule_exact {width : ℕ} (hw : 2≤width)
    (gates : List (Fin (width-1) × Matrix (Fin 4) (Fin 4) ℂ))
    (v : EuclideanSpace ℂ (Fin width → Bool)) :
    hnnRunVerifierWires (rounds := gates.length+1) hw (by omega) (hnnScheduledGateMatrix gates) v =
      hnnEvaluateAdjacentCircuit gates v := by
  let R := gates.length+1
  have hr : 0<R := by dsimp only [R]; omega
  let g := hnnClockGraph width R hw
  let s := hnnVerifierPathStart hw hr
  have hs : s.val.val=hnnInitialConfiguration width := hnnVerifierPathStart_initial hw hr
  let G := hnnScheduledGateMatrix gates
  let E := hnnLegalPathWireEvaluation hw hr G s hs v
  let M := 2*width-1
  have hM : M<2*width := by dsimp only [M]; omega
  have hPadding : s.val.val=hnnGateSweepConfiguration width (2*width*0) 0 := by
    rwa [Nat.mul_zero,hnnGateSweep_initial]
  have hRoute (r : ℕ) (hR : r≤gates.length) :
      ∃ (c : HNNAllowedClock width R) (n : ℕ) (hn : n≤g.pathEndIndex s.val),
        g.follow s.val n=some c ∧
        c.val=hnnGateSweepConfiguration width (2*width*r) M ∧
        E n hn=hnnEvaluateAdjacentCircuit (gates.take r) v := by
    induction r with
    | zero =>
      obtain ⟨b,hB,hBV⟩ := hnnClockGateSweep_follow hw hr s.val hPadding M hM
      have hN := g.follow_implies_le_end hB
      exact ⟨b,M,hN,hB,hBV,hnnWireEvaluation_padding_sweep hw gates s hs v hN⟩
    | succ r ih =>
      have hr' : r<gates.length := by omega
      obtain ⟨b,n,hn,hN,hBV,hE⟩ := ih hr'.le
      have hR' : r+1<R := by dsimp only [R]; omega
      obtain ⟨a,k,hA,hK,hMoves⟩ := hnnClockBetweenRounds_follow hw hR' b hBV
      let start := n+k
      have hStart : g.follow s.val start=some a := by
        change g.follow s.val (n+k)=some a
        rw [g.follow_add,hN]; exact hK
      obtain ⟨c,hC,hCV⟩ := hnnClockGateSweep_follow hw hR' a hA M hM
      have hC' : g.follow s.val (start+M)=some c := by rw [g.follow_add,hStart]; exact hC
      have hEnd := g.follow_implies_le_end hC'
      have hS := g.follow_implies_le_end hStart
      have hMove : E start hS=E n hn :=
        hnnWireEvaluation_moveRun hw hr G s hs v n k b hN hMoves hS
      have hGate := hnnWireEvaluation_scheduled_sweep hw gates ⟨r,hr'⟩ s hs v start a hStart hA hEnd
      refine ⟨c,start+M,hEnd,hC',hCV,?_⟩
      change E (start+M) hEnd=_
      rw [show E (start+M) hEnd =
        WithLp.toLp 2 ((hnnWireInstructionMatrix gates[r]).mulVec (E start hS).ofLp) from hGate,hMove,hE]
      simp only [List.take_succ_eq_append_getElem hr',hnnEvaluateAdjacentCircuit,List.foldl_append,List.foldl_cons,List.foldl_nil]
  obtain ⟨c,n,hn,hN,hCV,hEval⟩ := hRoute gates.length le_rfl
  have hLast : c.val (2*width*R-1)=.active := by
    have hPos : 2*width*R-1=2*width*gates.length+M := by
      dsimp only [R,M]
      rw [Nat.mul_succ]
      omega
    rw [hCV,hPos]
    simp [hnnGateSweepConfiguration]
  have hHalt : g.next c=none := hnnClockGraph_next_none_at_final hw c hLast
  have hN' : n=g.pathEndIndex s.val := by
    apply le_antisymm hn
    by_contra! h
    obtain ⟨d,hD⟩ := g.follow_exists_to_end s.val (n+1) (Nat.succ_le_of_lt h)
    rw [ClockPathGraph.follow,hN,Option.bind_some,hHalt] at hD
    cases hD
  change E (g.pathEndIndex s.val) le_rfl=_
  subst n
  simpa only [List.take_length] using hEval

end
end QMA1D

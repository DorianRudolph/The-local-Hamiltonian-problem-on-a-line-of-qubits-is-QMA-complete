import QMA1D.HNNWireScheduleProgram

/-! A sweep with one occupied gate slot evaluates that one adjacent-wire instruction. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

noncomputable section

attribute [local irreducible] hnnClockGraph

private theorem hnnWireStep_eq_identity {width rounds : ℕ} (hw : 2≤width) (hr : 0<rounds)
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ)
    (s : (hnnClockGraph width rounds hw).PathStart) (hs : s.val.val=hnnInitialConfiguration width)
    (k : Fin ((hnnClockGraph width rounds hw).pathEndIndex s.val))
    (hId : let e := (hnnClockGraph width rounds hw).componentEdge s k
      ∀ (x : HNNDataFiber width rounds e.source) (y : HNNDataFiber width rounds e.target),
        hnnClockEdgeMatrix hw gate e y x=
          if hnnConfigurationData y.val=hnnConfigurationData x.val then 1 else 0) :
    hnnLegalPathWireStep hw hr gate s hs k=1 := by
  let g := hnnClockGraph width rounds hw
  let e := g.componentEdge s k
  let S : HNNDataFiber width rounds e.source ≃ (Fin width → Bool) :=
    hnnLegalPathWireEquiv hw hr s hs k.val k.isLt.le
  let T : HNNDataFiber width rounds e.target ≃ (Fin width → Bool) :=
    hnnLegalPathWireEquiv hw hr s hs (k.val+1) (Nat.succ_le_of_lt k.isLt)
  ext y x : 1
  change hnnClockEdgeMatrix hw gate e (T.symm y) (S.symm x)=(1 : Matrix _ _ ℂ) y x
  rw [hId (S.symm x) (T.symm y),Matrix.one_apply]
  have hY : hnnConfigurationData (T.symm y).val=List.ofFn y :=
    (hnnWireBasisEquiv_word _ _ (T.symm y)).symm.trans (congrArg List.ofFn (T.apply_symm_apply y))
  have hX : hnnConfigurationData (S.symm x).val=List.ofFn x :=
    (hnnWireBasisEquiv_word _ _ (S.symm x)).symm.trans (congrArg List.ofFn (S.apply_symm_apply x))
  simp only [hY,hX,List.ofFn_inj]

private theorem hnnWireStep_eq_gate {width rounds round : ℕ} (hw : 2≤width) (hr : 0<rounds)
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ)
    (s : (hnnClockGraph width rounds hw).PathStart) (hs : s.val.val=hnnInitialConfiguration width)
    (k : Fin ((hnnClockGraph width rounds hw).pathEndIndex s.val)) (t : ℕ) (ht : t%2=1)
    (hRule :
      let e := (hnnClockGraph width rounds hw).componentEdge s k
      e.source.val=hnnGateSweepConfiguration width (2*width*round) t ∧
      HNNRule.gate.forwardApplicable width (2*width*rounds) e.source.val (2*width*round+t) ∧
      e.target.val=hnnRewriteAt e.source.val (2*width*round+t) HNNRule.gate.rewrite.toPair) :
    hnnLegalPathWireStep hw hr gate s hs k=
      hnnWireAdjacentMatrix (gate ⟨2*width*round+t,by have := hRule.2.1.1; omega⟩) (t/2) := by
  let g := hnnClockGraph width rounds hw
  let e := g.componentEdge s k
  let S : HNNDataFiber width rounds e.source ≃ (Fin width → Bool) :=
    hnnLegalPathWireEquiv hw hr s hs k.val k.isLt.le
  let T : HNNDataFiber width rounds e.target ≃ (Fin width → Bool) :=
    hnnLegalPathWireEquiv hw hr s hs (k.val+1) (Nat.succ_le_of_lt k.isLt)
  ext y x : 1
  change hnnClockEdgeMatrix hw gate e (T.symm y) (S.symm x)=
    hnnAdjacentWireGate (gate _) (t/2) (List.ofFn y) (List.ofFn x)
  rw [hnnClockGateSweep_edge_adjacentGate hw gate e t ht hRule.1 hRule.2.1 hRule.2.2]
  have hY : hnnConfigurationData (T.symm y).val=List.ofFn y :=
    (hnnWireBasisEquiv_word _ _ (T.symm y)).symm.trans (congrArg List.ofFn (T.apply_symm_apply y))
  have hX : hnnConfigurationData (S.symm x).val=List.ofFn x :=
    (hnnWireBasisEquiv_word _ _ (S.symm x)).symm.trans (congrArg List.ofFn (S.apply_symm_apply x))
  rw [hY,hX]

theorem hnnWireStep_at_sweep {width rounds round : ℕ} (hw : 2≤width) (hr : round<rounds)
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ)
    (s : (hnnClockGraph width rounds hw).PathStart) (hs : s.val.val=hnnInitialConfiguration width)
    (start : ℕ) (a : HNNAllowedClock width rounds)
    (hStart : (hnnClockGraph width rounds hw).follow s.val start=some a)
    (hA : a.val=hnnGateSweepConfiguration width (2*width*round) 0)
    (t : ℕ) (ht : t+1<2*width) (hT : start+t<(hnnClockGraph width rounds hw).pathEndIndex s.val) :
    let i : Fin (2*width*rounds-1) := ⟨2*width*round+t, by
      have h := Nat.mul_le_mul_left (2*width) (Nat.succ_le_of_lt hr)
      rw [Nat.mul_succ] at h
      omega⟩
    hnnLegalPathWireStep hw (Nat.zero_lt_of_lt hr) gate s hs ⟨start+t,hT⟩ =
      if t%2=1 ∧ gate i≠1 then hnnWireAdjacentMatrix (gate i) (t/2) else 1 := by
  let g := hnnClockGraph width rounds hw
  let e := g.componentEdge s ⟨start+t,hT⟩
  obtain ⟨b,c,hB,hC,hB',hApp,hRe⟩ := hnnClockGateSweep_follow_step hw hr a hA t ht
  have hb : g.follow s.val (start+t)=some b := by rw [g.follow_add,hStart]; exact hB
  have hc : g.follow s.val (start+t+1)=some c := by rw [Nat.add_assoc,g.follow_add,hStart]; exact hC
  have hEb : e.source=b := by change g.pathVertex s.val (start+t)=b; rw [ClockPathGraph.pathVertex,hb]; rfl
  have hEc : e.target=c := by change g.pathVertex s.val (start+t+1)=c; rw [ClockPathGraph.pathVertex,hc]; rfl
  let r := hnnGateSweepRule width t
  let i : Fin (2*width*rounds-1) := ⟨2*width*round+t,by have := hApp.1; omega⟩
  have hApp' : r.forwardApplicable width (2*width*rounds) e.source.val i.val := by rw [hEb]; exact hApp
  have hRe' : e.target.val=hnnRewriteAt e.source.val i.val r.rewrite.toPair := by rw [hEb,hEc]; exact hRe
  change hnnLegalPathWireStep hw _ gate s hs ⟨start+t,hT⟩ =
    if t%2=1 ∧ gate i≠1 then hnnWireAdjacentMatrix (gate i) (t/2) else 1
  by_cases h : t%2=1 ∧ gate i≠1
  · have hRule : r=.gate := by simp [r,hnnGateSweepRule,h.1,show t≠0 by omega]
    rw [ite_eq_left h]
    exact hnnWireStep_eq_gate hw _ gate s hs ⟨start+t,hT⟩ t h.1
      ⟨hEb ▸ hB',hRule ▸ hApp',hRule ▸ hRe'⟩
  · have hId : r≠.gate ∨ gate i=1 := by
      by_cases hg : t%2=1
      · exact Or.inr (not_not.mp (fun hI => h ⟨hg,hI⟩))
      · left
        by_cases h0 : t=0 <;> by_cases hf : t+2=2*width <;> simp [r,hnnGateSweepRule,h0,hf,hg]
    rw [ite_eq_right h]
    exact hnnWireStep_eq_identity hw _ gate s hs ⟨start+t,hT⟩
      (hnnClockEdgeMatrix_ordered_identity hw gate e i r hApp' hRe' hId)

theorem hnnWireEvaluation_one_instruction {width rounds : ℕ} (hw : 2≤width) (hr : 0<rounds)
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ)
    (s : (hnnClockGraph width rounds hw).PathStart) (hs : s.val.val=hnnInitialConfiguration width)
    (w : EuclideanSpace ℂ (Fin width → Bool)) (start count k : ℕ)
    (hEnd : start+count≤(hnnClockGraph width rounds hw).pathEndIndex s.val)
    (A : Matrix (Fin width → Bool) (Fin width → Bool) ℂ)
    (hSteps : ∀ i (hi : i<count),
      hnnLegalPathWireStep hw hr gate s hs ⟨start+i,by omega⟩=if i=k then A else 1) :
    let E := hnnLegalPathWireEvaluation hw hr gate s hs w
    E (start+count) hEnd =
      if k<count then WithLp.toLp 2 (A.mulVec (E start (by omega)).ofLp) else E start (by omega) := by
  let E := hnnLegalPathWireEvaluation hw hr gate s hs w
  have hb : start≤(hnnClockGraph width rounds hw).pathEndIndex s.val := by omega
  have hEval (i : ℕ) (hi : i≤count) :
      E (start+i) (by omega) =
        if k < i then WithLp.toLp 2 (A.mulVec (E start hb).ofLp) else E start hb := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hi' : i<count := by omega
      change WithLp.toLp 2 ((hnnLegalPathWireStep hw hr gate s hs ⟨start+i,by omega⟩).mulVec
        (E (start+i) (by omega)).ofLp) = _
      rw [hSteps i hi',ih hi'.le]
      by_cases h : i=k
      · subst k
        simp
      · have hk : k < i+1 ↔ k < i := by omega
        simp [h,hk]
  exact hEval count le_rfl

theorem hnnWireEvaluation_moveRun {width rounds : ℕ} (hw : 2≤width) (hr : 0<rounds)
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ)
    (s : (hnnClockGraph width rounds hw).PathStart) (hs : s.val.val=hnnInitialConfiguration width)
    (v : EuclideanSpace ℂ (Fin width → Bool)) (start count : ℕ) (a : HNNAllowedClock width rounds)
    (hStart : (hnnClockGraph width rounds hw).follow s.val start=some a)
    (hMoves : ∀ i < count, ∃ b c,
      (hnnClockGraph width rounds hw).follow a i=some b ∧
      (hnnClockGraph width rounds hw).follow a (i+1)=some c ∧
      hnnClockStepWith (fun r => r≠.gate) b c)
    (hEnd : start+count≤(hnnClockGraph width rounds hw).pathEndIndex s.val) :
    let E := hnnLegalPathWireEvaluation hw hr gate s hs v
    E (start+count) hEnd=E start (by omega) := by
  let g := hnnClockGraph width rounds hw
  have h := hnnWireEvaluation_one_instruction hw hr gate s hs v start count count hEnd 1
  simp only [ite_self,lt_self_iff_false,ite_false] at h
  apply h
  intro i hi
  obtain ⟨b,c,hB,hC,j,r,hA,hR,hr'⟩ := hMoves i hi
  have hTime : start+i<g.pathEndIndex s.val := Nat.add_lt_add_left hi start |>.trans_le hEnd
  let e := g.componentEdge s ⟨start+i,hTime⟩
  have hb : g.follow s.val (start+i)=some b := by rw [g.follow_add,hStart]; exact hB
  have hc : g.follow s.val (start+i+1)=some c := by rw [Nat.add_assoc,g.follow_add,hStart]; exact hC
  have hb' : e.source=b := by change g.pathVertex s.val (start+i)=b; rw [ClockPathGraph.pathVertex,hb]; rfl
  have hc' : e.target=c := by change g.pathVertex s.val (start+i+1)=c; rw [ClockPathGraph.pathVertex,hc]; rfl
  let f : Fin (2*width*rounds-1) := ⟨j,by have := hA.1; omega⟩
  exact hnnWireStep_eq_identity hw hr gate s hs ⟨start+i,hTime⟩
    (hnnClockEdgeMatrix_ordered_identity hw gate e f r (by rw [hb']; exact hA)
      (by rw [hb',hc']; exact hR) (Or.inl hr'))

end
end QMA1D

import QMA1D.HNNGateSweepAllowed
import QMA1D.HNNReadyShift
import QMA1D.HNNInitialEndpoints

/-! Legal computation histories exist for all verifier widths and round counts. -/

namespace QMA1D

set_option maxHeartbeats 1500000

inductive HNNAllowedRunWith (width length : ℕ) (acceptRule : HNNRule → Prop) :
    (ℕ → HNNLabel) → (ℕ → HNNLabel) → Prop
  | refl {c} (h : HNNLocallyAllowed width length c) : HNNAllowedRunWith width length acceptRule c c
  | extend {c d i} (r : HNNRule) (previous : HNNAllowedRunWith width length acceptRule c d)
      (h : r.forwardApplicable width length d i)
      (h' : HNNLocallyAllowed width length (hnnRewriteAt d i r.rewrite.toPair))
      (hr : acceptRule r) :
      HNNAllowedRunWith width length acceptRule c (hnnRewriteAt d i r.rewrite.toPair)

abbrev HNNAllowedRun (width length : ℕ) := HNNAllowedRunWith width length (fun _ => True)

abbrev HNNMoveOnlyRun (width length : ℕ) := HNNAllowedRunWith width length (fun r => r≠.gate)

namespace HNNAllowedRunWith

theorem trans {width length : ℕ} {P : HNNRule → Prop} {a b c : ℕ → HNNLabel}
    (h : HNNAllowedRunWith width length P a b) (h' : HNNAllowedRunWith width length P b c) :
    HNNAllowedRunWith width length P a c := by
  induction h' with
  | refl => exact h
  | extend r _ hA hLocal hr ih => exact .extend r ih hA hLocal hr

theorem single {width length i : ℕ} {P : HNNRule → Prop} {a b : ℕ → HNNLabel} (r : HNNRule)
    (hA : HNNLocallyAllowed width length a) (hB : HNNLocallyAllowed width length b)
    (h : r.forwardApplicable width length a i) (hC : hnnRewriteAt a i r.rewrite.toPair = b) (hr : P r) :
    HNNAllowedRunWith width length P a b := by
  subst b
  exact .extend r (.refl hA) h hB hr

theorem forget {width length : ℕ} {P : HNNRule → Prop} {a b : ℕ → HNNLabel}
    (h : HNNAllowedRunWith width length P a b) : HNNAllowedRun width length a b := by
  induction h with
  | refl hLocal => exact .refl hLocal
  | extend r _ hA hLocal _ ih => exact .extend r ih hA hLocal trivial

end HNNAllowedRunWith

namespace HNNAllowedRun

theorem single {width length i : ℕ} {a b : ℕ → HNNLabel} (r : HNNRule)
    (hA : HNNLocallyAllowed width length a) (hB : HNNLocallyAllowed width length b)
    (h : r.forwardApplicable width length a i) (hC : hnnRewriteAt a i r.rewrite.toPair = b) :
    HNNAllowedRun width length a b :=
  HNNAllowedRunWith.single r hA hB h hC trivial

end HNNAllowedRun

private theorem hnnPusherSwapRule_no_gate (i : ℕ) : hnnPusherSwapRule i ≠ .gate := by
  unfold hnnPusherSwapRule
  split <;> decide

private theorem hnnPusherCreateRule_no_gate (width tail : ℕ) : hnnPusherCreateRule width tail ≠ .gate := by
  unfold hnnPusherCreateRule
  split <;> decide

private theorem hnnPusherRemoveRule_no_gate (width head : ℕ) : hnnPusherRemoveRule width head ≠ .gate := by
  unfold hnnPusherRemoveRule
  split <;> decide

private theorem hnnReadyShiftRule_no_gate (width q : ℕ) : hnnReadyShiftRule width q ≠ .gate := by
  unfold hnnReadyShiftRule
  split <;> (try split) <;> decide

theorem hnnGateSweep_run (width round length t : ℕ) (hw : 2 ≤ width)
    (ht : t < 2*width) (hL : 2*width*(round+1) ≤ length) :
    HNNAllowedRun width length (hnnGateSweepConfiguration width (2*width*round) 0)
      (hnnGateSweepConfiguration width (2*width*round) t) := by
  induction t with
  | zero => exact .refl (hnnGateSweepConfiguration_allowed width round length 0 hw ht hL)
  | succ t ih =>
    apply (ih (by omega)).trans
    exact HNNAllowedRun.single (hnnGateSweepRule width t)
      (hnnGateSweepConfiguration_allowed width round length t hw (by omega) hL)
      (hnnGateSweepConfiguration_allowed width round length (t+1) hw ht hL)
      (hnnGateSweep_step width round length t hw ht hL)
      (hnnGateSweep_rewrite width (2*width*round) t ht)

theorem hnnPusherSweep_run (width length head cap k : ℕ)
    (hHead : head%2=1) (hCap : cap%2=0) (hOrder : head≤cap) (hk : k≤cap-head) (hLen : cap+1<length) :
    HNNMoveOnlyRun width length (hnnPusherConfiguration head cap cap)
      (hnnPusherConfiguration head cap (cap-k)) := by
  induction k with
  | zero =>
    rw [Nat.sub_zero]
    exact .refl (hnnPusherConfiguration_allowed width length head cap cap hHead hCap hOrder le_rfl hLen)
  | succ k ih =>
    let i := cap-(k+1)
    have hI : i+1 = cap-k := by dsimp [i]; omega
    have h := hnnPusherSweep_step width length head cap i hHead (by dsimp [i]; omega) (by omega) (by omega)
    have hA := hnnPusherConfiguration_allowed width length head cap (i+1) hHead hCap (by dsimp [i]; omega)
      (by omega) hLen
    have hB := hnnPusherConfiguration_allowed width length head cap i hHead hCap (by dsimp [i]; omega)
      (by dsimp [i]; omega) hLen
    apply (ih (by omega)).trans
    rw [← hI]
    exact HNNAllowedRunWith.single (hnnPusherSwapRule i) hA hB h.1 h.2 (hnnPusherSwapRule_no_gate i)

theorem hnnReadyShift_run (width length head moved : ℕ) (hw : 2 ≤ width)
    (hm : moved≤width) (hHead : head%2=0) (hInterior : head%(2*width)≠0) (hL : head+2*width<length) :
    HNNMoveOnlyRun width length (hnnReadyShiftConfiguration head width 0)
      (hnnReadyShiftConfiguration head width moved) := by
  induction moved with
  | zero => exact .refl (hnnReadyShiftConfiguration_allowed head width length 0 (by omega) hHead hInterior hL)
  | succ m ih =>
    apply (ih (by omega)).trans
    have h := hnnReadyShift_step head width length m hw hHead hInterior hL (by omega)
    exact HNNAllowedRunWith.single (hnnReadyShiftRule width m)
      (hnnReadyShiftConfiguration_allowed head width length m (by omega) hHead hInterior hL)
      (hnnReadyShiftConfiguration_allowed head width length (m+1) (by omega) hHead hInterior hL) h.1 h.2 (hnnReadyShiftRule_no_gate width m)

private def hnnBetweenRoundTrain (width round pass : ℕ) : ℕ → HNNLabel :=
  let start := 2*width*round
  let head := start+2*pass+1
  let tail := start+2*pass+2*width-1
  hnnPackedTrain head tail (if pass=0 then some tail else none)

private theorem hnnPusherPass_run (width round length pass : ℕ) (hw : 2 ≤ width) (hp : pass<width)
    (hL : 2*width*(round+2) ≤ length)
    (hBefore : HNNLocallyAllowed width length (hnnBetweenRoundTrain width round pass)) :
    HNNMoveOnlyRun width length (hnnBetweenRoundTrain width round pass)
      (if pass+1=width then hnnGateSweepConfiguration width (2*width*(round+1)) 0
       else hnnBetweenRoundTrain width round (pass+1)) := by
  let start := 2*width*round
  let head := start+2*pass+1
  let tail := start+2*pass+2*width-1
  let cap := tail+1
  have hL₂ : start+4*width≤length := by
    rw [show round+2=(round+1)+1 by omega,Nat.mul_succ,Nat.mul_succ] at hL
    dsimp [start]
    omega
  have hEven : start%2=0 := by dsimp [start]; rw [Nat.mul_assoc,Nat.mul_mod_right]
  have hHead : head%2=1 := by dsimp [head]; omega
  have hTail : tail%2=1 := by dsimp [tail]; omega
  have hCap : cap%2=0 := by dsimp [cap]; omega
  have hLen : cap+1<length := by dsimp [cap,tail]; omega
  have hTailBlock : hnnBondPosition width tail = .blockDivider ↔ pass=0 := by
    have hM : (tail+1)%(2*width) = 2*pass := by
      have hEq : tail+1 = start+(2*pass+2*width) := by dsimp [tail]; omega
      rw [hEq,show start = 2*width*round by rfl,Nat.add_mod,Nat.mul_mod_right,zero_add,Nat.mod_mod,
        Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : 2*pass<2*width)]
    simp [hnnBondPosition,hTail,hM]
  have hHeadBlock : hnnBondPosition width head = .blockDivider ↔ pass+1=width := by
    have hM : (head+1)%(2*width) = (2*(pass+1))%(2*width) := by
      rw [show head+1=start+2*(pass+1) by dsimp [head]; omega,show start=2*width*round by rfl,
        Nat.add_mod,Nat.mul_mod_right,zero_add,Nat.mod_mod]
    by_cases h : pass+1=width
    · simp [hnnBondPosition,hHead,hM,h]
    · simp [hnnBondPosition,hHead,hM,h,Nat.mod_eq_of_lt (by omega : 2*(pass+1)<2*width)]
  have hA := hnnPusher_create width length head tail hHead hTail (by dsimp [head,tail]; omega)
    (by dsimp [cap] at hLen; omega)
  dsimp only at hA
  simp only [hTailBlock] at hA
  have hSource : hnnBetweenRoundTrain width round pass =
      hnnPackedTrain head tail (if pass=0 then some tail else none) := rfl
  have hC : HNNMoveOnlyRun width length (hnnBetweenRoundTrain width round pass)
      (hnnPusherConfiguration head cap cap) := by
    rw [hSource] at hBefore ⊢
    exact HNNAllowedRunWith.single (hnnPusherCreateRule width tail) hBefore
      (hnnPusherConfiguration_allowed width length head cap cap hHead hCap (by dsimp [head,cap,tail]; omega)
        (by omega) hLen) hA.1 hA.2 (hnnPusherCreateRule_no_gate width tail)
  have hS := hnnPusherSweep_run width length head cap (cap-head) hHead hCap
    (by dsimp [head,cap,tail]; omega) (by omega) hLen
  rw [show cap-(cap-head)=head by dsimp [cap,tail,head]; omega] at hS
  have hR := hnnPusher_remove width length head cap hHead (by dsimp [cap,tail,head]; omega) (by omega)
  dsimp only at hR
  simp only [hHeadBlock] at hR
  have hLocal := hnnPusherConfiguration_allowed width length head cap head hHead hCap le_rfl
    (by dsimp [head,cap,tail]; omega) hLen
  by_cases hLast : pass+1=width
  · rw [if_pos hLast] at hR ⊢
    have hN : head+1=2*width*(round+1) := by rw [Nat.mul_succ]; dsimp [head,start]; omega
    have hN' : cap = 2*width*(round+1)+2*width-2 := by rw [Nat.mul_succ]; dsimp [cap,tail,start]; omega
    have hR' : hnnRewriteAt (hnnPusherConfiguration head cap head) head
        (hnnPusherRemoveRule width head).rewrite.toPair =
        hnnGateSweepConfiguration width (2*width*(round+1)) 0 := by
      rw [hR.2,hN,hN',← hnnGateSweep_initial_train width _ (by omega)]
    exact (hC.trans hS).trans (HNNAllowedRunWith.single (hnnPusherRemoveRule width head) hLocal
      (hnnGateSweepConfiguration_allowed width (round+1) length 0 hw (by omega) (by simpa [Nat.add_assoc] using hL))
      hR.1 hR' (hnnPusherRemoveRule_no_gate width head))
  · rw [if_neg hLast] at hR ⊢
    let mid := head+1
    have hMid : mid%2=0 := by dsimp [mid]; omega
    have hMidPos : mid%(2*width)≠0 := by
      have hV : mid = start+2*(pass+1) := by dsimp [mid,head]; omega
      rw [hV,show start=2*width*round by rfl,Nat.add_mod,Nat.mul_mod_right,zero_add,Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega : 2*(pass+1)<2*width)]
      omega
    have hMidLen : mid+2*width<length := by dsimp [mid,head]; omega
    have hMidCap : cap=mid+2*width-2 := by dsimp [cap,tail,mid,head]; omega
    have hR' : hnnRewriteAt (hnnPusherConfiguration head cap head) head
        (hnnPusherRemoveRule width head).rewrite.toPair = hnnReadyShiftConfiguration mid width 0 := by
      rw [hR.2,hnnReadyShift_initial mid width (by omega)]
      conv_rhs => rw [← hMidCap]
    have hRoute := hnnReadyShift_run width length mid width hw le_rfl hMid hMidPos hMidLen
    have hFinish : hnnReadyShiftConfiguration mid width width = hnnBetweenRoundTrain width round (pass+1) := by
      rw [hnnReadyShift_final mid width (by omega)]
      simp only [hnnBetweenRoundTrain,show pass+1≠0 by omega,ite_false]
      congr 1 <;> dsimp [mid,head,start] <;> omega
    rw [hFinish] at hRoute
    exact (hC.trans hS).trans ((HNNAllowedRunWith.single (hnnPusherRemoveRule width head) hLocal
      (hnnReadyShiftConfiguration_allowed mid width length 0 (by omega) hMid hMidPos hMidLen) hR.1 hR' (hnnPusherRemoveRule_no_gate width head)).trans hRoute)

private theorem hnnBetweenRoundTrain_allowed (width round length pass : ℕ) (hw : 2 ≤ width)
    (hp : pass<width) (hL : 2*width*(round+2) ≤ length) :
    HNNLocallyAllowed width length (hnnBetweenRoundTrain width round pass) := by
  let start := 2*width*round
  have hL₂ : start+4*width≤length := by
    rw [show round+2=(round+1)+1 by omega,Nat.mul_succ,Nat.mul_succ] at hL
    dsimp [start]
    omega
  by_cases hp0 : pass=0
  · subst pass
    rw [show hnnBetweenRoundTrain width round 0 = hnnGateSweepConfiguration width start (2*width-1) by
      rw [hnnGateSweep_final_train width start hw]
      simp [hnnBetweenRoundTrain,start]]
    exact hnnGateSweepConfiguration_allowed width round length (2*width-1) hw (by omega)
      (by rw [Nat.mul_succ]; dsimp [start] at hL₂; omega)
  · let mid := start+2*pass
    have hEven : start%2=0 := by dsimp [start]; rw [Nat.mul_assoc,Nat.mul_mod_right]
    have hMid : mid%2=0 := by dsimp [mid]; omega
    have hInterior : mid%(2*width)≠0 := by
      dsimp [mid,start]
      rw [Nat.add_mod,Nat.mul_mod_right,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega : 2*pass<2*width)]
      omega
    have hA := hnnReadyShiftConfiguration_allowed mid width length width (by omega) hMid hInterior
      (by dsimp [mid]; omega)
    rw [hnnReadyShift_final mid width (by omega)] at hA
    simpa [hnnBetweenRoundTrain,hp0,mid,start,add_assoc] using hA

theorem hnnBetweenRounds_run (width round length : ℕ) (hw : 2 ≤ width) (hL : 2*width*(round+2) ≤ length) :
    HNNMoveOnlyRun width length (hnnGateSweepConfiguration width (2*width*round) (2*width-1))
      (hnnGateSweepConfiguration width (2*width*(round+1)) 0) := by
  have hRoute (pass : ℕ) (hp : pass<width) :
      HNNMoveOnlyRun width length (hnnGateSweepConfiguration width (2*width*round) (2*width-1))
        (hnnBetweenRoundTrain width round pass) := by
    induction pass with
    | zero =>
      rw [show hnnBetweenRoundTrain width round 0 =
        hnnGateSweepConfiguration width (2*width*round) (2*width-1) by
          rw [hnnGateSweep_final_train width _ hw]; simp [hnnBetweenRoundTrain]]
      exact .refl (hnnGateSweepConfiguration_allowed width round length (2*width-1) hw (by omega)
        ((Nat.mul_le_mul_left _ (by omega : round+1≤round+2)).trans hL))
    | succ p ih =>
      have h := hnnPusherPass_run width round length p hw (by omega) hL
        (hnnBetweenRoundTrain_allowed width round length p hw (by omega) hL)
      rw [if_neg (by omega : p+1≠width)] at h
      exact (ih (by omega)).trans h
  have h := hnnPusherPass_run width round length (width-1) hw (by omega) hL
    (hnnBetweenRoundTrain_allowed width round length (width-1) hw (by omega) hL)
  rw [if_pos (by omega : width-1+1=width)] at h
  exact (hRoute (width-1) (by omega)).trans h

theorem hnnCompleteHistory (width rounds : ℕ) (hw : 2 ≤ width) (hr : 0 < rounds) :
    ∃ c : ℕ → HNNLabel, c (2*width*rounds-1) = .active ∧
      HNNAllowedRun width (2*width*rounds) (hnnInitialConfiguration width) c := by
  let length := 2*width*rounds
  have hRoute (r : ℕ) (hR : r<rounds) :
      HNNAllowedRun width length (hnnInitialConfiguration width)
        (hnnGateSweepConfiguration width (2*width*r) 0) := by
    induction r with
    | zero =>
      rw [Nat.mul_zero,hnnGateSweep_initial]
      have hInit := hnnGateSweepConfiguration_allowed width 0 length 0 hw (by omega)
        (Nat.mul_le_mul_left _ (by omega))
      simpa only [Nat.mul_zero,hnnGateSweep_initial] using (HNNAllowedRunWith.refl hInit : HNNAllowedRun width length _ _)
    | succ r ih =>
      have hL : 2*width*(r+2)≤length := Nat.mul_le_mul_left _ (by omega)
      have hG := hnnGateSweep_run width r length (2*width-1) hw (by omega)
        (Nat.mul_le_mul_left _ (by omega : r+1≤rounds))
      exact ((ih (by omega)).trans hG).trans ((hnnBetweenRounds_run width r length hw hL).forget)
  let r := rounds-1
  have hR : r+1=rounds := by dsimp [r]; omega
  let c := hnnGateSweepConfiguration width (2*width*r) (2*width-1)
  have hEnd : length-1=2*width*r+(2*width-1) := by
    dsimp [length]
    rw [← hR,Nat.mul_succ]
    omega
  refine ⟨c,?_ ,(hRoute r (by omega)).trans (hnnGateSweep_run width r length (2*width-1) hw (by omega)
    (by change 2*width*(r+1)≤length; rw [hR]) )⟩
  change c (length-1)=.active
  rw [hEnd]
  simp [c,hnnGateSweepConfiguration,show ¬2*width*r+(2*width-1)<2*width*r by omega]

end QMA1D

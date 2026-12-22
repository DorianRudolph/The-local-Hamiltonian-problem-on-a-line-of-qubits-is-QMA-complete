import QMA1D.HNNGateSweep
import QMA1D.HNNPusherSweep

/-! Every configuration visited by the active-qubit gate sweep has zero local penalty. -/

namespace QMA1D

set_option maxHeartbeats 1500000

theorem hnnBondPosition_period (width round i : ℕ) :
    hnnBondPosition width (2*width*round+i) = hnnBondPosition width i := by
  have hEven : (2*width*round)%2=0 := by rw [Nat.mul_assoc,Nat.mul_mod_right]
  have hMod : (2*width*round)%(2*width)=0 := Nat.mul_mod_right ..
  have ha (j : ℕ) : (2*width*round+j)%(2*width) = j%(2*width) := by
    rw [Nat.add_mod,hMod,zero_add,Nat.mod_mod]
  unfold hnnBondPosition
  rw [Nat.add_mod _ i 2,hEven,zero_add,Nat.mod_mod,ha,add_assoc,add_assoc,ha,ha]

private theorem hnnGateSweep_zero_bond (width t i : ℕ) (hw : 2 ≤ width) (ht : t < 2*width) :
    hnnAllowedPair (hnnBondPosition width i)
      (hnnGateSweepConfiguration width 0 t i,hnnGateSweepConfiguration width 0 t (i+1)) = true := by
  let c := hnnGateSweepConfiguration width 0 t
  change hnnAllowedPair (hnnBondPosition width i) (c i,c (i+1)) = true
  have hC (j : ℕ) : c j = if j=t then .active else if j<t then
      if j=0 then .dead else if j%2=0 then .idle else .data
    else if 2*width≤j+1 then .unborn else if j%2=0 then .data else .idle := by
    simp [c,hnnGateSweepConfiguration]
  have hFirst : hnnBondPosition width 0 = .firstPair := by simp [hnnBondPosition]
  have hEven (j : ℕ) (hj : j%2=0) (h0 : 0<j) (hB : j+2<2*width) :
      hnnBondPosition width j = .interiorPair := by
    simp [hnnBondPosition,hj,Nat.mod_eq_of_lt (by omega : j<2*width),Nat.mod_eq_of_lt hB,
      show j≠0 by omega]
  have hLast (j : ℕ) (hj : j%2=0) (hB : j+2=2*width) :
      hnnBondPosition width j = .lastPair := by
    simp [hnnBondPosition,hj,Nat.mod_eq_of_lt (by omega : j<2*width),hB,show j≠0 by omega]
  have hDim (j : ℕ) (hj : j%2=1) (hB : j+1<2*width) :
      hnnBondPosition width j = .interiorDivider := by
    simp [hnnBondPosition,hj,Nat.mod_eq_of_lt hB]
  have hDiv (j : ℕ) (hj : j%2=1) (hB : j+1=2*width) :
      hnnBondPosition width j = .blockDivider := by simp [hnnBondPosition,hj,hB]
  by_cases hAt : i=t
  · have hHere : c i = .active := by simp [hC,hAt]
    have hNext : c (i+1) = if 2*width ≤ i+2 then .unborn else if (i+1)%2=0 then .data else .idle := by
      simp [hC,show i+1≠t by omega,show ¬i+1<t by omega]
    rw [hHere,hNext]
    by_cases h0 : i=0
    · subst i
      simp [h0,hFirst,show ¬ (2*width ≤ 2) by omega,hnnAllowedPair]
    · by_cases he : i%2=0
      · have ho : (i+1)%2≠0 := by omega
        by_cases hl : i+2=2*width
        · have hl' : 2*width ≤ i+2 := by omega
          simp [hnnAllowedPair,hLast i he hl,hl']
        · simp [ho,hnnAllowedPair,hEven i he (by omega) (by omega),show ¬ (2*width ≤ i+2) by omega]
      · have he' : (i+1)%2=0 := by omega
        by_cases hl : i+1=2*width
        · simp [hnnAllowedPair,he',hDiv i (by omega) hl,show 2*width ≤ i+2 by omega]
        · simp [hnnAllowedPair,he',hDim i (by omega) (by omega),show ¬ (2*width ≤ i+2) by omega]
  · by_cases hNext : i+1=t
    · have hHere : c i = if i=0 then .dead else if i%2=0 then .idle else .data := by
        simp [hC,hAt,show i<t by omega]
      have hN : c (i+1) = .active := by simp [hC,hNext]
      rw [hHere,hN]
      by_cases h0 : i=0
      · simp [h0,hFirst,hnnAllowedPair]
      · by_cases he : i%2=0
        · by_cases hl : i+2=2*width
          · simp [h0,he,hLast i he hl,hnnAllowedPair]
          · simp [h0,he,hEven i he (by omega) (by omega),hnnAllowedPair]
        · simp [h0,he,hDim i (by omega) (by omega),hnnAllowedPair]
    · by_cases hBefore : i<t
      · have hPrev : i+1<t := by omega
        simp only [hC,hAt,hNext,hBefore,hPrev,ite_false,ite_true,Nat.succ_ne_zero]
        by_cases h0 : i=0
        · simp [h0,hFirst,hnnAllowedPair]
        · by_cases he : i%2=0
          · simp [h0,he,show (i+1)%2≠0 by omega,hnnAllowedPair]
          · simp [h0,he,show (i+1)%2=0 by omega,hnnAllowedPair]
      · have hAfter : ¬ i+1<t := by omega
        simp only [hC,hAt,hNext,hBefore,hAfter,ite_false]
        by_cases hBeyond : 2*width ≤ i+1
        · simp [hBeyond,show 2*width ≤ i+2 by omega,hnnAllowedPair]
        · by_cases hLast' : 2*width ≤ i+2
          · have he : i%2=0 := by omega
            simp [hBeyond,hLast',he,hLast i he (by omega),hnnAllowedPair]
          · by_cases he : i%2=0
            · simp [hBeyond,hLast',he,show (i+1)%2≠0 by omega,hnnAllowedPair]
            · simp [hBeyond,hLast',he,show (i+1)%2=0 by omega,hnnAllowedPair]

theorem hnnGateSweepConfiguration_allowed (width round length t : ℕ) (hw : 2 ≤ width)
    (ht : t < 2*width) (hL : 2*width*(round+1) ≤ length) :
    HNNLocallyAllowed width length (hnnGateSweepConfiguration width (2*width*round) t) := by
  let start := 2*width*round
  let c := hnnGateSweepConfiguration width start t
  have hLen : start+2*width ≤ length := by simpa [start,Nat.mul_succ] using hL
  refine ⟨?_,?_,?_⟩
  · change hnnLeftAllowed (c 0) = true
    by_cases hStart : 0<start
    · simp [c,hnnGateSweepConfiguration,hStart,hnnLeftAllowed]
    · have h0 : start=0 := by omega
      by_cases hT : t=0
      · simp [c,hnnGateSweepConfiguration,h0,hT,hnnLeftAllowed]
      · simp [c,hnnGateSweepConfiguration,h0,Ne.symm hT,show 0<t by omega,hnnLeftAllowed]
  · change hnnRightAllowed (c (length-1)) = true
    have hIn : ¬length-1<start := by omega
    have hFar : 2*width≤length-1-start+1 := by omega
    have hT : ¬length-1-start<t := by omega
    by_cases hEq : length-1-start=t <;> simp [c,hnnGateSweepConfiguration,hIn,hFar,hT,hEq,hnnRightAllowed]
  · intro j hj
    change hnnAllowedPair (hnnBondPosition width j) (c j,c (j+1)) = true
    by_cases hBefore : j+1<start
    · simp [c,hnnGateSweepConfiguration,hBefore,show j<start by omega,hnnAllowedPair]
    by_cases hAt : j+1=start
    · have hLeft : c j = .dead := by simp [c,hnnGateSweepConfiguration,show j<start by omega]
      have hRight : c (j+1) = if t=0 then .active else .dead := by
        rw [hAt]
        by_cases hT : t=0
        · simp [c,hnnGateSweepConfiguration,hT]
        · simp [c,hnnGateSweepConfiguration,hT,Ne.symm hT,show 0<t by omega]
      have hS : start%2=0 := by dsimp [start]; rw [Nat.mul_assoc,Nat.mul_mod_right]
      have hM : start%(2*width)=0 := by dsimp [start]; exact Nat.mul_mod_right ..
      have hB : hnnBondPosition width j = .blockDivider := by
        simp [hnnBondPosition,show j%2=1 by omega,hAt,hM]
      rw [hLeft,hRight,hB]
      by_cases hT : t=0 <;> simp [hT,hnnAllowedPair]
    · have hJ : start≤j := by omega
      let i := j-start
      have he : start+i=j := by omega
      have he' : start+(i+1)=j+1 := by omega
      have hHere (k : ℕ) : c (start+k) = hnnGateSweepConfiguration width 0 t k := by
        simp [c,hnnGateSweepConfiguration,show ¬start+k<start by omega]
      rw [← he,show (start+i)+1=start+(i+1) by omega,hHere,hHere]
      rw [show hnnBondPosition width (start+i)=hnnBondPosition width i from hnnBondPosition_period width round i]
      exact hnnGateSweep_zero_bond width t i hw ht

theorem hnnGateSweep_initial_train (width start : ℕ) (hw : 0 < width) :
    hnnGateSweepConfiguration width start 0 = hnnPackedTrain start (start+2*width-2) (some start) := by
  funext j
  by_cases h : j<start
  · simp [hnnGateSweepConfiguration,hnnPackedTrain,h]
  by_cases he : j=start
  · simp [he,hnnGateSweepConfiguration,hnnPackedTrain,show ¬start+2*width-2<start by omega]
  · have hTail : 2*width≤j-start+1 ↔ start+2*width-2<j := by omega
    simp [hnnGateSweepConfiguration,hnnPackedTrain,h,he,Ne.symm he,show j-start≠0 by omega,hTail]

theorem hnnGateSweep_final_train (width start : ℕ) (hw : 2 ≤ width) :
    hnnGateSweepConfiguration width start (2*width-1) =
      hnnPackedTrain (start+1) (start+2*width-1) (some (start+2*width-1)) := by
  funext j
  by_cases h : j<start+1
  · by_cases hs : j<start
    · simp [hnnGateSweepConfiguration,hnnPackedTrain,h,hs]
    · have h0 : j=start := by omega
      simp [h0,hnnGateSweepConfiguration,hnnPackedTrain,show 0≠2*width-1 by omega,show 0<2*width-1 by omega]
  · have hS : ¬j<start := by omega
    by_cases he : j=start+2*width-1
    · have hJ : j-start=2*width-1 := by omega
      have hA : some (start+2*width-1) = some j := congrArg some he.symm
      simp only [hnnGateSweepConfiguration,hnnPackedTrain,h,hS,hJ,ite_true,ite_false,
        show ¬start+2*width-1<j by omega,hA]
    · have hJ : j-start≠2*width-1 := by omega
      have hBefore : j-start<2*width-1 ↔ ¬start+2*width-1<j := by omega
      by_cases hTail : start+2*width-1<j
      · simp [hnnGateSweepConfiguration,hnnPackedTrain,h,hS,hJ,hTail,hBefore,show 2*width≤j-start+1 by omega]
      · have hPar : (j-start)%2=0 ↔ (j-(start+1))%2≠0 := by omega
        by_cases hp : (j-start)%2=0
        · simp [hnnGateSweepConfiguration,hnnPackedTrain,h,hS,hJ,hTail,hBefore,hp,hPar.mp hp,
            Ne.symm he,show j-start≠0 by omega]
        · simp [hnnGateSweepConfiguration,hnnPackedTrain,h,hS,hJ,hTail,hBefore,hp,Ne.symm he,
            show (j-(start+1))%2=0 by omega,show j-start≠0 by omega]

end QMA1D

import QMA1D.HNNPusherSweep

/-! Between pusher sweeps the ready qubits move right one at a time. -/

namespace QMA1D

set_option maxHeartbeats 1500000

def hnnReadyShiftConfiguration (head width moved j : ℕ) : HNNLabel :=
  if j < head then .dead
  else
    let q := (j-head)/2
    if width ≤ q then .unborn
    else if (j-head)%2=0 then
      if q < moved then if q=0 then .dead else .idle else .data
    else if q < moved then .data
    else if q+1 = width then .unborn else .idle

def hnnReadyShiftRule (width q : ℕ) : HNNRule :=
  if q=0 then .moveFirst else if q+1=width then .moveLast else .moveMiddle

private theorem hnnReadyShift_even (head width moved q : ℕ) :
    hnnReadyShiftConfiguration head width moved (head+2*q) =
      if width ≤ q then .unborn else if q < moved then if q=0 then .dead else .idle else .data := by
  simp [hnnReadyShiftConfiguration,show ¬head+2*q<head by omega]

private theorem hnnReadyShift_odd (head width moved q : ℕ) :
    hnnReadyShiftConfiguration head width moved (head+2*q+1) =
      if width ≤ q then .unborn else if q < moved then .data else if q+1=width then .unborn else .idle := by
  have hA : head+2*q+1-head = 2*q+1 := by omega
  have hDiv : (2*q+1)/2=q := by omega
  have hMod : (2*q+1)%2=1 := by omega
  simp [hnnReadyShiftConfiguration,show ¬head+2*q+1<head by omega,hA,hDiv,hMod]

private theorem hnnReadyShift_atBond (head width q : ℕ) (hHead : head%2=0)
    (hInterior : head%(2*width) ≠ 0) :
    (hnnReadyShiftRule width q).atBond width (head+2*q) = true := by
  have hEven : (head+2*q)%2=0 := by omega
  by_cases h0 : q=0
  · subst q
    simp only [hnnReadyShiftRule,ite_true,Nat.mul_zero,add_zero,HNNRule.atBond,hnnBondPosition,
      hHead,hInterior,ite_false]
    split <;> decide
  · by_cases hLast : q+1=width
    · have hAdd : head+2*q+2 = head+2*width := by omega
      have hMod : (head+2*q+2)%(2*width) ≠ 0 := by rwa [hAdd,Nat.add_mod_right]
      simp only [hnnReadyShiftRule,h0,hLast,ite_false,ite_true,HNNRule.atBond,hnnBondPosition,hEven,hMod]
      split <;> decide
    · simp [hnnReadyShiftRule,h0,hLast,HNNRule.atBond,hEven]

theorem hnnReadyShift_step (head width length q : ℕ) (hw : 2 ≤ width)
    (hHead : head%2=0) (hInterior : head%(2*width) ≠ 0) (hL : head+2*width < length) (hq : q < width) :
    let i := head+2*q
    let c := hnnReadyShiftConfiguration head width q
    let r := hnnReadyShiftRule width q
    r.forwardApplicable width length c i ∧
      hnnRewriteAt c i r.rewrite.toPair = hnnReadyShiftConfiguration head width (q+1) := by
  let i := head+2*q
  let c := hnnReadyShiftConfiguration head width q
  let d := hnnReadyShiftConfiguration head width (q+1)
  let r := hnnReadyShiftRule width q
  change r.forwardApplicable width length c i ∧ hnnRewriteAt c i r.rewrite.toPair = d
  have hC₀ : c i = .data := by simp [c,i,hnnReadyShift_even,Nat.not_le_of_lt hq]
  have hC₁ : c (i+1) = if q+1=width then .unborn else .idle := by
    simp [c,i,hnnReadyShift_odd,Nat.not_le_of_lt hq]
  have hD₀ : d i = if q=0 then .dead else .idle := by simp [d,i,hnnReadyShift_even,Nat.not_le_of_lt hq]
  have hD₁ : d (i+1) = .data := by simp [d,i,hnnReadyShift_odd,Nat.not_le_of_lt hq]
  have hLeft : c (i-1) = if q=0 then .dead else .data := by
    by_cases h0 : q=0
    · subst q
      have hPos : 0 < head := by by_contra! h; simp [show head=0 by omega] at hInterior
      simp [c,i,hnnReadyShiftConfiguration,show head-1<head by omega]
    · have hPrev : i-1 = head+2*(q-1)+1 := by dsimp [i]; omega
      rw [hPrev]
      simp [c,hnnReadyShift_odd,h0,show ¬width≤q-1 by omega,show q-1<q by omega]
  have hRight : c (i+2) = if q+1=width then .unborn else .data := by
    have hNext : i+2=head+2*(q+1) := by dsimp [i]; omega
    rw [hNext]
    by_cases hl : q+1=width
    · simp [c,hnnReadyShift_even,hl]
    · simp [c,hnnReadyShift_even,hl,show ¬width≤q+1 by omega]
  have hModes : q=0 ∧ q+1≠width ∨ q≠0 ∧ q+1=width ∨ q≠0 ∧ q+1≠width := by omega
  have hNotOne : 1 ≠ width := by omega
  refine ⟨⟨by dsimp [i]; omega,hnnReadyShift_atBond head width q hHead hInterior,?_,?_,?_⟩,?_⟩
  · rw [hC₀,hC₁]
    rcases hModes with ⟨h0,h1⟩ | ⟨h0,h1⟩ | ⟨h0,h1⟩ <;> simp [r,hnnReadyShiftRule,HNNRule.rewrite,h0,h1,hNotOne]
  · intro l hl
    refine ⟨by dsimp [i]; by_contra! h; simp [show head=0 by omega] at hInterior,?_⟩
    rcases hModes with ⟨h0,h1⟩ | ⟨h0,h1⟩ | ⟨h0,h1⟩ <;>
      simpa [r,hnnReadyShiftRule,HNNRule.rewrite,h0,h1,hLeft] using hl
  · intro l hl
    refine ⟨by dsimp [i]; omega,?_⟩
    rcases hModes with ⟨h0,h1⟩ | ⟨h0,h1⟩ | ⟨h0,h1⟩ <;>
      simpa [r,hnnReadyShiftRule,HNNRule.rewrite,h0,h1,hRight,hNotOne] using hl
  · funext j
    by_cases hj : j=i
    · subst j
      rw [hnnRewriteAt_left,hD₀]
      rcases hModes with ⟨h0,h1⟩ | ⟨h0,h1⟩ | ⟨h0,h1⟩ <;> simp [r,hnnReadyShiftRule,HNNRule.rewrite,h0,h1]
    · by_cases hj' : j=i+1
      · subst j
        rw [hnnRewriteAt_right,hD₁]
        rcases hModes with ⟨h0,h1⟩ | ⟨h0,h1⟩ | ⟨h0,h1⟩ <;> simp [r,hnnReadyShiftRule,HNNRule.rewrite,h0,h1]
      · rw [hnnRewriteAt_other _ _ _ hj hj']
        by_cases hBefore : j < head
        · simp [c,d,hnnReadyShiftConfiguration,hBefore]
        · have hI : (j-head)/2<q ↔ (j-head)/2<q+1 := by
            dsimp [i] at hj hj'
            omega
          simp only [c,d,hnnReadyShiftConfiguration,hI]

theorem hnnReadyShift_initial (head width : ℕ) (hw : 0 < width) :
    hnnReadyShiftConfiguration head width 0 = hnnPackedTrain head (head+2*width-2) none := by
  funext j
  by_cases h : j<head
  · simp [hnnReadyShiftConfiguration,hnnPackedTrain,h]
  · have hLeft : width ≤ (j-head)/2 → head+2*width-2<j := by omega
    by_cases hQ : width ≤ (j-head)/2
    · simp [hnnReadyShiftConfiguration,hnnPackedTrain,h,hQ,hLeft hQ]
    · by_cases hEven : (j-head)%2=0
      · simp [hnnReadyShiftConfiguration,hnnPackedTrain,h,hQ,hEven,show ¬head+2*width-2<j by omega]
      · have hEnd : (j-head)/2+1=width ↔ head+2*width-2<j := by omega
        simp [hnnReadyShiftConfiguration,hnnPackedTrain,h,hQ,hEven,hEnd]

theorem hnnReadyShift_final (head width : ℕ) (hw : 0 < width) :
    hnnReadyShiftConfiguration head width width = hnnPackedTrain (head+1) (head+2*width-1) none := by
  funext j
  by_cases h : j<head+1
  · by_cases hj : j<head
    · simp [hnnReadyShiftConfiguration,hnnPackedTrain,h,hj]
    · have h0 : j=head := by omega
      subst j
      simp [hnnReadyShift_even,hnnReadyShiftConfiguration,hnnPackedTrain,hw,Nat.not_le_of_lt hw]
  · have h' : ¬ j<head := by omega
    by_cases hQ : width ≤ (j-head)/2
    · simp [hnnReadyShiftConfiguration,hnnPackedTrain,h,h',hQ,show head+2*width-1<j by omega]
    · have hLive : ¬head+2*width-1<j := by omega
      have hRem : (j-head)%2=0 ↔ (j-(head+1))%2≠0 := by omega
      have hBody : ¬ (j-head)/2=0 ∨ (j-head)%2≠0 := by omega
      by_cases hEven : (j-head)%2=0
      · simp [hnnReadyShiftConfiguration,hnnPackedTrain,h,h',hQ,hLive,hEven,hRem.mp hEven,
          show (j-head)/2<width by omega,hBody.resolve_right (not_not_intro hEven)]
      · have hNow : (j-(head+1))%2=0 := by omega
        simp [hnnReadyShiftConfiguration,hnnPackedTrain,h,h',hQ,hLive,hEven,hNow,show (j-head)/2<width by omega]

private theorem hnnReadyShift_even_pos (width i : ℕ) (hi : i%2=0) :
    hnnBondPosition width i = .firstPair ∨ hnnBondPosition width i = .interiorPair ∨
      hnnBondPosition width i = .lastPair := by
  unfold hnnBondPosition
  simp only [hi,ite_true]
  split <;> simp
  split <;> simp_all

private theorem hnnReadyShift_odd_pos (width i : ℕ) (hi : i%2=1) :
    hnnBondPosition width i = .blockDivider ∨ hnnBondPosition width i = .interiorDivider := by
  simp only [hnnBondPosition,hi,Nat.one_ne_zero,ite_false]
  split <;> simp

theorem hnnReadyShiftConfiguration_allowed (head width length moved : ℕ) (hw : 0 < width)
    (hHead : head%2=0) (hInterior : head%(2*width) ≠ 0) (hL : head+2*width < length) :
    HNNLocallyAllowed width length (hnnReadyShiftConfiguration head width moved) := by
  let c := hnnReadyShiftConfiguration head width moved
  have hPos : 0 < head := by by_contra! h; simp [show head=0 by omega] at hInterior
  have hDead (j : ℕ) (hj : j<head) : c j = .dead := by simp [c,hnnReadyShiftConfiguration,hj]
  have hUnborn (j : ℕ) (hj : head+2*width ≤ j) : c j = .unborn := by
    simp [c,hnnReadyShiftConfiguration,show ¬j<head by omega,show width≤(j-head)/2 by omega]
  refine ⟨?_,?_,?_⟩
  · change hnnLeftAllowed (c 0) = true
    simp [hDead 0 hPos,hnnLeftAllowed]
  · change hnnRightAllowed (c (length-1)) = true
    simp [hUnborn (length-1) (by omega),hnnRightAllowed]
  · intro i _
    change hnnAllowedPair (hnnBondPosition width i) (c i,c (i+1)) = true
    by_cases hBefore : i+1<head
    · simp [hDead i (by omega),hDead (i+1) hBefore,hnnAllowedPair]
    by_cases hStart : i+1=head
    · have hi : i%2=1 := by omega
      have hp : hnnBondPosition width i = .interiorDivider := by simp [hnnBondPosition,hi,hStart,hInterior]
      rw [hDead i (by omega),hStart,hp,show c head = c (head+2*0) by simp]
      dsimp only [c]
      rw [hnnReadyShift_even]
      by_cases hm : 0<moved <;> simp [hm,Nat.not_le_of_lt hw,hnnAllowedPair]
    have hStart' : head ≤ i := by omega
    by_cases hFar : head+2*width ≤ i
    · simp [hUnborn i hFar,hUnborn (i+1) (by omega),hnnAllowedPair]
    let q := (i-head)/2
    have hq : q < width := by omega
    by_cases hEven : i%2=0
    · have hi : i=head+2*q := by omega
      have hEq : i+1=head+2*q+1 := by omega
      have hp := hnnReadyShift_even_pos width i hEven
      rw [show c i = c (head+2*q) from congrArg c hi,show c (i+1)=c (head+2*q+1) from congrArg c hEq]
      simp only [c,hnnReadyShift_even,hnnReadyShift_odd,Nat.not_le_of_lt hq,ite_false]
      by_cases hm : q<moved
      · by_cases h0 : q=0
        · have hm₀ : 0 < moved := by omega
          rcases hp with hp | hp | hp <;> simp [hnnAllowedPair,hm₀,h0,hp]
        · rcases hp with hp | hp | hp <;> simp [hnnAllowedPair,hm,h0,hp]
      · by_cases hLast : q+1=width <;> rcases hp with hp | hp | hp <;> simp [hnnAllowedPair,hm,hLast,hp]
    · have hi : i=head+2*q+1 := by omega
      have hEq : i+1=head+2*(q+1) := by omega
      have hp := hnnReadyShift_odd_pos width i (by omega)
      rw [show c i = c (head+2*q+1) from congrArg c hi,show c (i+1)=c (head+2*(q+1)) from congrArg c hEq]
      simp only [c,hnnReadyShift_even,hnnReadyShift_odd,Nat.not_le_of_lt hq,ite_false]
      by_cases hLast : q+1=width
      · have hB : hnnBondPosition width i = .interiorDivider := by
          have hEq' : i+1 = head+2*width := by omega
          have hN : (i+1)%(2*width) ≠ 0 := by rwa [hEq',Nat.add_mod_right]
          simp [hnnBondPosition,hEven,hN]
        by_cases hm : q<moved <;> simp [hLast,hm,hB,hnnAllowedPair]
      · have hQ : ¬width≤q+1 := by omega
        by_cases hm : q+1<moved
        · have hm' : q<moved := by omega
          rcases hp with hp | hp <;> simp [hQ,hm,hm',hp,hnnAllowedPair]
        · by_cases hm' : q<moved <;> rcases hp with hp | hp <;> simp [hQ,hm,hm',hLast,hp,hnnAllowedPair]

end QMA1D

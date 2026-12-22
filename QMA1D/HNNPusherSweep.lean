import QMA1D.HNNRewriteGuards

/-! The pusher moves a contiguous train of qubits across one pair of sites. -/

namespace QMA1D

set_option maxHeartbeats 1500000

def hnnPusherConfiguration (head cap cursor j : ℕ) : HNNLabel :=
  if j < head then .dead
  else if cap < j then .unborn
  else if j = cursor then .pusher
  else if j < cursor then
    if (j-head)%2=0 then .data else .idle
  else if (j-head)%2=1 then .data else .idle

def hnnPusherSwapRule (i : ℕ) : HNNRule :=
  if i%2=1 then .pushData else .pushIdle

private theorem hnnPusherSwapRule_spatial (width i : ℕ) :
    (hnnPusherSwapRule i).atBond width i = true := by
  by_cases h : i%2=1
  · simp [hnnPusherSwapRule,h,HNNRule.atBond]
  · have h' : i%2=0 := by omega
    simp [hnnPusherSwapRule,h',HNNRule.atBond]

theorem hnnPusherSweep_step (width length head cap i : ℕ)
    (hHead : head%2=1) (hi : head ≤ i) (hCap : i+1 ≤ cap) (hLength : cap < length) :
    let r := hnnPusherSwapRule i
    let c := hnnPusherConfiguration head cap (i+1)
    r.forwardApplicable width length c i ∧
      hnnRewriteAt c i r.rewrite.toPair = hnnPusherConfiguration head cap i := by
  dsimp only
  have hI : ¬ i < head := by omega
  have hI' : ¬ i+1 < head := by omega
  have hB : ¬cap < i := by omega
  have hB' : ¬cap < i+1 := by omega
  have hJ : i ≠ i+1 := by omega
  have hJ' : i+1 ≠ i := by omega
  have hs : ¬i+1 < i := by omega
  have hEven (h : i%2=1) : (i-head)%2=0 := by omega
  have hOdd (h : i%2=1) : (i+1-head)%2=1 := by omega
  have hEven' (h : ¬i%2=1) : (i-head)%2≠0 := by omega
  have hOdd' (h : ¬i%2=1) : (i+1-head)%2≠1 := by omega
  refine ⟨⟨by omega,hnnPusherSwapRule_spatial width i,?_,?_,?_⟩,?_⟩
  · by_cases h : i%2=1
    · simp [hnnPusherConfiguration,hnnPusherSwapRule,HNNRule.rewrite,h,hEven h,hI,hI',hB,hB',hJ]
    · simp [hnnPusherConfiguration,hnnPusherSwapRule,HNNRule.rewrite,h,hEven' h,hI,hI',hB,hB',hJ]
  · intro l hl
    by_cases h : i%2=1 <;> simp [hnnPusherSwapRule,HNNRule.rewrite,h] at hl
  · intro l hl
    by_cases h : i%2=1 <;> simp [hnnPusherSwapRule,HNNRule.rewrite,h] at hl
  · funext j
    by_cases he : j=i
    · subst j
      rw [hnnRewriteAt_left]
      by_cases h : i%2=1 <;> simp [hnnPusherConfiguration,hnnPusherSwapRule,HNNRule.rewrite,h,hI,hB]
    · by_cases he' : j=i+1
      · subst j
        rw [hnnRewriteAt_right]
        by_cases h : i%2=1
        · simp [hnnPusherConfiguration,hnnPusherSwapRule,HNNRule.rewrite,h,hOdd h,hI',hB',hJ',hs]
        · simp [hnnPusherConfiguration,hnnPusherSwapRule,HNNRule.rewrite,h,hOdd' h,hI',hB',hJ',hs]
      · rw [hnnRewriteAt_other _ _ _ he he']
        have hLt : j < i+1 ↔ j < i := by omega
        simp only [hnnPusherConfiguration,he,he',ite_false,hLt]

private theorem hnnPusher_bond_left (pos : HNNBondPosition) (h : pos = .firstPair ∨
    pos = .interiorPair ∨ pos = .lastPair) (b : HNNLabel) (hb : b = .data ∨ b = .pusher) :
    hnnAllowedPair pos (.dead,b) = true := by
  rcases h with rfl | rfl | rfl <;> rcases hb with rfl | rfl <;> decide

private theorem hnnPusher_even_position (width i : ℕ) (h : i%2=0) :
    hnnBondPosition width i = .firstPair ∨ hnnBondPosition width i = .interiorPair ∨
    hnnBondPosition width i = .lastPair := by
  simp only [hnnBondPosition,h,ite_true]
  split <;> simp
  split <;> simp_all

private theorem hnnPusher_odd_position (width i : ℕ) (h : i%2=1) :
    hnnBondPosition width i = .blockDivider ∨ hnnBondPosition width i = .interiorDivider := by
  simp only [hnnBondPosition,h,Nat.one_ne_zero,ite_false]
  split <;> simp

theorem hnnPusherConfiguration_allowed (width length head cap cursor : ℕ)
    (hHead : head%2=1) (hCap : cap%2=0) (hLo : head ≤ cursor) (hHi : cursor ≤ cap)
    (hLength : cap+1 < length) :
    HNNLocallyAllowed width length (hnnPusherConfiguration head cap cursor) := by
  let c := hnnPusherConfiguration head cap cursor
  refine ⟨?_,?_,?_⟩
  · change hnnLeftAllowed (c 0) = true
    simp [c,hnnPusherConfiguration,show 0<head by omega,hnnLeftAllowed]
  · change hnnRightAllowed (c (length-1)) = true
    simp [c,hnnPusherConfiguration,show ¬ length-1<head by omega,show cap<length-1 by omega,hnnRightAllowed]
  · intro i hi
    change hnnAllowedPair (hnnBondPosition width i) (c i,c (i+1)) = true
    by_cases hBefore : i+1 < head
    · simp [c,hnnPusherConfiguration,hBefore,show i<head by omega,hnnAllowedPair]
    by_cases hHeadBond : i+1=head
    · have hLeft : c i = .dead := by simp [c,hnnPusherConfiguration,show i<head by omega]
      have hRight : c (i+1) = .data ∨ c (i+1) = .pusher := by
        rw [hHeadBond]
        by_cases hAt : head=cursor
        · simp [c,hnnPusherConfiguration,hAt,show ¬cap<cursor by omega]
        · simp [c,hnnPusherConfiguration,hAt,show ¬cap<head by omega,show head<cursor by omega]
      rw [hLeft]
      exact hnnPusher_bond_left _ (hnnPusher_even_position width i (by omega)) _ hRight
    have hI : ¬i<head := by omega
    have hI' : ¬i+1<head := by omega
    by_cases hAfter : cap < i
    · simp [c,hnnPusherConfiguration,hI,hI',hAfter,show cap < i+1 by omega,hnnAllowedPair]
    have hPosEven (hEven : i%2=0) := hnnPusher_even_position width i hEven
    have hPosOdd (hOdd : i%2=1) := hnnPusher_odd_position width i hOdd
    by_cases hEnd : i=cap
    · have hFar : cap < i+1 := by omega
      have he := hPosEven (by omega)
      have hN : c (i+1) = .unborn := by simp [c,hnnPusherConfiguration,hI',hFar]
      rw [hN]
      by_cases hCursor : i=cursor
      · have hC : c i = .pusher := by
          simp only [c,hnnPusherConfiguration,if_neg hI,if_neg hAfter,if_pos hCursor]
        rw [hC]
        rcases he with he | he | he <;> simp [he,hnnAllowedPair]
      · have hC : c i = .data := by
          simp [c,hnnPusherConfiguration,hI,hAfter,hCursor,show ¬i<cursor by omega,
            show (i-head)%2=1 by omega]
        rw [hC]
        rcases he with he | he | he <;> simp [he,hnnAllowedPair]
    have hCap' : ¬cap < i+1 := by omega
    have hEven (h : i%2=0) : (i-head)%2=1 ∧ (i+1-head)%2=0 := by omega
    have hOdd (h : i%2≠0) : (i-head)%2=0 ∧ (i+1-head)%2=1 := by omega
    simp only [c,hnnPusherConfiguration,hI,hI',hAfter,hCap',ite_false]
    by_cases hCursor : i=cursor
    · have hNext : i+1≠cursor := by omega
      have hNext' : ¬i+1<cursor := by omega
      simp only [if_pos hCursor,if_neg hNext,if_neg hNext']
      by_cases he : i%2=0
      · have hh := (hEven he).2
        rcases hPosEven he with h | h | h <;> simp [hh,h,hnnAllowedPair]
      · have hh := (hOdd he).2
        rcases hPosOdd (by omega) with h | h <;> simp [hh,h,hnnAllowedPair]
    · by_cases hNext : i+1=cursor
      · have hPrev : i<cursor := by omega
        simp only [if_neg hCursor,if_pos hNext,if_pos hPrev]
        by_cases he : i%2=0
        · have hh := (hEven he).1
          rcases hPosEven he with h | h | h <;> simp [hh,h,hnnAllowedPair]
        · have hh := (hOdd he).1
          rcases hPosOdd (by omega) with h | h <;> simp [hh,h,hnnAllowedPair]
      · have hLT : i+1<cursor ↔ i<cursor := by omega
        simp only [hCursor,hNext,hLT,ite_false]
        by_cases hB : i<cursor <;> by_cases he : i%2=0
        · simp [hB,(hEven he).1,(hEven he).2,hnnAllowedPair]
        · simp [hB,(hOdd he).1,(hOdd he).2,hnnAllowedPair]
        · simp [hB,(hEven he).1,(hEven he).2,hnnAllowedPair]
        · simp [hB,(hOdd he).1,(hOdd he).2,hnnAllowedPair]

def hnnPackedTrain (head tail : ℕ) (activeAt : Option ℕ) (j : ℕ) : HNNLabel :=
  if j < head then .dead
  else if tail < j then .unborn
  else if activeAt = some j then .active
  else if (j-head)%2=0 then .data else .idle

def hnnPusherCreateRule (width tail : ℕ) : HNNRule :=
  if hnnBondPosition width tail = .blockDivider then .createBoundaryPusher else .createInteriorPusher

def hnnPusherRemoveRule (width head : ℕ) : HNNRule :=
  if hnnBondPosition width head = .blockDivider then .removeBoundaryPusher else .removeInteriorPusher

theorem hnnPusher_create (width length head tail : ℕ)
    (hHead : head%2=1) (hTail : tail%2=1) (hOrder : head ≤ tail) (hLength : tail+2 < length) :
    let c := hnnPackedTrain head tail (if hnnBondPosition width tail = .blockDivider then some tail else none)
    let r := hnnPusherCreateRule width tail
    r.forwardApplicable width length c tail ∧
      hnnRewriteAt c tail r.rewrite.toPair = hnnPusherConfiguration head (tail+1) (tail+1) := by
  let c := hnnPackedTrain head tail (if hnnBondPosition width tail = .blockDivider then some tail else none)
  let r := hnnPusherCreateRule width tail
  let d := hnnPusherConfiguration head (tail+1) (tail+1)
  change r.forwardApplicable width length c tail ∧ hnnRewriteAt c tail r.rewrite.toPair = d
  have hC₀ : c tail = if hnnBondPosition width tail = .blockDivider then .active else .data := by
    simp only [c,hnnPackedTrain,show ¬tail<head by omega,Nat.lt_irrefl,ite_false]
    split <;> simp [show (tail-head)%2=0 by omega]
  have hC₁ : c (tail+1) = .unborn := by simp [c,hnnPackedTrain,show ¬tail+1<head by omega]
  have hC₂ : c (tail+2) = .unborn := by simp [c,hnnPackedTrain,show ¬tail+2<head by omega,show tail<tail+2 by omega]
  have hD₀ : d tail = .data := by simp [d,hnnPusherConfiguration,show ¬tail<head by omega,show (tail-head)%2=0 by omega]
  have hD₁ : d (tail+1) = .pusher := by simp [d,hnnPusherConfiguration,show ¬tail+1<head by omega]
  have hDiv := hnnPusher_odd_position width tail hTail
  refine ⟨⟨by omega,?_,?_,?_,?_⟩,?_⟩
  · rcases hDiv with hp | hp <;> simp [r,hnnPusherCreateRule,HNNRule.atBond,hp]
  · rcases hDiv with hp | hp <;> simp [r,hnnPusherCreateRule,HNNRule.rewrite,hp,hC₀,hC₁]
  · intro l hl
    rcases hDiv with hp | hp <;> simp [r,hnnPusherCreateRule,HNNRule.rewrite,hp] at hl
  · intro l hl
    refine ⟨hLength,?_⟩
    rcases hDiv with hp | hp <;> simpa [r,hnnPusherCreateRule,HNNRule.rewrite,hp,hC₂] using hl
  · funext j
    by_cases hj : j=tail
    · subst j
      rw [hnnRewriteAt_left,hD₀]
      rcases hDiv with hp | hp <;> simp [r,hnnPusherCreateRule,HNNRule.rewrite,hp]
    · by_cases hj' : j=tail+1
      · subst j
        rw [hnnRewriteAt_right,hD₁]
        rcases hDiv with hp | hp <;> simp [r,hnnPusherCreateRule,HNNRule.rewrite,hp]
      · rw [hnnRewriteAt_other _ _ _ hj hj']
        by_cases hBefore : j < head
        · simp [c,d,hnnPackedTrain,hnnPusherConfiguration,hBefore]
        · by_cases hAfter : tail < j
          · simp [c,d,hnnPackedTrain,hnnPusherConfiguration,hBefore,hAfter,show tail+1<j by omega]
          · have hJ : j < tail+1 := by omega
            have hA : (if hnnBondPosition width tail = .blockDivider then some tail else none) ≠ some j := by
              split <;> simp [Ne.symm hj]
            simp [c,d,hnnPackedTrain,hnnPusherConfiguration,hBefore,hAfter,hj',hJ,hA,show ¬tail+1<j by omega]

theorem hnnPusher_remove (width length head cap : ℕ)
    (hHead : head%2=1) (hCap : head+1 ≤ cap) (hLength : cap < length) :
    let c := hnnPusherConfiguration head cap head
    let r := hnnPusherRemoveRule width head
    let d := hnnPackedTrain (head+1) cap
      (if hnnBondPosition width head = .blockDivider then some (head+1) else none)
    r.forwardApplicable width length c head ∧ hnnRewriteAt c head r.rewrite.toPair = d := by
  let c := hnnPusherConfiguration head cap head
  let r := hnnPusherRemoveRule width head
  let d := hnnPackedTrain (head+1) cap
    (if hnnBondPosition width head = .blockDivider then some (head+1) else none)
  change r.forwardApplicable width length c head ∧ hnnRewriteAt c head r.rewrite.toPair = d
  have hC₀ : c head = .pusher := by simp [c,hnnPusherConfiguration,show ¬cap<head by omega]
  have hC₁ : c (head+1) = .data := by simp [c,hnnPusherConfiguration,show ¬cap<head+1 by omega]
  have hCprev : c (head-1) = .dead := by simp [c,hnnPusherConfiguration,show head-1<head by omega]
  have hD₀ : d head = .dead := by simp [d,hnnPackedTrain]
  have hD₁ : d (head+1) = if hnnBondPosition width head = .blockDivider then .active else .data := by
    simp only [d,hnnPackedTrain,Nat.lt_irrefl,show ¬cap<head+1 by omega,ite_false,Nat.sub_self]
    split <;> simp
  have hDiv := hnnPusher_odd_position width head hHead
  refine ⟨⟨by omega,?_,?_,?_,?_⟩,?_⟩
  · rcases hDiv with hp | hp <;> simp [r,hnnPusherRemoveRule,HNNRule.atBond,hp]
  · rcases hDiv with hp | hp <;> simp [r,hnnPusherRemoveRule,HNNRule.rewrite,hp,hC₀,hC₁]
  · intro l hl
    refine ⟨by omega,?_⟩
    rcases hDiv with hp | hp <;> simpa [r,hnnPusherRemoveRule,HNNRule.rewrite,hp,hCprev] using hl
  · intro l hl
    rcases hDiv with hp | hp <;> simp [r,hnnPusherRemoveRule,HNNRule.rewrite,hp] at hl
  · funext j
    by_cases hj : j=head
    · subst j
      rw [hnnRewriteAt_left,hD₀]
      rcases hDiv with hp | hp <;> simp [r,hnnPusherRemoveRule,HNNRule.rewrite,hp]
    · by_cases hj' : j=head+1
      · subst j
        rw [hnnRewriteAt_right,hD₁]
        rcases hDiv with hp | hp <;> simp [r,hnnPusherRemoveRule,HNNRule.rewrite,hp]
      · rw [hnnRewriteAt_other _ _ _ hj hj']
        by_cases hBefore : j < head
        · simp [c,d,hnnPackedTrain,hnnPusherConfiguration,hBefore,show j<head+1 by omega]
        · have hBefore' : ¬ j<head+1 := by omega
          by_cases hAfter : cap < j
          · simp [c,d,hnnPackedTrain,hnnPusherConfiguration,hBefore,hBefore',hAfter]
          · have hA : (if hnnBondPosition width head = .blockDivider then some (head+1) else none) ≠ some j := by
              split <;> simp [Ne.symm hj']
            have hMod : (j-head)%2=1 ↔ (j-(head+1))%2=0 := by omega
            simp [c,d,hnnPackedTrain,hnnPusherConfiguration,hBefore,hBefore',hAfter,hj,hA,hMod]

end QMA1D

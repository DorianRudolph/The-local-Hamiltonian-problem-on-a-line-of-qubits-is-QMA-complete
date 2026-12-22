import QMA1D.HNNFiniteClockProgram

/-! A legal HNN clock step can be selected using four neighboring cells. -/

namespace QMA1D

open HNNBondPosition

abbrev HNNClockCell := HNNBondPosition × HNNLabel

private def positionEven (p : HNNBondPosition) : Bool :=
  p == interiorPair || p == firstPair || p == lastPair

private def ruleAtPosition (r : HNNRule) (p : HNNBondPosition) : Bool :=
  match r with
  | .gate => p == interiorDivider
  | .moveActive => p == interiorPair
  | .startActive => p == firstPair
  | .finishActive => p == lastPair
  | .moveFirst => p == interiorPair || p == lastPair
  | .moveMiddle | .moveOnly | .pushIdle => positionEven p
  | .moveLast => p == firstPair || p == interiorPair
  | .createBoundaryPusher | .removeBoundaryPusher => p == blockDivider
  | .createInteriorPusher | .removeInteriorPusher => p == interiorDivider
  | .pushData => !positionEven p

private theorem positionEven_exact (w i : ℕ) :
    positionEven (hnnBondPosition w i)=(i % 2 == 0) := by
  unfold hnnBondPosition
  split_ifs with h₀ h₁ h₂ h₃
  · simp [positionEven,h₀]
  · simp [positionEven,h₀]
  · simp [positionEven,h₀]
  · rw [beq_eq_false_iff_ne.mpr h₀]; decide
  · rw [beq_eq_false_iff_ne.mpr h₀]; decide

private theorem ruleAtPosition_exact (w i : ℕ) (r : HNNRule) :
    ruleAtPosition r (hnnBondPosition w i)=r.atBond w i := by
  cases r <;> simp only [ruleAtPosition,HNNRule.atBond,positionEven_exact]
  have h : i % 2 < 2 := Nat.mod_lt _ (by decide)
  have he : i%2=0 ∨ i%2=1 := by omega
  rcases he with he | he <;> simp [he]

private def checkLabelGuard (wanted actual : Option HNNLabel) : Bool :=
  match wanted with
  | none => true
  | some a => actual == some a

private theorem labelGuard_exact (wanted actual : Option HNNLabel) :
    checkLabelGuard wanted actual=true ↔ ∀ a, wanted=some a → actual=some a := by
  cases wanted <;> simp [checkLabelGuard]

def hnnWindowAdmissible (left : Option HNNClockCell) (x y : HNNClockCell)
    (right : Option HNNClockCell) (r : HNNRule) : Bool :=
  let z := r.rewrite.toPair
  ruleAtPosition r x.1 &&
    ((x.2,y.2) == r.rewrite.fromPair) &&
    checkLabelGuard r.rewrite.leftGuard (left.map Prod.snd) &&
    checkLabelGuard r.rewrite.rightGuard (right.map Prod.snd) &&
    (match left with | none => hnnLeftAllowed z.1 | some a => hnnAllowedPair a.1 (a.2,z.1)) &&
    hnnAllowedPair x.1 z &&
    (match right with | none => hnnRightAllowed z.2 | some b => hnnAllowedPair y.1 (z.2,b.2))

def hnnTaggedClockCell (w : ℕ) (c : ℕ → HNNLabel) (i : ℕ) : HNNClockCell :=
  (hnnBondPosition w i,c i)

def hnnClockWindowLeft (w : ℕ) (c : ℕ → HNNLabel) (i : ℕ) : Option HNNClockCell :=
  if 0 < i then some (hnnTaggedClockCell w c (i-1)) else none

def hnnClockWindowRight (w L : ℕ) (c : ℕ → HNNLabel) (i : ℕ) : Option HNNClockCell :=
  if i+2 < L then some (hnnTaggedClockCell w c (i+2)) else none

private theorem clockWindowLeft_guard (w : ℕ) (c : ℕ → HNNLabel) (i : ℕ) (a : HNNLabel) :
    (hnnClockWindowLeft w c i).map Prod.snd=some a ↔ 0 < i ∧ c (i-1)=a := by
  unfold hnnClockWindowLeft
  split <;> simp [*,hnnTaggedClockCell]

private theorem clockWindowRight_guard (w L : ℕ) (c : ℕ → HNNLabel) (i : ℕ) (a : HNNLabel) :
    (hnnClockWindowRight w L c i).map Prod.snd=some a ↔ i+2 < L ∧ c (i+2)=a := by
  unfold hnnClockWindowRight
  split <;> simp [*,hnnTaggedClockCell]

private theorem clockWindow_legal (w L : ℕ) (c : ℕ → HNNLabel) (i : ℕ) (z : HNNPair)
    (hi : i+1 < L) (hBefore : HNNLocallyAllowed w L c) :
    let l := if 0 < i then hnnAllowedPair (hnnBondPosition w (i-1)) (c (i-1),z.1) else hnnLeftAllowed z.1
    let r := if i+2 < L then hnnAllowedPair (hnnBondPosition w (i+1)) (z.2,c (i+2)) else hnnRightAllowed z.2
    (l=true ∧ hnnAllowedPair (hnnBondPosition w i) z=true ∧ r=true) ↔
      HNNLocallyAllowed w L (hnnRewriteAt c i z) := by
  intro l r
  let c' := hnnRewriteAt c i z
  have heL : c' i=z.1 := hnnRewriteAt_left c i z
  have heR : c' (i+1)=z.2 := hnnRewriteAt_right c i z
  have other {j : ℕ} (h1 : j≠i) (h2 : j≠i+1) : c' j=c j := hnnRewriteAt_other c i z h1 h2
  change _ ↔ HNNLocallyAllowed w L c'
  constructor
  · rintro ⟨hl,hm,hr⟩
    refine ⟨?_,?_,?_⟩
    · by_cases h : i=0
      · change hnnLeftAllowed (c' 0)=true
        rw [← h,heL]
        simpa [l,h] using hl
      · rw [other (Ne.symm h) (by omega)]
        exact hBefore.1
    · by_cases h : i+2 < L
      · rw [other (by omega) (by omega)]
        exact hBefore.2.1
      · have hk : L-1=i+1 := by omega
        rw [hk,heR]
        simpa [r,h] using hr
    · intro j hj
      by_cases h₁ : i=j+1
      · rw [← h₁,heL,other (by omega) (by omega)]
        have hh : 0 < i := by omega
        simpa [l,hh,show i-1=j by omega] using hl
      by_cases h₂ : j=i
      · subst j
        rwa [heL,heR]
      by_cases h₃ : j=i+1
      · subst j
        rw [heR,other (by omega) (by omega)]
        simpa [r,hj] using hr
      rw [other h₂ h₃,other (Ne.symm h₁) (by omega)]
      exact hBefore.2.2 _ hj
  · intro hAfter
    refine ⟨?_,?_,?_⟩
    · by_cases h : 0 < i
      · have hj : i-1+1 < L := by omega
        have hN := hAfter.2.2 (i-1) hj
        rw [show i-1+1=i by omega,heL,other (by omega) (by omega)] at hN
        simpa [l,h] using hN
      · have hi₀ : i=0 := by omega
        have hN := hAfter.1
        change hnnLeftAllowed (c' 0)=true at hN
        rw [← hi₀,heL] at hN
        simpa [l,h] using hN
    · have hN := hAfter.2.2 i hi
      simpa only [heL,heR] using hN
    · by_cases h : i+2 < L
      · have hN := hAfter.2.2 (i+1) h
        rw [heR,other (by omega) (by omega)] at hN
        simpa [r,h] using hN
      · have hN := hAfter.2.1
        rw [show L-1=i+1 by omega,heR] at hN
        simpa [r,h] using hN

theorem hnnWindowAdmissible_exact (w L : ℕ) (c : ℕ → HNNLabel) (i : ℕ) (r : HNNRule)
    (hi : i+1 < L) (hBefore : HNNLocallyAllowed w L c) :
    hnnWindowAdmissible (hnnClockWindowLeft w c i) (hnnTaggedClockCell w c i)
      (hnnTaggedClockCell w c (i+1)) (hnnClockWindowRight w L c i) r=true ↔
    r.forwardApplicable w L c i ∧ HNNLocallyAllowed w L (hnnRewriteAt c i r.rewrite.toPair) := by
  let z := r.rewrite.toPair
  have hL : (match hnnClockWindowLeft w c i with
      | none => hnnLeftAllowed z.1 | some a => hnnAllowedPair a.1 (a.2,z.1)) =
      (if 0 < i then hnnAllowedPair (hnnBondPosition w (i-1)) (c (i-1),z.1) else hnnLeftAllowed z.1) := by
    by_cases h : 0 < i <;> simp [hnnClockWindowLeft,h,hnnTaggedClockCell]
  have hR : (match hnnClockWindowRight w L c i with
      | none => hnnRightAllowed z.2 | some b => hnnAllowedPair (hnnBondPosition w (i+1)) (z.2,b.2)) =
      (if i+2 < L then hnnAllowedPair (hnnBondPosition w (i+1)) (z.2,c (i+2)) else hnnRightAllowed z.2) := by
    by_cases h : i+2 < L <;> simp [hnnClockWindowRight,h,hnnTaggedClockCell]
  simp only [hnnWindowAdmissible,hnnTaggedClockCell,ruleAtPosition_exact,Bool.and_eq_true,beq_iff_eq,
    labelGuard_exact,clockWindowLeft_guard,clockWindowRight_guard,HNNRule.forwardApplicable,hi,true_and]
  have h := clockWindow_legal w L c i z hi hBefore
  dsimp only at h
  rw [hL,hR,← h]
  tauto

end QMA1D

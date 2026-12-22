import QMA1D.HNNConfigurationFibers
import QMA1D.HNNClockComponents
import QMA1D.SitePair

/-! The two-site propagation terms restrict to the exact guarded clock edges. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem hnnBondEnds_distinct {length : ℕ} (e : Fin (length-1)) :
    bondLeft e ≠ bondRight e := by
  intro h
  have h' := congrArg Fin.val h
  change e.val=e.val+1 at h'
  omega

noncomputable section

def hnnPhysicalBondLift {length : ℕ} (i : Fin (length-1)) (A : Matrix HNNPairBasis HNNPairBasis ℂ) :
    Matrix (HNNPhysicalBasis length) (HNNPhysicalBasis length) ℂ :=
  liftSitePair (ι := fun _ => HNNBasis) (bondLeft i) (bondRight i) (hnnBondEnds_distinct i) A

def hnnPhysicalForwardHop {length : ℕ} (i : Fin (length-1)) (r : HNNRule) (G : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (HNNPhysicalBasis length) (HNNPhysicalBasis length) ℂ :=
  hnnPhysicalBondLift i (hnnRuleTransition r G)

theorem hnnPhysicalForwardHop_fiber {length : ℕ} (i : Fin (length-1)) (r : HNNRule)
    (G : Matrix (Fin 4) (Fin 4) ℂ) (c d : ℕ → HNNLabel) :
    (hnnPhysicalForwardHop i r G).submatrix
      (Subtype.val : HNNConfigurationFiber length d → HNNPhysicalBasis length)
      (Subtype.val : HNNConfigurationFiber length c → HNNPhysicalBasis length) =
      hnnConfigurationTransition (bondLeft i) (bondRight i) c d r G := by
  ext y x : 1
  have h : (∀ j, j≠bondLeft i → j≠bondRight i → y.val j=x.val j) ↔
      ∀ j : HNNPairSpectator (bondLeft i) (bondRight i), y.val j.val=x.val j.val := by
    constructor
    · intro hs j
      exact hs j.val j.property.1 j.property.2
    · intro hs j hL hR
      exact hs ⟨j,hL,hR⟩
  rw [Matrix.submatrix_apply,hnnPhysicalForwardHop,hnnPhysicalBondLift,liftSitePair_apply]
  by_cases hs : ∀ j : HNNPairSpectator (bondLeft i) (bondRight i), y.val j.val=x.val j.val
  · simp only [ite_eq_left (h.mpr hs),hnnConfigurationTransition,ite_eq_left hs]
  · simp only [ite_eq_right (fun hs' => hs (h.mp hs')),hnnConfigurationTransition,ite_eq_right hs]

theorem hnnPhysicalForwardHop_onClock {width rounds : ℕ}
    (i : Fin (2*width*rounds-1)) (r : HNNRule) (G : Matrix (Fin 4) (Fin 4) ℂ)
    (x y : HNNAllowedPhysicalBasis width (2*width*rounds))
    (hAt : r.atBond width i.val=true)
    (h : hnnPhysicalForwardHop i r G y.val x.val≠0) :
    r.forwardApplicable width (2*width*rounds) (hnnPhysicalLabel x.val) i.val ∧
      hnnPhysicalLabel y.val=hnnRewriteAt (hnnPhysicalLabel x.val) i.val r.rewrite.toPair := by
  let L := 2*width*rounds
  let a := bondLeft i
  let b := bondRight i
  let c := hnnPhysicalLabel x.val
  let d := hnnPhysicalLabel y.val
  have hx : HNNLocallyAllowed width L c := x.property
  have hy : HNNLocallyAllowed width L d := y.property
  have hi : i.val+1<L := by have := i.isLt; omega
  have hSides : ∀ j : Fin L, j≠a → j≠b → y.val j=x.val j := by
    by_contra hn
    apply h
    rw [hnnPhysicalForwardHop,hnnPhysicalBondLift,liftSitePair_apply,ite_eq_right hn]
  have hPairs : hnnPairLabel (x.val a,x.val b)=r.rewrite.fromPair ∧
      hnnPairLabel (y.val a,y.val b)=r.rewrite.toPair := by
    by_contra hn
    apply h
    rw [hnnPhysicalForwardHop,hnnPhysicalBondLift,liftSitePair_apply,ite_eq_left hSides,
      hnnRuleTransition,ite_eq_right hn]
  have hFrom : (c i.val,c (i.val+1))=r.rewrite.fromPair := by
    change (hnnPhysicalLabel x.val a.val,hnnPhysicalLabel x.val b.val)=_
    simpa only [hnnPhysicalLabel_in_range,hnnPairLabel] using hPairs.1
  have hTo : (d i.val,d (i.val+1))=r.rewrite.toPair := by
    change (hnnPhysicalLabel y.val a.val,hnnPhysicalLabel y.val b.val)=_
    simpa only [hnnPhysicalLabel_in_range,hnnPairLabel] using hPairs.2
  have hRewrite : d=hnnRewriteAt c i.val r.rewrite.toPair := by
    funext j
    by_cases hJ : j=i.val
    · rw [hJ,hnnRewriteAt_left]
      exact congrArg Prod.fst hTo
    · by_cases hJ' : j=i.val+1
      · rw [hJ',hnnRewriteAt_right]
        exact congrArg Prod.snd hTo
      · rw [hnnRewriteAt_other _ _ _ hJ hJ']
        by_cases hj : j<L
        · let k : Fin L := ⟨j,hj⟩
          have hA : k≠a := fun he => hJ (congrArg Fin.val he)
          have hB : k≠b := fun he => hJ' (congrArg Fin.val he)
          change hnnPhysicalLabel y.val k.val=hnnPhysicalLabel x.val k.val
          simp only [hnnPhysicalLabel_in_range, hSides k hA hB]
        · simp [c,d,hnnPhysicalLabel,L,hj]
  exact ⟨hnnRewrite_locallyAllowed_forward_all_positions hi hAt hFrom hx (hRewrite ▸ hy),hRewrite⟩

theorem hnnClockStep_transition_isometries {width rounds i : ℕ} {a b : HNNAllowedClock width rounds}
    {r : HNNRule} (G : Matrix (Fin 4) (Fin 4) ℂ) (hG : Gᴴ*G=1)
    (hA : r.forwardApplicable width (2*width*rounds) a.val i)
    (hR : b.val=hnnRewriteAt a.val i r.rewrite.toPair) :
    let e : Fin (2*width*rounds-1) := ⟨i,by have := hA.1; omega⟩
    let U := (hnnPhysicalForwardHop e r G).submatrix
      (Subtype.val : HNNConfigurationFiber (2*width*rounds) b.val → HNNPhysicalBasis (2*width*rounds))
      (Subtype.val : HNNConfigurationFiber (2*width*rounds) a.val → HNNPhysicalBasis (2*width*rounds))
    Uᴴ*U=1 ∧ U*Uᴴ=1 := by
  dsimp only
  rw [hnnPhysicalForwardHop_fiber]
  apply hnnConfigurationTransition_isometries _ _ (hnnBondEnds_distinct _) r G hG hA.2.2.1
  · rw [hR]
    exact Prod.ext (hnnRewriteAt_left _ _ _) (hnnRewriteAt_right _ _ _)
  · intro j
    rw [hR]
    exact hnnRewriteAt_other _ _ _
      (fun he => j.property.1 (Fin.ext he)) (fun he => j.property.2 (Fin.ext he))

def hnnPhysicalForwardMatrix (width length : ℕ)
    (gate : Fin (length-1) → Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (HNNPhysicalBasis length) (HNNPhysicalBasis length) ℂ :=
  ∑ i, ∑ r : HNNRule, if r.atBond width i.val then hnnPhysicalForwardHop i r (gate i) else 0

def hnnPhysicalPropagationMatrix (width length : ℕ)
    (gate : Fin (length-1) → Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (HNNPhysicalBasis length) (HNNPhysicalBasis length) ℂ :=
  let F := hnnPhysicalForwardMatrix width length gate
  Matrix.diagonal (fun a => ((hnnForwardDiagonalCount width length (hnnPhysicalLabel a) +
    hnnBackwardDiagonalCount width length (hnnPhysicalLabel a) : ℕ) : ℂ)) - (F+Fᴴ)

theorem hnnPhysicalLabel_fiber {width rounds : ℕ} (a : HNNAllowedClock width rounds)
    (x : HNNConfigurationFiber (2*width*rounds) a.val) : hnnPhysicalLabel x.val=a.val := by
  funext j
  by_cases hj : j<2*width*rounds
  · let i : Fin (2*width*rounds) := ⟨j,hj⟩
    change hnnPhysicalLabel x.val i.val=a.val i.val
    rw [hnnPhysicalLabel_in_range]
    exact x.property i
  · rw [hnnPhysicalLabel,dite_eq_right hj,a.property.2 j (by omega)]

theorem hnnPhysicalForwardMatrix_nonzero_step {width rounds : ℕ}
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ)
    (a b : HNNAllowedClock width rounds) (x : HNNConfigurationFiber (2*width*rounds) a.val)
    (y : HNNConfigurationFiber (2*width*rounds) b.val)
    (h : hnnPhysicalForwardMatrix width (2*width*rounds) gate y.val x.val≠0) :
    hnnClockStep a b := by
  have hx : HNNLocallyAllowed width (2*width*rounds) (hnnPhysicalLabel x.val) := by
    rw [hnnPhysicalLabel_fiber a x]
    exact a.property.1
  have hy : HNNLocallyAllowed width (2*width*rounds) (hnnPhysicalLabel y.val) := by
    rw [hnnPhysicalLabel_fiber b y]
    exact b.property.1
  by_contra hn
  apply h
  unfold hnnPhysicalForwardMatrix
  simp only [Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro r _
  cases hAt : r.atBond width i.val
  · simp [hAt]
  · simp only [hAt,ite_true]
    by_contra hNZ
    have h' := hnnPhysicalForwardHop_onClock i r (gate i) ⟨x.val,hx⟩ ⟨y.val,hy⟩ hAt hNZ
    dsimp only at h'
    rw [hnnPhysicalLabel_fiber a x,hnnPhysicalLabel_fiber b y] at h'
    exact hn ⟨i.val,r,h'.1,h'.2⟩

theorem hnnPhysicalForwardMatrix_on_edge {width rounds : ℕ}
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ)
    (a b : HNNAllowedClock width rounds) (i : Fin (2*width*rounds-1)) (r : HNNRule)
    (hA : r.forwardApplicable width (2*width*rounds) a.val i.val)
    (hR : b.val=hnnRewriteAt a.val i.val r.rewrite.toPair) :
    (hnnPhysicalForwardMatrix width (2*width*rounds) gate).submatrix
      (Subtype.val : HNNConfigurationFiber (2*width*rounds) b.val → HNNPhysicalBasis (2*width*rounds))
      (Subtype.val : HNNConfigurationFiber (2*width*rounds) a.val → HNNPhysicalBasis (2*width*rounds)) =
      hnnConfigurationTransition (bondLeft i) (bondRight i) a.val b.val r (gate i) := by
  rw [← hnnPhysicalForwardHop_fiber]
  ext y x : 1
  have hx : HNNLocallyAllowed width (2*width*rounds) (hnnPhysicalLabel x.val) := by
    rw [hnnPhysicalLabel_fiber a x]
    exact a.property.1
  have hy : HNNLocallyAllowed width (2*width*rounds) (hnnPhysicalLabel y.val) := by
    rw [hnnPhysicalLabel_fiber b y]
    exact b.property.1
  have hUnique (j : Fin (2*width*rounds-1)) (s : HNNRule) (hs : s.atBond width j.val=true)
      (h : hnnPhysicalForwardHop j s (gate j) y.val x.val≠0) : j=i ∧ s=r := by
    have h' := (hnnPhysicalForwardHop_onClock j s (gate j) ⟨x.val,hx⟩ ⟨y.val,hy⟩ hs h).1
    change s.forwardApplicable width (2*width*rounds) (hnnPhysicalLabel x.val) j.val at h'
    rw [hnnPhysicalLabel_fiber a x] at h'
    have hLocal := a.property.1
    simp only [Nat.mul_assoc] at hLocal h' hA
    obtain ⟨hj,hs⟩ := hnnForwardApplicable_unique hLocal h' hA
    exact ⟨Fin.ext hj,hs⟩
  simp only [Matrix.submatrix_apply,hnnPhysicalForwardMatrix,Matrix.sum_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single r]
    · simp [hA.2.1]
    · intro s _ hsr
      cases hs : s.atBond width i.val
      · simp [hs]
      · simp only [hs,ite_true]
        by_contra hn
        exact hsr (hUnique i s hs hn).2
    · simp
  · intro j _ hji
    apply Finset.sum_eq_zero
    intro s _
    cases hs : s.atBond width j.val
    · simp [hs]
    · simp only [hs,ite_true]
      by_contra hn
      exact hji (hUnique j s hs hn).1
  · simp

end
end QMA1D

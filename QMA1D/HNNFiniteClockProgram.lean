import QMA1D.HNNClockComponents

/-! The finite clock is evaluated using explicit words and bounded scans. -/

namespace QMA1D

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def hnnClockWordRead {length : ℕ} (word : Vector HNNLabel length) (i : ℕ) : HNNLabel :=
  if h : i<length then word[i] else .unborn

def hnnClockWordEncode (length : ℕ) (c : ℕ → HNNLabel) : Vector HNNLabel length :=
  Vector.ofFn (fun j => c j.val)

theorem hnnClockWord_roundTrip {length : ℕ} (c : ℕ → HNNLabel)
    (hTail : ∀ j, length≤j → c j=.unborn) :
    hnnClockWordRead (hnnClockWordEncode length c)=c := by
  funext j
  by_cases hj : j<length
  · simp [hnnClockWordRead,hnnClockWordEncode,hj]
  · simp [hnnClockWordRead,hj,hTail j (by omega)]

def hnnClockLocalCheck (width length : ℕ) (c : ℕ → HNNLabel) : Bool :=
  hnnLeftAllowed (c 0) && hnnRightAllowed (c (length-1)) &&
    (List.range (length-1)).all (fun i => hnnAllowedPair (hnnBondPosition width i) (c i,c (i+1)))

theorem hnnClockLocalCheck_spec (width length : ℕ) (c : ℕ → HNNLabel) :
    hnnClockLocalCheck width length c=true ↔ HNNLocallyAllowed width length c := by
  simp only [hnnClockLocalCheck,HNNLocallyAllowed,Bool.and_eq_true,List.all_eq_true,List.mem_range]
  constructor
  · rintro ⟨⟨hL,hR⟩,h⟩
    exact ⟨hL,hR,fun i hi => h i (by omega)⟩
  · rintro ⟨hL,hR,h⟩
    exact ⟨⟨hL,hR⟩,fun i hi => h i (by omega)⟩

def hnnClockViableOptions (width length : ℕ) (c : ℕ → HNNLabel) : List (ℕ × HNNRule) :=
  (hnnForwardOptions width length c).filter
    (fun p => hnnClockLocalCheck width length (hnnRewriteAt c p.1 p.2.rewrite.toPair))

theorem hnnClockViableOptions_spec (width length : ℕ) (c : ℕ → HNNLabel) (i : ℕ) (r : HNNRule) :
    (i,r) ∈ hnnClockViableOptions width length c ↔
      r.forwardApplicable width length c i ∧ HNNLocallyAllowed width length (hnnRewriteAt c i r.rewrite.toPair) := by
  rw [hnnClockViableOptions,List.mem_filter,hnnForwardOptions_spec,hnnClockLocalCheck_spec]

def hnnFiniteClockStep (width : ℕ) {length : ℕ} (word : Vector HNNLabel length) :
    Option ((ℕ × HNNRule) × Vector HNNLabel length) :=
  let c := hnnClockWordRead word
  (hnnClockViableOptions width length c).head?.map
    (fun p => (p, hnnClockWordEncode length (hnnRewriteAt c p.1 p.2.rewrite.toPair)))

def hnnFiniteClockTrace (width : ℕ) {length : ℕ} : ℕ → Vector HNNLabel length → List (ℕ × HNNRule)
  | 0, _ => []
  | k+1, word =>
    match hnnFiniteClockStep width word with
    | none => []
    | some (p,next) => p :: hnnFiniteClockTrace width k next

def hnnClockScanLimit (length : ℕ) : ℕ := (4*length+3)*length^2+4*length+2

def hnnCompiledClockTrace (width rounds : ℕ) : List (ℕ × HNNRule) :=
  let length := 2*width*rounds
  hnnFiniteClockTrace width (hnnClockScanLimit length) (hnnClockWordEncode length (hnnInitialConfiguration width))

noncomputable section

private theorem hnnClockStep_at_option {width rounds : ℕ} (hw : 2≤width)
    (a : HNNAllowedClock width rounds) :
    match hnnFiniteClockStep width (hnnClockWordEncode (2*width*rounds) a.val) with
    | none => (hnnClockGraph width rounds hw).next a=none
    | some ((i,r),word) =>
      ∃ b, (hnnClockGraph width rounds hw).next a=some b ∧
        word=hnnClockWordEncode (2*width*rounds) b.val ∧
        r.forwardApplicable width (2*width*rounds) a.val i ∧
        b.val=hnnRewriteAt a.val i r.rewrite.toPair := by
  unfold hnnFiniteClockStep
  rw [hnnClockWord_roundTrip a.val a.property.2]
  let L := 2*width*rounds
  let g := hnnClockGraph width rounds hw
  dsimp only
  cases hO : (hnnClockViableOptions width L a.val).head? with
  | none =>
    change g.next a=none
    cases hN : g.next a with
    | none => rfl
    | some b =>
      obtain ⟨i,r,hA,hR⟩ := (hnnClockGraph_next_iff hw a b).mp hN
      have hB : HNNLocallyAllowed width L (hnnRewriteAt a.val i r.rewrite.toPair) := hR ▸ b.property.1
      have hM := (hnnClockViableOptions_spec width L a.val i r).mpr ⟨hA,hB⟩
      rw [List.head?_eq_none_iff.mp hO] at hM
      cases hM
  | some p =>
    obtain ⟨i,r⟩ := p
    obtain ⟨hA,hB⟩ := (hnnClockViableOptions_spec width L a.val i r).mp (List.mem_of_head? hO)
    let c := hnnRewriteAt a.val i r.rewrite.toPair
    have hTail (j : ℕ) (hj : L≤j) : c j=.unborn := by
      have hi := hA.1
      change hnnRewriteAt a.val i r.rewrite.toPair j=.unborn
      rw [hnnRewriteAt_other _ _ _ (by omega) (by omega)]
      exact a.property.2 j hj
    let b : HNNAllowedClock width rounds := ⟨c,hB,hTail⟩
    exact ⟨b,(hnnClockGraph_next_iff hw a b).mpr ⟨i,r,hA,rfl⟩,rfl,hA,rfl⟩

theorem hnnFiniteClockTrace_follows {width rounds : ℕ} (hw : 2≤width)
    (a : HNNAllowedClock width rounds) (fuel : ℕ) :
    let g := hnnClockGraph width rounds hw
    let trace := hnnFiniteClockTrace width fuel (hnnClockWordEncode (2*width*rounds) a.val)
    trace.length≤fuel ∧ ∃ b, g.follow a trace.length=some b ∧ (trace.length<fuel → g.next b=none) := by
  let g := hnnClockGraph width rounds hw
  induction fuel generalizing a with
  | zero => exact ⟨le_rfl,a,rfl,fun h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    have hStep := hnnClockStep_at_option hw a
    unfold hnnFiniteClockTrace
    cases h : hnnFiniteClockStep width (hnnClockWordEncode (2*width*rounds) a.val) with
    | none =>
      rw [h] at hStep
      exact ⟨Nat.zero_le _,a,rfl,fun _ => hStep⟩
    | some p =>
      obtain ⟨p,word⟩ := p
      obtain ⟨i,r⟩ := p
      rw [h] at hStep
      obtain ⟨b,hNext,hWord,_,_⟩ := hStep
      simp only [hWord,List.length_cons]
      obtain ⟨hL,c,hC,hTerminal⟩ := ih b
      refine ⟨Nat.succ_le_succ hL,c,?_ ,fun hlt => hTerminal (Nat.lt_of_succ_lt_succ hlt)⟩
      rw [show (hnnFiniteClockTrace width k (hnnClockWordEncode (2*width*rounds) b.val)).length+1 =
        1+(hnnFiniteClockTrace width k (hnnClockWordEncode (2*width*rounds) b.val)).length by omega,
        g.follow_add,ClockPathGraph.follow,ClockPathGraph.follow,Option.bind_some]
      change g.next a=some b at hNext
      rw [hNext]
      exact hC

theorem hnnCompiledClockTrace_length {width rounds : ℕ} (hw : 2≤width)
    (a : HNNAllowedClock width rounds) (hA : a.val=hnnInitialConfiguration width) :
    (hnnCompiledClockTrace width rounds).length=(hnnClockGraph width rounds hw).pathEndIndex a := by
  let g := hnnClockGraph width rounds hw
  let k := hnnClockScanLimit (2*width*rounds)
  have hk : k=g.rankLimit := rfl
  have h := hnnFiniteClockTrace_follows hw a k
  rw [hA] at h
  change (hnnCompiledClockTrace width rounds).length≤k ∧ _ at h
  obtain ⟨hL,b,hB,hTerminal⟩ := h
  change g.follow a (hnnCompiledClockTrace width rounds).length=some b at hB
  change (hnnCompiledClockTrace width rounds).length<k → g.next b=none at hTerminal
  have hLe := g.follow_implies_le_end hB
  apply le_antisymm hLe
  by_contra! hlt
  have hltK := hlt.trans_le ((g.pathEndIndex_le a).trans hk.symm.le)
  obtain ⟨c,hC⟩ := g.follow_exists_to_end a ((hnnCompiledClockTrace width rounds).length+1) (by omega)
  rw [ClockPathGraph.follow,hB,Option.bind_some,hTerminal hltK] at hC
  cases hC

theorem hnnCompiledClockTrace_length_le (width rounds : ℕ) :
    (hnnCompiledClockTrace width rounds).length≤hnnClockScanLimit (2*width*rounds) := by
  have hBound (k : ℕ) (word : Vector HNNLabel (2*width*rounds)) :
      (hnnFiniteClockTrace width k word).length≤k := by
    induction k generalizing word with
    | zero => rfl
    | succ k ih =>
      unfold hnnFiniteClockTrace
      split
      · exact Nat.zero_le _
      · exact Nat.succ_le_succ (ih _)
  exact hBound _ _

end
end QMA1D

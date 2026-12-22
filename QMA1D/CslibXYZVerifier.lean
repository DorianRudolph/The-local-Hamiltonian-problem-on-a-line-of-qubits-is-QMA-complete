import CslibFrontier.Computability.Circuit.Quantum.Reversible.Sampling
import QMA1D.CslibPauliRuntime
import QMA1D.CslibPhaseVerifier
import QMA1D.CslibRuntimeRegisters
import QMA1D.CslibHardness
import QMA1D.CslibPauliColumns
import QMA1D.CslibXYZTrialSelection
import QMA1D.CslibReadoutFrames
import QMA1D.CslibTrialTensor
import QMA1D.CslibXYZRuntime

/-! Register allocation and native gate assembly for the length-uniform Part I verifier. -/

namespace QMA1D.PromiseStatement

open Cslib.Quantum Cslib.Quantum.Reversible Cslib.Quantum.GateCode Cslib.Circuits.Boolean Turing.MultiTapeTM
open scoped Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private abbrev BooleanCode := List (Op × List ℕ) × List ℕ

private def asPhase (g : GateCode) : PhaseGateCode := (false,g)
private def pX (target : ℕ) (controls : List ℕ) : PhaseGateCode := (false,false,target,controls)
private def pH (target : ℕ) : PhaseGateCode := (false,true,target,[])

private def shiftClassical (offset : ℕ) (gs : List GateCode) : List PhaseGateCode :=
  gs.map fun g => asPhase (g.shift offset)

private def duplicateInput (l offset : ℕ) : List PhaseGateCode :=
  (List.range l).map fun i => pX (offset+i) [i]

private def xyzWitnessWidth (l : ℕ) : ℕ := openXYZRoundsForLength l*l

private def roundBase (l : ℕ) (s : BooleanCode) (i : ℕ) : ℕ :=
  l+xyzWitnessWidth l+i*(samplerWidth (xyzSelectorWidth l) s+4)

private def roundFlag (l : ℕ) (s : BooleanCode) (i : ℕ) : ℕ :=
  roundBase l s i+samplerWidth (xyzSelectorWidth l) s

private def counterArity (l : ℕ) : ℕ := l+openXYZRoundsForLength l

private def xyzPhaseWidth (l : ℕ) (s k : BooleanCode) : ℕ :=
  roundBase l s (openXYZRoundsForLength l)+samplerWidth (counterArity l) k

private def slotPauliCodes (j enable target : ℕ) : List PhaseGateCode :=
  if j%3=0 then phaseControlledPauli .X enable target
  else if j%3=1 then phaseControlledPauli .Y enable target
  else phaseControlledPauli .Z enable target

private def branchCodes (l witness selector flag enable j : ℕ) : List PhaseGateCode :=
  let slot := j/2
  let bond := decide (slot<3*l)
  let address := if bond then slot else slot-3*l
  let site := address/3
  let choose := pX enable [flag, selector+j]
  if decide (site<l) && (!bond || decide (site+1<l)) then
    [choose] ++ (if j%2=0 then [] else [(true,false,enable,[]),(true,false,enable,[])]) ++
      slotPauliCodes address enable (witness+site) ++
      (if bond then slotPauliCodes address enable (witness+site+1) else []) ++ [choose]
  else []

private def fallbackCodes (count selector flag : ℕ) : List PhaseGateCode :=
  [pX (flag+2) []] ++
    (List.range count).map (fun j => pX (flag+2) [selector+j]) ++
    [pX (flag+3) [flag,flag+2]]

private def runtimeBodyCodes (l : ℕ) (s : BooleanCode) (witness base : ℕ) : List PhaseGateCode :=
  let flag := base+samplerWidth (xyzSelectorWidth l) s
  let select := base+samplerOutputStart (xyzSelectorWidth l) s
  shiftClassical 0 (hadamardCodes (base+l) (xyzSelectorBits l+l)) ++
    shiftClassical base (samplerClassicalCodes (xyzSelectorWidth l) s) ++ [pH flag] ++
    (List.range (xyzSelectionWidth l)).flatMap (branchCodes l witness select flag (flag+1)) ++
    fallbackCodes (xyzSelectionWidth l) select flag ++ [pH flag]

private def runtimeTrialCodes (l : ℕ) (s : BooleanCode) (i : ℕ) : List PhaseGateCode :=
  let base := roundBase l s i
  let flag := roundFlag l s i
  let select := base+samplerOutputStart (xyzSelectorWidth l) s
  let witness := l+i*l
  duplicateInput l base ++ shiftClassical 0 (hadamardCodes (base+l) (xyzSelectorBits l+l)) ++
    shiftClassical base (samplerClassicalCodes (xyzSelectorWidth l) s) ++ [pH flag] ++
    (List.range (xyzSelectionWidth l)).flatMap (branchCodes l witness select flag (flag+1)) ++
    fallbackCodes (xyzSelectionWidth l) select flag ++ [pH flag]

private def runtimeCounterCodes (l : ℕ) (s k : BooleanCode) : List PhaseGateCode :=
  let base := roundBase l s (openXYZRoundsForLength l)
  duplicateInput l base ++
    (List.range (openXYZRoundsForLength l)).map (fun i => pX (base+l+i) [roundFlag l s i]) ++
    shiftClassical base (samplerClassicalCodes (counterArity l) k) ++
    shiftClassical 0 (GateCode.swapCodes (base+samplerOutputStart (counterArity l) k))

/-- Fixed native gates for the given bit length and the compiled classical stages. -/
def xyzRuntimePhaseCodes (l : ℕ) (s k : BooleanCode) : List PhaseGateCode :=
  (List.range (openXYZRoundsForLength l)).flatMap (runtimeTrialCodes l s) ++ runtimeCounterCodes l s k

private theorem allAppend {A : Type} {P : A → Prop} {a b : List A}
    (ha : ∀ g∈a, P g) (hb : ∀ g∈b, P g) : ∀ g∈a++b, P g :=
  List.forall_mem_append.mpr ⟨ha,hb⟩

private theorem pX_wellFormed {width target : ℕ} {controls : List ℕ}
    (ht : target<width) (hc : ∀ c∈controls, c<width)
    (hN : (target::controls).Nodup) (hL : controls.length≤2) : (pX target controls).WellFormed width :=
  ⟨hL,hN,by intro j hj; rcases List.mem_cons.mp hj with rfl | hj; exact ht; exact hc j hj⟩

private theorem duplicateInput_wellFormed {l offset width : ℕ} (h : l≤offset) (hw : offset+l≤width) :
    ∀ g∈duplicateInput l offset, g.WellFormed width := by
  intro g hg
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
  have hI := List.mem_range.mp hi
  apply pX_wellFormed (by omega)
  · intro j hj
    obtain rfl := List.mem_singleton.mp hj
    omega
  · simp
    omega
  · simp

private theorem shiftClassical_wellFormed {offset width total : ℕ} {gs : List GateCode}
    (h : offset+width≤total) (hg : ∀ g∈gs, GateCode.WellFormed width g) :
    ∀ g∈shiftClassical offset gs, g.WellFormed total := by
  intro g hm
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
  exact GateCode.WellFormed.shift h (hg q hq)

private theorem slotPauliCodes_wellFormed {j en target N : ℕ}
    (he : en<N) (ht : target<N) (hd : en≠target) :
    ∀ g∈slotPauliCodes j en target, g.WellFormed N := by
  unfold slotPauliCodes
  split_ifs <;> exact phaseControlledPauli_wellFormed he ht hd _

private theorem branchCodes_wellFormed {l w sel flag en j N : ℕ}
    (hw : w+l≤sel) (hs : sel+j<flag) (he : flag<en) (hN : en<N) :
    ∀ g∈branchCodes l w sel flag en j, g.WellFormed N := by
  let slot := j/2
  let bond := decide (slot<3*l)
  let address := if bond then slot else slot-3*l
  let site := address/3
  let choose := pX en [flag,sel+j]
  change ∀ g∈(if decide (site<l) && (!bond || decide (site+1<l)) then
    [choose] ++ (if j%2=0 then [] else [(true,false,en,[]),(true,false,en,[])]) ++
      slotPauliCodes address en (w+site) ++ (if bond then slotPauliCodes address en (w+site+1) else []) ++
      [choose] else []), g.WellFormed N
  by_cases h : (decide (site<l) && (!bond || decide (site+1<l)))=true
  · rw [ite_eq_left h]
    have hSite := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    have hBond := (Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2)
    have hChoose : ∀ g∈[pX en [flag,sel+j]], g.WellFormed N := by
      intro g hg
      obtain rfl := List.mem_singleton.mp hg
      apply pX_wellFormed hN
      · intro k hk
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at hk
        rcases hk with rfl | rfl <;> omega
      · simp
        omega
      · simp
    have hSign : ∀ g∈(if j%2=0 then [] else
        [(true,false,en,[]),(true,false,en,[])]: List PhaseGateCode), g.WellFormed N := by
      split
      · simp
      · intro g hg
        simp only [List.mem_cons,List.mem_nil_iff,or_false,or_self] at hg
        subst g
        simp [PhaseGateCode.WellFormed,hN]
    apply allAppend _ hChoose
    apply allAppend
    · apply allAppend (allAppend hChoose hSign)
      exact slotPauliCodes_wellFormed hN (by omega) (by omega)
    · by_cases hb : bond=true
      · rw [ite_eq_left hb]
        have hSecond := of_decide_eq_true (hBond.resolve_left (by rw [hb]; decide))
        exact slotPauliCodes_wellFormed hN (by omega) (by omega)
      · rw [ite_eq_right hb]
        simp
  · rw [ite_eq_right h]
    simp

private theorem fallbackCodes_wellFormed {count select flag N : ℕ}
    (hs : select+count≤flag) (hN : flag+3<N) :
    ∀ g∈fallbackCodes count select flag, g.WellFormed N := by
  intro g hg
  simp only [fallbackCodes,← List.append_assoc,List.mem_append,List.mem_singleton,List.mem_map] at hg
  rcases hg with (rfl | ⟨j,hj,rfl⟩) | rfl
  · exact pX_wellFormed (by omega) (by simp) (by simp) (by simp)
  · have := List.mem_range.mp hj
    apply pX_wellFormed (by omega) (by simpa using (by omega : select+j<N)) _ (by simp)
    simp <;> omega
  · apply pX_wellFormed (by omega)
    · intro i hi
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hi
      rcases hi with rfl | rfl <;> omega
    · simp <;> omega
    · simp

private theorem roundBase_succ (l : ℕ) (s : BooleanCode) (i : ℕ) :
    roundBase l s (i+1)=roundFlag l s i+4 := by
  simp only [roundBase,roundFlag,Nat.add_mul,one_mul]
  omega

private theorem roundBase_mono (l : ℕ) (s : BooleanCode) {i j : ℕ} (h : i≤j) :
    roundBase l s i≤roundBase l s j :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

private theorem runtimeBodyCodes_wellFormed {l w base W : ℕ} {s : BooleanCode}
    (hSel : s.2.length=xyzSelectionWidth l) (hw : w+l≤base)
    (hNext : base+samplerWidth (xyzSelectorWidth l) s+4≤W) :
    ∀ g∈runtimeBodyCodes l s w base, g.WellFormed W := by
  let flag := base+samplerWidth (xyzSelectorWidth l) s
  let select := base+samplerOutputStart (xyzSelectorWidth l) s
  change flag+4≤W at hNext
  have hSel' : select+xyzSelectionWidth l=flag := by
    simp [select,flag,samplerWidth,hSel,Nat.add_assoc]
  have hW : w+l≤select := hw.trans (Nat.le_add_right _ _)
  have hSeed : base+xyzSelectorWidth l≤flag := by
    unfold flag samplerWidth samplerOutputStart samplerZero
    omega
  have hH : ∀ g∈[pH flag], g.WellFormed W := by
    intro g hg
    obtain rfl := List.mem_singleton.mp hg
    exact ⟨by omega,rfl⟩
  simp only [runtimeBodyCodes]
  apply allAppend _ hH
  apply allAppend _ (fallbackCodes_wellFormed hSel'.le (by omega))
  apply allAppend
  · apply allAppend _ hH
    apply allAppend
    · apply shiftClassical_wellFormed (width := W) (by omega)
      exact wellFormed_hadamardCodes (by unfold xyzSelectorWidth at hSeed; omega)
    · exact shiftClassical_wellFormed (by dsimp only [flag] at hNext; omega)
        (fun g hg => (isClassical_samplerClassicalCodes _ _ g hg).2)
  · intro g hg
    obtain ⟨j,hj,hg⟩ := List.mem_flatMap.mp hg
    have hJ := List.mem_range.mp hj
    exact branchCodes_wellFormed hW (by omega) (by omega) (by omega) g hg

private theorem roundWitness_end_le {l i : ℕ} {s : BooleanCode}
    (hi : i<openXYZRoundsForLength l) :
    l+i*l+l≤roundBase l s i := by
  have ht := Nat.mul_le_mul_right l (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at ht
  unfold roundBase xyzWitnessWidth
  omega

private theorem runtimeTrialCodes_eq_body (l : ℕ) (s : BooleanCode) (i : ℕ) :
    runtimeTrialCodes l s i =
      duplicateInput l (roundBase l s i) ++ runtimeBodyCodes l s (l+i*l) (roundBase l s i) := by
  simp [runtimeTrialCodes,runtimeBodyCodes,roundFlag,List.append_assoc]

private theorem runtimeTrialCodes_wellFormed_under {l W : ℕ} {s : BooleanCode} {i : ℕ}
    (hSel : s.2.length=xyzSelectionWidth l) (hi : i<openXYZRoundsForLength l)
    (hNext : roundFlag l s i+4≤W) :
    ∀ g∈runtimeTrialCodes l s i, g.WellFormed W := by
  rw [runtimeTrialCodes_eq_body]
  have hb : l≤roundBase l s i := (by omega : l≤l+i*l+l).trans (roundWitness_end_le hi)
  have hs : roundBase l s i+l≤roundFlag l s i := by
    unfold roundFlag samplerWidth samplerOutputStart samplerZero xyzSelectorWidth
    omega
  exact allAppend (duplicateInput_wellFormed hb (by omega))
    (runtimeBodyCodes_wellFormed hSel (roundWitness_end_le hi) hNext)

private theorem runtimeTrialCodes_wellFormed {l : ℕ} {s k : BooleanCode} {i : ℕ}
    (hSel : s.2.length=xyzSelectionWidth l) (hi : i<openXYZRoundsForLength l) :
    ∀ g∈runtimeTrialCodes l s i, g.WellFormed (xyzPhaseWidth l s k) := by
  apply runtimeTrialCodes_wellFormed_under hSel hi
  rw [← roundBase_succ l s i]
  exact (roundBase_mono l s (Nat.succ_le_of_lt hi)).trans (Nat.le_add_right _ _)

private theorem slotPauliCodes_targets_ge {l j en target : ℕ}
    (he : l≤en) (ht : l≤target) : ∀ g∈slotPauliCodes j en target, l≤g.2.2.1 := by
  unfold slotPauliCodes
  split_ifs
  all_goals
    intro g hg
    rcases phaseControlledPauli_target_mem _ g hg with hh | hh
    · rw [hh]; exact he
    · rw [hh]; exact ht

private theorem branchCodes_targets_ge {l w sel flag en j : ℕ}
    (hw : l≤w) (he : l≤en) : ∀ g∈branchCodes l w sel flag en j, l≤g.2.2.1 := by
  let slot := j/2
  let bond := decide (slot<3*l)
  let address := if bond then slot else slot-3*l
  let site := address/3
  let choose := pX en [flag,sel+j]
  change ∀ g∈(if decide (site<l) && (!bond || decide (site+1<l)) then
    [choose] ++ (if j%2=0 then [] else [(true,false,en,[]),(true,false,en,[])]) ++
      slotPauliCodes address en (w+site) ++ (if bond then slotPauliCodes address en (w+site+1) else []) ++
      [choose] else []), l≤g.2.2.1
  have hc : ∀ g ∈ [choose], l≤g.2.2.1 := by
    intro g hg
    obtain rfl := List.mem_singleton.mp hg
    exact he
  by_cases h : (decide (site<l) && (!bond || decide (site+1<l)))=true
  · rw [ite_eq_left h]
    apply allAppend _ hc
    apply allAppend
    · apply allAppend _ (slotPauliCodes_targets_ge he (by omega))
      apply allAppend hc
      by_cases hj : j%2=0
      · simp [hj]
      · simp only [hj,if_false,List.mem_cons,List.mem_nil_iff,or_false,or_self]
        intro g hg
        subst g
        exact he
    · by_cases hb : bond=true
      · rw [ite_eq_left hb]
        exact slotPauliCodes_targets_ge he (by omega)
      · rw [ite_eq_right hb]
        simp
  · rw [ite_eq_right h]
    simp

private theorem runtimeTrialCodes_targets_ge (l : ℕ) (s : BooleanCode) (i : ℕ) :
    ∀ g∈runtimeTrialCodes l s i, l≤g.2.2.1 := by
  let b := roundBase l s i
  let f := roundFlag l s i
  have hb : l≤b := by dsimp [b,roundBase]; omega
  have hf : l≤f := hb.trans (Nat.le_add_right _ _)
  have hFlag : ∀ g∈[pH f], l≤g.2.2.1 := by
    intro g hg
    obtain rfl := List.mem_singleton.mp hg
    exact hf
  simp only [runtimeTrialCodes]
  apply allAppend _ hFlag
  apply allAppend
  · apply allAppend
    · apply allAppend _ hFlag
      apply allAppend
      · apply allAppend
        · intro g hg
          obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
          change l≤b+j
          omega
        · intro g hg
          obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hg
          obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
          change l≤b+l+j+0
          omega
      · intro g hg
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hg
        change l≤q.2.1+b
        omega
    · intro g hg
      obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hg
      exact branchCodes_targets_ge (Nat.le_add_right _ _) (hf.trans (Nat.le_add_right _ _)) g hj
  · intro g hg
    simp only [fallbackCodes,List.mem_append,List.mem_singleton,List.mem_map] at hg
    rcases hg with (rfl | ⟨j,hj,rfl⟩) | rfl
    all_goals exact hf.trans (Nat.le_add_right _ _)

private theorem runtimeCounterCodes_wellFormed {l : ℕ} {s k : BooleanCode}
    (hCounter : k.2.length=1) :
    ∀ g∈runtimeCounterCodes l s k, g.WellFormed (xyzPhaseWidth l s k) := by
  let m := openXYZRoundsForLength l
  let base := roundBase l s m
  let W := xyzPhaseWidth l s k
  have hb : l≤base := by dsimp [base,roundBase]; omega
  have hw : base+counterArity l≤W := by
    change base+counterArity l≤base+samplerWidth (counterArity l) k
    unfold samplerWidth samplerOutputStart samplerZero
    omega
  have hOut : base+samplerOutputStart (counterArity l) k<W := by
    change base+samplerOutputStart (counterArity l) k<base+samplerWidth (counterArity l) k
    unfold samplerWidth
    omega
  have hOut' : 0<base+samplerOutputStart (counterArity l) k := by
    unfold samplerOutputStart
    omega
  simp only [runtimeCounterCodes,← List.append_assoc]
  apply allAppend
  · apply allAppend
    · apply allAppend (duplicateInput_wellFormed hb (by unfold counterArity at hw; omega))
      intro g hg
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
      have hI := List.mem_range.mp hi
      have hF : roundFlag l s i+4≤base := by
        rw [← roundBase_succ l s i]
        exact roundBase_mono l s (Nat.succ_le_of_lt hI)
      change (pX (base+l+i) [roundFlag l s i]).WellFormed W
      apply pX_wellFormed (by unfold counterArity at hw; omega)
      · intro j hj
        obtain rfl := List.mem_singleton.mp hj
        omega
      · simp <;> omega
      · simp
    · exact shiftClassical_wellFormed (by rfl)
        (fun g hg => (isClassical_samplerClassicalCodes _ _ g hg).2)
  · exact shiftClassical_wellFormed (width := W) (by omega)
      (fun q hq => (isClassical_swapCodes hOut' hOut q hq).2)

theorem xyzRuntimePhaseCodes_wellFormed {l : ℕ} {s k : BooleanCode}
    (hSel : s.2.length=xyzSelectionWidth l) (hCounter : k.2.length=1) :
    ∀ g∈xyzRuntimePhaseCodes l s k, g.WellFormed (xyzPhaseWidth l s k) := by
  unfold xyzRuntimePhaseCodes
  apply allAppend _ (runtimeCounterCodes_wellFormed hCounter)
  intro g hg
  obtain ⟨i,hi,hg⟩ := List.mem_flatMap.mp hg
  exact runtimeTrialCodes_wellFormed hSel (List.mem_range.mp hi) g hg

section

variable {A : Type} {e : A ↪ List Bool}

@[fun_prop] theorem shiftClassical_polytime {offset : A → ℕ} {gs : A → List GateCode}
    (ho : ComputableInPolyTime offset e encUnary)
    (hg : ComputableInPolyTime gs e (encList encGateCode)) :
    ComputableInPolyTime (fun x => shiftClassical (offset x) (gs x)) e (encList encPhaseGateCode) := by
  have h : ComputableInPolyTime (fun p : ℕ × GateCode => asPhase (p.2.shift p.1))
      (encPair encUnary encGateCode) encPhaseGateCode := by
    unfold asPhase GateCode.shift
    fun_prop
  exact ComputableInPolyTime.mapWith h ho hg

@[fun_prop] theorem duplicateInput_polytime {l off : A → ℕ} (hl : ComputableInPolyTime l e encUnary)
    (ho : ComputableInPolyTime off e encUnary) :
    ComputableInPolyTime (fun x => duplicateInput (l x) (off x)) e (encList encPhaseGateCode) := by
  unfold duplicateInput pX
  fun_prop

@[fun_prop] theorem classicalSampler_polytime {n : A → ℕ} {c : A → BooleanCode}
    (hn : ComputableInPolyTime n e encUnary) (hc : ComputableInPolyTime c e encCode) :
    ComputableInPolyTime (fun x => samplerClassicalCodes (n x) (c x)) e (encList encGateCode) := by
  have hZ : ComputableInPolyTime (fun x => samplerZero (n x) (c x)) e encUnary := by
    unfold samplerZero
    fun_prop
  have hG := computableInPolyTime_codes hn hZ (gates := fun x => (c x).1) hc.fst'
  have hO := computableInPolyTime_outputCopyCodes hZ (computableInPolyTime_samplerOutputStart hn hc) hc.snd'
  exact ComputableInPolyTime.listAppend' hG hO

@[fun_prop] theorem slotPauliCodes_polytime {j c t : A → ℕ}
    (hj : ComputableInPolyTime j e encUnary) (hc : ComputableInPolyTime c e encUnary)
    (ht : ComputableInPolyTime t e encUnary) :
    ComputableInPolyTime (fun x => slotPauliCodes (j x) (c x) (t x)) e (encList encPhaseGateCode) := by
  have hm := ComputableInPolyTime.unary_mod' hj (ComputableInPolyTime.const 3)
  have hX := phaseControlledPauli_polytime hc ht .X
  have hY := phaseControlledPauli_polytime hc ht .Y
  have hZ := phaseControlledPauli_polytime hc ht .Z
  unfold slotPauliCodes
  fun_prop

@[fun_prop] theorem branchCodes_polytime {l w sel flag en j : A → ℕ}
    (hl : ComputableInPolyTime l e encUnary) (hw : ComputableInPolyTime w e encUnary)
    (hs : ComputableInPolyTime sel e encUnary) (hf : ComputableInPolyTime flag e encUnary)
    (he : ComputableInPolyTime en e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => branchCodes (l x) (w x) (sel x) (flag x) (en x) (j x))
      e (encList encPhaseGateCode) := by
  let slot (x : A) := j x/2
  let bond (x : A) := decide (slot x<3*l x)
  let address (x : A) := if bond x then slot x else slot x-3*l x
  let site (x : A) := address x/3
  have hSlot : ComputableInPolyTime slot e encUnary := (ComputableInPolyTime.unary_div_const 2).comp hj
  have hMod := ComputableInPolyTime.unary_mod' hj (ComputableInPolyTime.const 2)
  have hScale := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hl
  have hBond : ComputableInPolyTime bond e encBool := ComputableInPolyTime.unary_lt' hSlot hScale
  have hAddr : ComputableInPolyTime address e encUnary :=
    ComputableInPolyTime.ite hBond hSlot (ComputableInPolyTime.unary_sub' hSlot hScale)
  have hSite : ComputableInPolyTime site e encUnary := (ComputableInPolyTime.unary_div_const 3).comp hAddr
  have hBound := ComputableInPolyTime.unary_lt' hSite hl
  have hNext := ComputableInPolyTime.unary_lt'
    (ComputableInPolyTime.unary_add' hSite (ComputableInPolyTime.const 1)) hl
  have hTarget := ComputableInPolyTime.unary_add' hw hSite
  have hPauli := slotPauliCodes_polytime hAddr he hTarget
  have hPauliNext := slotPauliCodes_polytime hAddr he
    (ComputableInPolyTime.unary_add' hTarget (ComputableInPolyTime.const 1))
  change ComputableInPolyTime (fun x =>
    if decide (site x<l x) && (!bond x || decide (site x+1<l x)) then
      [pX (en x) [flag x,sel x+j x]] ++
      (if j x%2=0 then [] else [(true,false,en x,[]),(true,false,en x,[])]) ++
      slotPauliCodes (address x) (en x) (w x+site x) ++
      (if bond x then slotPauliCodes (address x) (en x) (w x+site x+1) else []) ++
      [pX (en x) [flag x,sel x+j x]]
    else []) e (encList encPhaseGateCode)
  unfold pX
  fun_prop

@[fun_prop] theorem fallbackCodes_polytime {count select flag : A → ℕ}
    (hc : ComputableInPolyTime count e encUnary) (hs : ComputableInPolyTime select e encUnary)
    (hf : ComputableInPolyTime flag e encUnary) :
    ComputableInPolyTime (fun x => fallbackCodes (count x) (select x) (flag x)) e (encList encPhaseGateCode) := by
  unfold fallbackCodes pX
  fun_prop

@[fun_prop] theorem selectorWidth_polytime :
    ComputableInPolyTime xyzSelectorWidth encUnary encUnary := by
  have := xyzSelectorBits_polytime
  unfold xyzSelectorWidth
  fun_prop

@[fun_prop] theorem selectionWidth_polytime :
    ComputableInPolyTime xyzSelectionWidth encUnary encUnary := by
  unfold xyzSelectionWidth
  fun_prop

@[fun_prop] theorem witnessWidth_polytime :
    ComputableInPolyTime xyzWitnessWidth encUnary encUnary := by
  have := openXYZRoundsForLength_polytime
  unfold xyzWitnessWidth
  fun_prop

@[fun_prop] theorem counterArity_polytime :
    ComputableInPolyTime counterArity encUnary encUnary := by
  have := openXYZRoundsForLength_polytime
  unfold counterArity
  fun_prop

@[fun_prop] theorem roundBase_polytime {l i : A → ℕ} {s : A → BooleanCode}
    (hl : ComputableInPolyTime l e encUnary) (hi : ComputableInPolyTime i e encUnary)
    (hs : ComputableInPolyTime s e encCode) :
    ComputableInPolyTime (fun x => roundBase (l x) (s x) (i x)) e encUnary := by
  have := computableInPolyTime_samplerWidth (selectorWidth_polytime.comp hl) hs
  unfold roundBase
  fun_prop

@[fun_prop] theorem roundFlag_polytime {l i : A → ℕ} {s : A → BooleanCode}
    (hl : ComputableInPolyTime l e encUnary) (hi : ComputableInPolyTime i e encUnary)
    (hs : ComputableInPolyTime s e encCode) :
    ComputableInPolyTime (fun x => roundFlag (l x) (s x) (i x)) e encUnary := by
  have := computableInPolyTime_samplerWidth (selectorWidth_polytime.comp hl) hs
  unfold roundFlag
  fun_prop

@[fun_prop] theorem xyzPhaseWidth_polytime {s k : ℕ → BooleanCode}
    (hs : ComputableInPolyTime s encUnary encCode) (hk : ComputableInPolyTime k encUnary encCode) :
    ComputableInPolyTime (fun l => xyzPhaseWidth l (s l) (k l)) encUnary encUnary := by
  have := openXYZRoundsForLength_polytime
  have := computableInPolyTime_samplerWidth counterArity_polytime hk
  unfold xyzPhaseWidth
  fun_prop

private theorem runtimeTrialCodes_polytime {s : ℕ → BooleanCode}
    (hs : ComputableInPolyTime s encUnary encCode) :
    ComputableInPolyTime (fun p : ℕ × ℕ => runtimeTrialCodes p.1 (s p.1) p.2)
      (encPair encUnary encUnary) (encList encPhaseGateCode) := by
  have hl := ComputableInPolyTime.fst encUnary encUnary
  have hi := ComputableInPolyTime.snd encUnary encUnary
  have hS := hs.comp hl
  have hBase := roundBase_polytime hl hi hS
  have hFlag := roundFlag_polytime hl hi hS
  have hSeed := selectorWidth_polytime.comp hl
  have hQ := xyzSelectorBits_polytime.comp hl
  have hC := classicalSampler_polytime hSeed hS
  have hOut := computableInPolyTime_samplerOutputStart hSeed hS
  have hHad := computableInPolyTime_hadamardCodes
    (ComputableInPolyTime.unary_add' hBase hl) (ComputableInPolyTime.unary_add' hQ hl)
  have hSel := ComputableInPolyTime.unary_add' hBase hOut
  have hWitness := ComputableInPolyTime.unary_add' hl (ComputableInPolyTime.unary_mul' hi hl)
  have hEnable := ComputableInPolyTime.unary_add' hFlag (ComputableInPolyTime.const 1)
  have hCount := selectionWidth_polytime.comp hl
  have hx := ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary
  have hj := ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary
  have hBranch := branchCodes_polytime (hl.comp hx) (hWitness.comp hx) (hSel.comp hx)
    (hFlag.comp hx) (hEnable.comp hx) hj
  have hBranches := ComputableInPolyTime.flatMapWithInput
    (f := fun p j => branchCodes p.1 (p.1+p.2*p.1)
      (roundBase p.1 (s p.1) p.2+samplerOutputStart (xyzSelectorWidth p.1) (s p.1))
      (roundFlag p.1 (s p.1) p.2) (roundFlag p.1 (s p.1) p.2+1) j)
    (ComputableInPolyTime.range.comp hCount) hBranch
  have hCopy := duplicateInput_polytime hl hBase
  have hCoin := shiftClassical_polytime (ComputableInPolyTime.const 0) hHad
  have hSelector := shiftClassical_polytime hBase hC
  have hFallback := fallbackCodes_polytime hCount hSel hFlag
  have hHadFlag : ComputableInPolyTime (fun p : ℕ × ℕ => [pH (roundFlag p.1 (s p.1) p.2)])
      (encPair encUnary encUnary) (encList encPhaseGateCode) := by
    unfold pH
    fun_prop
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend'
          (ComputableInPolyTime.listAppend'
            (ComputableInPolyTime.listAppend' hCopy hCoin) hSelector) hHadFlag) hBranches) hFallback) hHadFlag

private theorem runtimeCounterCodes_polytime {s k : ℕ → BooleanCode}
    (hs : ComputableInPolyTime s encUnary encCode) (hk : ComputableInPolyTime k encUnary encCode) :
    ComputableInPolyTime (fun l => runtimeCounterCodes l (s l) (k l)) encUnary (encList encPhaseGateCode) := by
  have hm := openXYZRoundsForLength_polytime
  have hBase := roundBase_polytime ComputableInPolyTime.id' hm hs
  have hC := classicalSampler_polytime counterArity_polytime hk
  have hOut := computableInPolyTime_samplerOutputStart counterArity_polytime hk
  have hCopy := duplicateInput_polytime ComputableInPolyTime.id' hBase
  have hShift := shiftClassical_polytime hBase hC
  have ho := ComputableInPolyTime.unary_add' hBase hOut
  have hSwap : ComputableInPolyTime (fun l =>
      GateCode.swapCodes (roundBase l (s l) (openXYZRoundsForLength l)+samplerOutputStart (counterArity l) (k l)))
      encUnary (encList encGateCode) := by
    unfold GateCode.swapCodes GateCode.swapWireCodes
    fun_prop
  have ht := shiftClassical_polytime (ComputableInPolyTime.const 0) hSwap
  let copy (l i : ℕ) := pX (roundBase l (s l) (openXYZRoundsForLength l)+l+i) [roundFlag l (s l) i]
  have hGate : ComputableInPolyTime (fun p : ℕ × ℕ => copy p.1 p.2)
      (encPair encUnary encUnary) encPhaseGateCode := by
    have hF := ComputableInPolyTime.fst encUnary encUnary
    have hS := ComputableInPolyTime.snd encUnary encUnary
    have hBase' := hBase.comp hF
    have hFlag := roundFlag_polytime hF hS (hs.comp hF)
    unfold copy pX
    fun_prop
  have hCopies := ComputableInPolyTime.mapWithInput (f := copy) (ComputableInPolyTime.range.comp hm) hGate
  exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' hCopy hCopies) hShift) ht

theorem xyzRuntimePhaseCodes_polytime {s k : ℕ → BooleanCode}
    (hs : ComputableInPolyTime s encUnary encCode) (hk : ComputableInPolyTime k encUnary encCode) :
    ComputableInPolyTime (fun l => xyzRuntimePhaseCodes l (s l) (k l)) encUnary (encList encPhaseGateCode) := by
  have hTrials := ComputableInPolyTime.flatMapWithInput
    (f := fun l i => runtimeTrialCodes l (s l) i)
    (ComputableInPolyTime.range.comp openXYZRoundsForLength_polytime) (runtimeTrialCodes_polytime hs)
  exact ComputableInPolyTime.listAppend' hTrials (runtimeCounterCodes_polytime hs hk)

end

private noncomputable def selectorCircuit := Classical.choose xyzRuntimeSelector_uniform
private noncomputable def counterCircuit := Classical.choose xyzRuntimeCounter_uniform

/-- Polynomial-time uniform phase-gate assembly of the runtime selector,
Pauli readout, and counter, with an input-length-only register allocation. -/
noncomputable def openXYZPhaseVerifier : UniformPhaseVerifierFamily where
  width l := xyzPhaseWidth l (selectorCircuit l).code (counterCircuit l).code
  gates l := xyzRuntimePhaseCodes l (selectorCircuit l).code (counterCircuit l).code
  computableInPolyTime_width := xyzPhaseWidth_polytime
    (Classical.choose_spec xyzRuntimeSelector_uniform).1 (Classical.choose_spec xyzRuntimeCounter_uniform).1
  computableInPolyTime_gates := xyzRuntimePhaseCodes_polytime
    (Classical.choose_spec xyzRuntimeSelector_uniform).1 (Classical.choose_spec xyzRuntimeCounter_uniform).1
  le_width l := by unfold xyzPhaseWidth roundBase; omega
  width_pos l := by unfold xyzPhaseWidth samplerWidth samplerOutputStart; omega
  wellFormed l := xyzRuntimePhaseCodes_wellFormed
    (by simp [Cslib.Circuits.Circuit.code]) (by simp [Cslib.Circuits.Circuit.code])
  witnessLength := xyzWitnessWidth
  computableInPolyTime_witnessLength := witnessWidth_polytime
  add_witnessLength_le l := by unfold xyzPhaseWidth roundBase; omega

/-- The native Cslib verifier obtained by realifying the assembled phase gates. -/
noncomputable def openXYZUniformVerifier : UniformVerifierFamily :=
  openXYZPhaseVerifier.realify

private def counterClassical (l : ℕ) (s k : BooleanCode) : List GateCode :=
  let base := roundBase l s (openXYZRoundsForLength l)
  copyWireCodes base l id ++
    copyWireCodes (base+l) (openXYZRoundsForLength l) (roundFlag l s) ++
    (samplerClassicalCodes (counterArity l) k).map (GateCode.shift base) ++
    swapCodes (base+samplerOutputStart (counterArity l) k)

private theorem runtimeCounter_as_classical (l : ℕ) (s k : BooleanCode) :
    runtimeCounterCodes l s k = (counterClassical l s k).map asPhase := by
  simp [runtimeCounterCodes,counterClassical,duplicateInput,copyWireCodes,shiftClassical,
    asPhase,pX,List.map_append,List.map_map,Function.comp_def,GateCode.shift_zero]

private theorem runtimeCounter_classical {l : ℕ} {s k : BooleanCode} (hk : k.2.length=1) :
    IsClassical (xyzPhaseWidth l s k) (counterClassical l s k) := by
  intro g hg
  have hw := runtimeCounterCodes_wellFormed (l := l) (s := s) hk (asPhase g)
  rw [runtimeCounter_as_classical] at hw
  have hCl : g.1=false := by
    simp only [counterClassical,List.mem_append] at hg
    rcases hg with ((hg | hg) | hg) | hg
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
      rfl
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
      rfl
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hg
      exact (isClassical_samplerClassicalCodes _ _ _ hc).1
    · simp [swapCodes,swapWireCodes] at hg
      rcases hg with rfl | rfl | rfl <;> rfl
  exact ⟨hCl,hw (List.mem_map_of_mem hg)⟩

/-- In the assembled counter, the output wire reads the Boolean threshold
test of the actual trial flags, with the original input bits as its other inputs. -/
theorem xyzCounter_on_readout {l : ℕ} {s : BooleanCode}
    (K : Cslib.Circuits.Circuit signature (counterArity l) 1)
    (y : Fin (xyzPhaseWidth l s K.code) → Bool) (x : List Bool) (hx : x.length=l)
    (hPrefix : ∀ i<l, readBit y i=x.getD i false)
    (hClean : ∀ j, roundBase l s (openXYZRoundsForLength l)≤j → readBit y j=false) :
    let m := openXYZRoundsForLength l
    let results := List.ofFn fun i : Fin m => readBit y (roundFlag l s i.val)
    readBit (classicalRun (counterClassical l s K.code) y) 0 =
      K.eval interpretation (fun i => (x++results).getD i.val false) 0 := by
  intro m results
  let k := K.code
  let base := roundBase l s m
  let W := xyzPhaseWidth l s k
  let src : Fin (counterArity l) → Bool := fun i => (x++results).getD i.val false
  let A := copyWireCodes base l id
  let B := copyWireCodes (base+l) m (roundFlag l s)
  let y₁ := classicalRun A y
  let y₂ := classicalRun B y₁
  have hClean' (j : ℕ) (hj : base≤j) : readBit y j=false := hClean j hj
  have hBase : l≤base := by dsimp only [base,roundBase]; omega
  have hLt : base+l+m≤W := by
    change base+l+m≤base+samplerWidth (counterArity l) k
    unfold samplerWidth samplerOutputStart samplerZero counterArity
    omega
  have hFlag (i : ℕ) (hi : i<m) : roundFlag l s i<base := by
    have h := roundBase_mono l s (Nat.succ_le_of_lt hi)
    rw [roundBase_succ] at h
    exact lt_of_lt_of_le (by omega) h
  have hInput (j : ℕ) : readBit y₂ (base+j)=(x++results).getD j false := by
    by_cases hj : j<l
    · rw [show (x++results).getD j false = x.getD j false from List.getD_append _ _ _ _ (by omega)]
      rw [show readBit y₂ (base+j)=readBit y₁ (base+j) from
        copyWireCodes_read_other (Or.inl (by omega : base+j<base+l)) y₁]
      rw [show readBit y₁ (base+j)=readBit y (id j) from
        copyWireCodes_read (by omega : base+l≤W) (fun i hi => by dsimp [id]; omega) y hj (hClean' _ (by omega))]
      exact hPrefix j hj
    · by_cases hm : j<l+m
      · let i := j-l
        have hi : i<m := by dsimp [i]; omega
        have hAddr : base+j=base+l+i := by dsimp [i]; omega
        have hz : readBit y₁ (base+l+i)=false := by
          rw [copyWireCodes_read_other (Or.inr (by omega : base+l≤base+l+i)) y]
          exact hClean' _ (by omega)
        rw [hAddr,show readBit y₂ (base+l+i) = readBit y₁ (roundFlag l s i) from
          copyWireCodes_read hLt (fun i hi => (hFlag i hi).trans_le (by omega)) y₁ hi hz,
          copyWireCodes_read_other (Or.inl (hFlag i hi)) y,
          List.getD_append_right _ _ _ _ (by omega)]
        have hI : i<results.length := by simpa [results] using hi
        rw [show j-x.length=i by simp [hx,i],List.getD_eq_getElem _ _ hI]
        simp [results]
      · have ho : (x++results).length≤j := by simp [hx,results]; omega
        rw [List.getD_eq_default _ _ ho]
        rw [show readBit y₂ (base+j)=readBit y₁ (base+j) from
            copyWireCodes_read_other (Or.inr (by omega : base+l+m≤base+j)) y₁,
          copyWireCodes_read_other (Or.inr (by omega : base+l≤base+j)) y]
        exact hClean' _ (by omega)
  let e : Fin (samplerWidth (counterArity l) k) ↪ Fin W := blockEmb base le_rfl
  have hSeeds :
      y₂ ∘ e = inputState (samplerWidth (counterArity l) k) (List.ofFn src) := by
    have hL : (x++results).length=counterArity l := by simp [counterArity,hx,results,m]
    have hWord : List.ofFn src=x++results := by
      apply List.ext_getElem (by simp [hL])
      intro i hi h'i
      rw [List.getElem_ofFn]
      exact List.getD_eq_getElem _ _ h'i
    funext j
    have hAddr : (e j).val=base+j.val := by
      rw [show (e j).val=j.val+base from blockEmb_apply_val _ _ _]
      omega
    change y₂ (e j) = _
    rw [← readBit_fin y₂ (e j),hAddr,hInput,hWord]
    rfl
  have hb : 0<base+samplerOutputStart (counterArity l) k := by unfold samplerOutputStart; omega
  have hlt : base+samplerOutputStart (counterArity l) k<W := by
    change base+samplerOutputStart (counterArity l) k<base+samplerWidth (counterArity l) k
    have hk : k.2.length=1 := by simp [k,Cslib.Circuits.Circuit.code]
    simp [samplerWidth,hk]
  simp only [counterClassical,classicalRun_append]
  change readBit (classicalRun (swapCodes (base+samplerOutputStart (counterArity l) k))
    (classicalRun ((samplerClassicalCodes (counterArity l) k).map (GateCode.shift base)) y₂)) 0 =
      K.eval interpretation src 0
  rw [readBit_classicalRun_swapCodes hb hlt]
  exact samplerClassicalCodes_shift_output K le_rfl y₂ src hSeeds 0

set_option backward.isDefEq.respectTransparency false in
/-- The native counter converts the trial readout event into measurement of
qubit zero on any state supported on the prepared input and clean counter
registers. This includes superpositions and entangled trial outcomes. -/
theorem xyzCounter_probability {x : OpenXYZInput} {n : ℕ} {H : RationalXYZChain n} {a b : ℚ}
    (h : OpenXYZValid x H a b) (s : BooleanCode) :
    let l := (encOpenXYZBits x).length
    let m := openXYZRoundsForLength l
    let k := (counterCircuit l).code
    let W := xyzPhaseWidth l s k
    let base := roundBase l s m
    let T := dyadicVerifierThreshold m (xyzSlotNormalization l) a b
    ∀ v : Qubits W, (∀ y, v.ofLp y≠0 →
      (∀ i<l, readBit y i=(encOpenXYZBits x).getD i false) ∧
      ∀ j, base≤j → readBit y j=false) →
    measureProb ((Cslib.Quantum.Circuit.ofPhaseCodes W (runtimeCounterCodes l s k)).eval v) (accepting W) =
      measureProb v (Finset.univ.filter fun y =>
        T≤(List.ofFn fun i : Fin m => readBit y (roundFlag l s i.val)).count true) := by
  intro l m k W base T v hv
  have hk : k.2.length=1 := by simp [k,Cslib.Circuits.Circuit.code]
  have hw : 0<W := by dsimp only [W,xyzPhaseWidth,samplerWidth,samplerOutputStart]; omega
  rw [runtimeCounter_as_classical]
  have hCode : Cslib.Quantum.Circuit.ofPhaseCodes W ((counterClassical l s k).map asPhase) =
      Cslib.Quantum.Circuit.ofCodes W (counterClassical l s k) :=
    Cslib.Quantum.Circuit.ofPhaseCodes_map _
  rw [hCode,
    Cslib.Quantum.Circuit.measureProb_eval_ofCodes (runtimeCounter_classical hk),
    measureProb,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : v.ofLp y=0
  · simp [hy]
  · have hSupport := hv y hy
    let z := List.ofFn (fun i : Fin m => readBit y (roundFlag l s i.val))
    let src : Fin (counterArity l) → Bool := fun i => (encOpenXYZBits x++z).getD i.val false
    have hRead : readBit (classicalRun (counterClassical l s k) y) 0 =
        (counterCircuit l).eval interpretation src 0 :=
      xyzCounter_on_readout (counterCircuit l) y _ rfl hSupport.1 hSupport.2
    have hWord : List.ofFn src=encOpenXYZBits x++z := by
      apply List.ext_getElem (by
        rw [List.length_ofFn,List.length_append,List.length_ofFn]
        rfl)
      intro i hi h'i
      rw [List.getElem_ofFn]
      exact List.getD_eq_getElem _ _ h'i
    have hEval := (Classical.choose_spec xyzRuntimeCounter_uniform).2 l src 0
    change (counterCircuit l).eval interpretation src 0 = _ at hEval
    rw [hWord,xyzRuntimeCounter_exact h z (List.length_ofFn)] at hEval
    have hAccept : classicalRun (counterClassical l s k) y ∈ accepting W ↔ T≤z.count true := by
      rw [mem_accepting hw,← readBit_of_lt (classicalRun (counterClassical l s k) y) hw,hRead,hEval]
      simp [T,m,l]
    simp only [hAccept,z]

private def fallbackLabels (js : List ℕ) (select flag : ℕ) : List GateCode :=
  (false,flag+2,[]) :: js.map (fun j => (false,flag+2,[select+j]))

private theorem foldl_xor_eq_any_of_unique {js : List ℕ} (hn : js.Nodup) (f : ℕ → Bool)
    (hu : ∀ i∈js, ∀ j∈js, f i=true → f j=true → i=j) (b : Bool) :
    js.foldl (fun u j => u ^^ f j) b = (b ^^ js.any f) := by
  induction js generalizing b with
  | nil => simp
  | cons j js ih =>
    rw [List.foldl_cons,ih (List.nodup_cons.mp hn).2
      (fun i hi k hk => hu i (List.mem_cons_of_mem _ hi) k (List.mem_cons_of_mem _ hk)),
      List.any_cons]
    cases hJ : f j
    · simp
    · have hJ' : js.any f=false := by
        cases hh : js.any f
        · rfl
        · obtain ⟨i,hi,hfi⟩ := List.any_eq_true.mp hh
          have he := hu j List.mem_cons_self i (List.mem_cons_of_mem _ hi) hJ hfi
          exact ((List.nodup_cons.mp hn).1 (he ▸ hi)).elim
      simp [hJ']

private theorem fallbackLabels_read {N select flag count : ℕ} (hs : select+count≤flag)
    (hN : flag+3<N) (y : Fin N → Bool)
    (hu : ∀ i<count, ∀ j<count, readBit y (select+i)=true → readBit y (select+j)=true → i=j)
    (hBlank : readBit y (flag+2)=false) :
    readBit (classicalRun (fallbackLabels (List.range count) select flag) y) (flag+2) =
      !(List.range count).any (fun j => readBit y (select+j)) := by
  let L := fallbackLabels (List.range count) select flag
  have hc : IsClassical N L := by
    intro g hg
    simp only [L,fallbackLabels,List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact ⟨rfl,by simp,by simp,by simp; omega⟩
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
      have := List.mem_range.mp hj
      refine ⟨rfl,by simp,by simp; omega,?_⟩
      intro i hi
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hi
      rcases hi with rfl | rfl <;> omega
  have hRead : ∀ g∈L, ∀ g'∈L, target g∉controls g' := by
    intro g hg g' hg'
    have hT : target g=flag+2 := by
      rcases List.mem_cons.mp hg with rfl | hg
      · rfl
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hg
        rfl
    rw [hT]
    rcases List.mem_cons.mp hg' with rfl | hg'
    · simp
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg'
      have := List.mem_range.mp hj
      simp
      omega
  change readBit (classicalRun L y) (flag+2) = _
  rw [readBit_classicalRun_of_forall_notMem hc hRead]
  dsimp only [L,fallbackLabels]
  rw [List.foldl_cons,List.foldl_map,hBlank]
  simp only [target_mk,controls_mk,List.all_nil,List.all_cons,decide_true,
    Bool.and_true,Bool.true_and,Bool.false_xor]
  rw [foldl_xor_eq_any_of_unique List.nodup_range (fun j => readBit y (select+j))
    (fun i hi j hj => hu i (List.mem_range.mp hi) j (List.mem_range.mp hj))]
  simp

/-- The extra wire records the first Hadamard outcome precisely when no Pauli
term is selected. Its orthogonal states make the final flag a fair coin. -/
theorem xyzFallback_on_labels {N select flag count : ℕ} (hs : select+count≤flag)
    (hN : flag+3<N) (y : Fin N → Bool)
    (hu : ∀ i<count, ∀ j<count, readBit y (select+i)=true → readBit y (select+j)=true → i=j)
    (h₂ : readBit y (flag+2)=false) (h₃ : readBit y (flag+3)=false) :
    let L := fallbackLabels (List.range count) select flag ++ [(false,flag+3,[flag,flag+2])]
    let z := classicalRun L y
    (Cslib.Quantum.Circuit.ofPhaseCodes N (fallbackCodes count select flag)).eval (ket y)=ket z ∧
      readBit z flag=readBit y flag ∧
      readBit z (flag+3)=(readBit y flag && !(List.range count).any (fun j => readBit y (select+j))) := by
  intro L z
  have hCodes : fallbackCodes count select flag=L.map asPhase := by
    simp [L,fallbackCodes,fallbackLabels,asPhase,pX]
  have hc : IsClassical N L := by
    intro g hg
    have hMem : asPhase g∈fallbackCodes count select flag := by
      rw [hCodes]
      exact List.mem_map_of_mem hg
    refine ⟨?_,fallbackCodes_wellFormed hs hN _ hMem⟩
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_cons.mp hg with rfl | hg
      · rfl
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hg
        rfl
    · obtain rfl := List.mem_singleton.mp hg
      rfl
  have hOff (q : ℕ) (hq : q≠flag+2) :
      readBit (classicalRun (fallbackLabels (List.range count) select flag) y) q=readBit y q := by
    apply readBit_classicalRun_of_forall_ne _ y
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hq.symm
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hg
      exact hq.symm
  refine ⟨?_,?_,?_⟩
  · rw [hCodes]
    unfold asPhase
    rw [Cslib.Quantum.Circuit.ofPhaseCodes_map,Cslib.Quantum.Circuit.eval_ofCodes_ket hc]
  · change readBit (classicalRun (_++[_]) y) flag = _
    rw [classicalRun_append,classicalRun_cons,classicalRun_nil,readBit_classicalStep,hOff _ (by omega)]
    simp
  · change readBit (classicalRun (_++[_]) y) (flag+3) = _
    rw [classicalRun_append,classicalRun_cons,classicalRun_nil,readBit_classicalStep,
      hOff _ (by omega),h₃]
    simp only [target_mk,decide_true,controls_mk,hN,and_true,List.all_cons,List.all_nil,
      Bool.false_xor]
    rw [hOff _ (by omega),fallbackLabels_read hs hN y hu h₂]
    simp

/-- The fair-coin marker is dormant when a physical term is selected. -/
theorem xyzFallback_disabled_of_active {N select flag count : ℕ} (hs : select+count≤flag)
    (hN : flag+3<N) (y : Fin N → Bool)
    (hu : ∀ i<count, ∀ j<count, readBit y (select+i)=true → readBit y (select+j)=true → i=j)
    (h₂ : readBit y (flag+2)=false) (h₃ : readBit y (flag+3)=false)
    (ha : ∃ i<count, readBit y (select+i)=true) :
    (Cslib.Quantum.Circuit.ofPhaseCodes N (fallbackCodes count select flag)).eval (ket y)=ket y := by
  let L := fallbackLabels (List.range count) select flag
  let g : GateCode := (false,flag+3,[flag,flag+2])
  obtain ⟨he,hFlag,hEnd⟩ := xyzFallback_on_labels hs hN y hu h₂ h₃
  have hAny : (List.range count).any (fun j => readBit y (select+j))=true := by
    obtain ⟨i,hi,hb⟩ := ha
    exact List.any_eq_true.mpr ⟨i,List.mem_range.mpr hi,hb⟩
  have hSame : classicalRun (L++[g]) y=y := by
    apply funext_readBit
    intro q
    by_cases hq₃ : q=flag+3
    · subst q
      simpa [L,g,hAny,h₃] using hEnd
    rw [classicalRun_append,classicalRun_cons,classicalRun_nil,readBit_classicalStep]
    have hne : q≠target g := hq₃
    simp only [hne,false_and,decide_false,Bool.false_and,Bool.xor_false]
    by_cases hq₂ : q=flag+2
    · subst q
      rw [fallbackLabels_read hs hN y hu h₂,hAny,h₂]
      rfl
    · apply readBit_classicalRun_of_forall_ne _ y
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact Ne.symm hq₂
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hk
        exact Ne.symm hq₂
  exact he.trans (congrArg ket hSame)

/-- With every selector label zero, the fallback sets the empty-marker
wire and records the first Hadamard flag in a separate wire. -/
theorem xyzFallback_empty_ket {N select flag count : ℕ} (hs : select+count≤flag)
    (hN : flag+3<N) (y : Fin N → Bool)
    (ha : ∀ i<count, readBit y (select+i)=false)
    (h₂ : readBit y (flag+2)=false) (h₃ : readBit y (flag+3)=false) :
    (Circuit.ofPhaseCodes N (fallbackCodes count select flag)).eval (ket y) =
      ket (Function.update (Function.update y ⟨flag+2,by omega⟩ true)
        ⟨flag+3,hN⟩ (readBit y flag)) := by
  let L := fallbackLabels (List.range count) select flag
  let g : GateCode := (false,flag+3,[flag,flag+2])
  have hu (i : ℕ) (hi : i<count) (j : ℕ) (hj : j<count)
      (h : readBit y (select+i)=true) (_ : readBit y (select+j)=true) : i=j := by
    rw [ha i hi] at h
    contradiction
  obtain ⟨he,hFlag,hEnd⟩ := xyzFallback_on_labels hs hN y hu h₂ h₃
  have hAny : (List.range count).any (fun j => readBit y (select+j))=false := by
    by_contra hb
    have hc : (List.range count).any (fun j => readBit y (select+j))=true := by
      cases h' : (List.range count).any (fun j => readBit y (select+j))
      · exact (hb h').elim
      · rfl
    obtain ⟨i,hi,hh⟩ := List.any_eq_true.mp hc
    rw [ha i (List.mem_range.mp hi)] at hh
    contradiction
  refine he.trans (congrArg ket ?_)
  apply funext_readBit
  intro q
  by_cases hq : q<N
  · rw [readBit_of_lt _ hq,readBit_of_lt _ hq]
    by_cases h₄ : q=flag+3
    · subst q
      rw [Function.update_self,← readBit_of_lt (classicalRun (L++[g]) y) hN]
      simpa [L,g,hAny] using hEnd
    · rw [Function.update_of_ne (by intro h; exact h₄ (congrArg Fin.val h))]
      by_cases h₅ : q=flag+2
      · subst q
        rw [Function.update_self,← readBit_of_lt (classicalRun (L++[g]) y) hq,
          classicalRun_append,classicalRun_cons,classicalRun_nil,readBit_classicalStep]
        have hn : flag+2≠target g := by change flag+2≠flag+3; omega
        simp only [hn,false_and,decide_false,Bool.false_and,Bool.xor_false]
        rw [fallbackLabels_read hs hN y hu h₂,hAny]
        rfl
      · rw [Function.update_of_ne (by intro h; exact h₅ (congrArg Fin.val h)),
          ← readBit_of_lt (classicalRun (L++[g]) y) hq,← readBit_of_lt y hq,
          classicalRun_append,classicalRun_cons,classicalRun_nil,readBit_classicalStep]
        have hn : q≠target g := h₄
        simp only [hn,false_and,decide_false,Bool.false_and,Bool.xor_false]
        apply readBit_classicalRun_of_forall_ne _ y
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact Ne.symm h₅
        · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hk
          exact Ne.symm h₅
  · simp [readBit_of_le _ (Nat.le_of_not_gt hq)]

private def slotAxis (address : ℕ) : PauliAxis :=
  if address%3=0 then .X else if address%3=1 then .Y else .Z

private theorem slotPauliCodes_eq (j en target : ℕ) :
    slotPauliCodes j en target = phaseControlledPauli (slotAxis j) en target := by
  unfold slotPauliCodes slotAxis
  split_ifs <;> rfl

private theorem slotAxis_physical (i : ℕ) (p : PauliAxis) :
    slotAxis (3*i+(axisNumber p).val)=p := by
  cases p <;> simp [slotAxis,axisNumber,Nat.add_mod]

/-- A physical exchange label activates the two neighboring witness sites
using the Pauli axis and sign encoded in that label. -/
theorem xyzPauliBranch_bond (l w sel flag en : ℕ) (i : ℕ) (hi : i+1<l)
    (p : PauliAxis) (negative : Bool) :
    let k := 3*i+(axisNumber p).val
    let j := 2*k+negative.toNat
    branchCodes l w sel flag en j =
      [pX en [flag,sel+j]] ++
        (if negative then [(true,false,en,[]),(true,false,en,[])] else []) ++
        phaseControlledPauli p en (w+i) ++ phaseControlledPauli p en (w+i+1) ++
        [pX en [flag,sel+j]] := by
  intro k j
  have hp := (axisNumber p).isLt
  have hK : k<3*l := by dsimp only [k]; omega
  have hd : k/3=i := by dsimp only [k]; omega
  have hHalf : j/2=k := by cases negative <;> simp [j] <;> omega
  have hSign : (j%2=0) ↔ negative=false := by cases negative <;> simp [j,Nat.add_mod]
  have hSite : i<l := by omega
  unfold branchCodes
  dsimp only
  simp [hHalf,hK,hd,hSite,hi,hSign,slotPauliCodes_eq,slotAxis_physical i p,k]
  cases negative <;> simp

/-- A physical field label activates its single witness site. -/
theorem xyzPauliBranch_field (l w sel flag en : ℕ) (i : ℕ) (hi : i<l)
    (p : PauliAxis) (negative : Bool) :
    let k := 3*i+(axisNumber p).val
    let j := 2*(3*l+k)+negative.toNat
    branchCodes l w sel flag en j =
      [pX en [flag,sel+j]] ++
        (if negative then [(true,false,en,[]),(true,false,en,[])] else []) ++
        phaseControlledPauli p en (w+i) ++ [pX en [flag,sel+j]] := by
  intro k j
  have hp := (axisNumber p).isLt
  have hd : k/3=i := by dsimp only [k]; omega
  have hHalf : j/2=3*l+k := by cases negative <;> simp [j] <;> omega
  have hSign : (j%2=0) ↔ negative=false := by cases negative <;> simp [j,Nat.add_mod]
  have hK : ¬3*l+k<3*l := by omega
  have hSub : 3*l+k-3*l=k := by omega
  unfold branchCodes
  dsimp only
  simp only [hHalf,decide_eq_false hK,Bool.false_eq_true,ite_false,hSub,hd,
    decide_eq_true hi,Bool.not_false,Bool.true_or,Bool.true_and,ite_true,slotPauliCodes_eq,
    List.append_nil]
  cases hNeg : negative <;> simp [hSign,hNeg,slotAxis_physical i p,k]

private theorem branchCodes_eq_phasePauliBranch {l w sel flag en j N : ℕ}
    (hw : w+l≤sel) (hs : sel+j<flag) (he : flag<en) (hN : en<N) :
    let slot := j/2
    let bond := decide (slot<3*l)
    let address := if bond then slot else slot-3*l
    let site := address/3
    ∀ (hsite : site<l) (hbond : bond=true → site+1<l),
      branchCodes l w sel flag en j =
        phasePauliBranchCodes (⟨en,hN⟩ : Fin N) ⟨flag,he.trans hN⟩ ⟨sel+j,hs.trans (he.trans hN)⟩
          (slotAxis address)
          (⟨w+site,by omega⟩ :: (if hb : bond then [⟨w+site+1,by have := hbond hb; omega⟩] else []))
          (decide (j%2≠0)) := by
  intro slot bond address site hsite hbond
  have hguard : (decide (site<l) && (!bond || decide (site+1<l)))=true := by
    cases hb : bond
    · simp [hsite]
    · simp [hsite,hbond hb]
  change (if decide (site<l) && (!bond || decide (site+1<l)) then
    [pX en [flag,sel+j]] ++ (if j%2=0 then [] else [(true,false,en,[]),(true,false,en,[])]) ++
      slotPauliCodes address en (w+site) ++ (if bond then slotPauliCodes address en (w+site+1) else []) ++
      [pX en [flag,sel+j]] else []) = _
  rw [ite_eq_left hguard]
  by_cases hb : bond = true <;> by_cases hj : j%2=0 <;>
    simp [slotPauliCodes_eq,phasePauliBranchCodes_expand,pX,hb,hj,List.append_assoc]

private theorem branchCodes_disabled {l w sel flag en j N : ℕ}
    (hw : w+l≤sel) (hs : sel+j<flag) (he : flag<en) (hN : en<N)
    (x : Fin N → Bool) (hz : x ⟨en,hN⟩=false)
    (hb : (x ⟨flag,he.trans hN⟩ && x ⟨sel+j,hs.trans (he.trans hN)⟩)=false) :
    (Cslib.Quantum.Circuit.ofPhaseCodes N (branchCodes l w sel flag en j)).eval (ket x) = ket x := by
  let slot := j/2
  let bond := decide (slot<3*l)
  let address := if bond then slot else slot-3*l
  let site := address/3
  by_cases h : (decide (site<l) && (!bond || decide (site+1<l)))=true
  · have hSite := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    have hBond (hB : bond=true) : site+1<l := by
      have hh := (Bool.and_eq_true_iff.mp h).2
      rw [hB] at hh
      simpa using hh
    rw [branchCodes_eq_phasePauliBranch hw hs he hN hSite hBond]
    apply phasePauliBranch_disabled
    · exact Fin.ne_of_lt he |>.symm
    · exact Fin.ne_of_lt (hs.trans he) |>.symm
    · exact Fin.ne_of_lt hs |>.symm
    · intro hm
      rcases List.mem_cons.mp hm with hm | hm
      · have hv := congrArg Fin.val hm
        change en=w+site at hv
        omega
      · split at hm
        next hp =>
          have hv := congrArg Fin.val (List.mem_singleton.mp hm)
          change en=w+j/2/3+1 at hv
          have hp' : bond=true := hp
          have hB := hBond hp'
          have hEq : site=j/2/3 := by simp [site,address,hp',slot]
          omega
        next => contradiction
    · intro hm
      rcases List.mem_cons.mp hm with hm | hm
      · have hv := congrArg Fin.val hm
        change flag=w+site at hv
        omega
      · split at hm
        next hp =>
          have hv := congrArg Fin.val (List.mem_singleton.mp hm)
          change flag=w+j/2/3+1 at hv
          have hp' : bond=true := hp
          have hB := hBond hp'
          have hEq : site=j/2/3 := by simp [site,address,hp',slot]
          omega
        next => contradiction
    · intro hm
      rcases List.mem_cons.mp hm with hm | hm
      · have hv := congrArg Fin.val hm
        change sel+j=w+site at hv
        omega
      · split at hm
        next hp =>
          have hv := congrArg Fin.val (List.mem_singleton.mp hm)
          change sel+j=w+j/2/3+1 at hv
          have hp' : bond=true := hp
          have hB := hBond hp'
          have hEq : site=j/2/3 := by simp [site,address,hp',slot]
          omega
        next => contradiction
    · exact hz
    · exact hb
  · have hnil : branchCodes l w sel flag en j = [] := by
      unfold branchCodes
      dsimp only
      exact ite_eq_right h
    simp [hnil,Cslib.Quantum.Circuit.ofPhaseCodes]

private theorem xyzPauliBank_disabled_on_list {l w sel flag en N : ℕ}
    (hw : w+l≤sel) (he : flag<en) (hN : en<N)
    (x : Fin N → Bool) (hz : x ⟨en,hN⟩=false) (js : List ℕ)
    (hb : ∀ j∈js, sel+j<flag ∧ (readBit x flag && readBit x (sel+j))=false) :
    (Cslib.Quantum.Circuit.ofPhaseCodes N (js.flatMap (branchCodes l w sel flag en))).eval (ket x) = ket x := by
  induction js with
  | nil => simp [Cslib.Quantum.Circuit.ofPhaseCodes]
  | cons j js ih =>
    rw [List.flatMap_cons,ofPhaseCodes_append,Cslib.Quantum.Circuit.eval_append]
    obtain ⟨hj,hbit⟩ := hb j List.mem_cons_self
    rw [branchCodes_disabled hw hj he hN x hz]
    · exact ih (fun i hi => hb i (List.mem_cons_of_mem _ hi))
    · rwa [readBit_of_lt x (he.trans hN),readBit_of_lt x (hj.trans (he.trans hN))] at hbit

/-- The entire Pauli bank is dormant on a basis branch if its Hadamard
flag is zero or its selector labels are all zero. -/
theorem xyzPauliBank_disabled {l w sel flag en N : ℕ}
    (hw : w+l≤sel) (hs : sel+xyzSelectionWidth l≤flag) (he : flag<en) (hN : en<N)
    (x : Fin N → Bool) (hz : x ⟨en,hN⟩=false)
    (hb : ∀ j<xyzSelectionWidth l,
      (readBit x flag && readBit x (sel+j))=false) :
    (Cslib.Quantum.Circuit.ofPhaseCodes N
      ((List.range (xyzSelectionWidth l)).flatMap (branchCodes l w sel flag en))).eval (ket x) = ket x := by
  apply xyzPauliBank_disabled_on_list hw he hN x hz
  intro j hj
  have hj' := List.mem_range.mp hj
  exact ⟨by omega,hb j hj'⟩

/-- For one active label, the Pauli bank acts by the corresponding single
branch. Every other branch is dormant before and after that branch acts. -/
theorem xyzPauliBank_single {l w sel flag en N j : ℕ}
    (hw : w+l≤sel) (hs : sel+xyzSelectionWidth l≤flag) (he : flag<en) (hN : en<N)
    (hj : j<xyzSelectionWidth l) (x y : Fin N → Bool) (c : ℂ)
    (hx : x ⟨en,hN⟩=false) (hy : y ⟨en,hN⟩=false)
    (ho : ∀ i<xyzSelectionWidth l, i≠j →
      (readBit x flag && readBit x (sel+i))=false ∧ (readBit y flag && readBit y (sel+i))=false)
    (hBranch : (Cslib.Quantum.Circuit.ofPhaseCodes N (branchCodes l w sel flag en j)).eval (ket x)=c • ket y) :
    (Cslib.Quantum.Circuit.ofPhaseCodes N
      ((List.range (xyzSelectionWidth l)).flatMap (branchCodes l w sel flag en))).eval (ket x) = c • ket y := by
  have go (js : List ℕ) (hn : js.Nodup) (hJ : j∈js) (hLoc : ∀ i∈js, i<xyzSelectionWidth l) :
      (Cslib.Quantum.Circuit.ofPhaseCodes N (js.flatMap (branchCodes l w sel flag en))).eval (ket x) =
        c • ket y := by
    induction js with
    | nil => cases hJ
    | cons i js ih =>
      rw [List.flatMap_cons,ofPhaseCodes_append,Cslib.Quantum.Circuit.eval_append]
      obtain ⟨hNot,hNodup⟩ := List.nodup_cons.mp hn
      have hRest k (hk : k∈js) := hLoc k (List.mem_cons_of_mem _ hk)
      by_cases hEq : i=j
      · subst i
        rw [hBranch,map_smul,xyzPauliBank_disabled_on_list hw he hN y hy]
        intro k hk
        have hK := hRest k hk
        exact ⟨by omega,(ho k hK (fun h => hNot (h ▸ hk))).2⟩
      · have hI := hLoc i List.mem_cons_self
        have hi' : sel+i<flag := by omega
        have hOff := (ho i hI hEq).1
        rw [branchCodes_disabled hw hi' he hN x hx]
        · exact ih hNodup ((List.mem_cons.mp hJ).resolve_left (Ne.symm hEq)) hRest
        · rwa [readBit_of_lt x (he.trans hN),readBit_of_lt x (hi'.trans (he.trans hN))] at hOff
  exact go _ List.nodup_range (List.mem_range.mpr hj) (fun _ => List.mem_range.mp)

/-- The selected Pauli word and sign act on the witness, with the flag and
selector labels preserved and the enable wire restored. -/
theorem xyzPauliBank_on_labels {l w sel flag en N j : ℕ}
    (hw : w+l≤sel) (hs : sel+xyzSelectionWidth l≤flag) (he : flag<en) (hN : en<N)
    (hj : j<xyzSelectionWidth l) (x : Fin N → Bool)
    (hz : x ⟨en,hN⟩=false) (hFlag : readBit x flag=true) (hSelected : readBit x (sel+j)=true)
    (hUnique : ∀ i<xyzSelectionWidth l, i≠j → readBit x (sel+i)=false) :
    let slot := j/2
    let bond := decide (slot<3*l)
    let address := if bond then slot else slot-3*l
    let site := address/3
    ∀ (hsite : site<l) (hbond : bond=true → site+1<l),
    let e : Fin N := ⟨en,hN⟩
    let ts : List (Fin N) := ⟨w+site,by omega⟩ ::
      (if hb : bond then [⟨w+site+1,by have := hbond hb; omega⟩] else [])
    let z := phasePauliWordAction e (slotAxis address) ts (Function.update x e true)
    let y := Function.update z.2 e false
    (Cslib.Quantum.Circuit.ofPhaseCodes N
      ((List.range (xyzSelectionWidth l)).flatMap (branchCodes l w sel flag en))).eval (ket x) =
        ((if j%2=0 then 1 else -1)*z.1) • ket y ∧
      ∀ q : Fin N, sel≤q.val → q≠e → y q=x q := by
  intro slot bond address site hsite hbond e ts z y
  have hj' : sel+j<flag := by omega
  let f : Fin N := ⟨flag,he.trans hN⟩
  let r : Fin N := ⟨sel+j,hj'.trans (he.trans hN)⟩
  have hBelow (q : Fin N) (hq : q∈ts) : q.val<sel := by
    change q∈(⟨w+site,by omega⟩ :: (if hb : bond then
      [⟨w+site+1,by have := hbond hb; omega⟩] else [])) at hq
    rcases List.mem_cons.mp hq with hq | hq
    · have hq' := congrArg Fin.val hq
      change q.val=w+site at hq'
      omega
    · split at hq
      next hb =>
        have hq' := congrArg Fin.val (List.mem_singleton.mp hq)
        change q.val=w+site+1 at hq'
        have := hbond hb
        omega
      next => contradiction
  have hF : x f=true := (readBit_of_lt x (he.trans hN)).symm.trans hFlag
  have hR : x r=true := (readBit_of_lt x (hj'.trans (he.trans hN))).symm.trans hSelected
  have hClear : y e=false := Function.update_self ..
  have hOff (q : Fin N) (hq : sel≤q.val) (hne : q≠e) : y q=x q := by
    have hQ : q∉ts := fun hmem => Nat.not_lt_of_ge hq (hBelow q hmem)
    dsimp only [y,z]
    rw [Function.update_of_ne hne,phasePauliWord_off _ _ _ _ hQ,Function.update_of_ne hne]
  refine ⟨?_,hOff⟩
  apply xyzPauliBank_single hw hs he hN hj x y _ hz hClear
  · intro i hi hne
    have hi' : sel+i<en := by omega
    have hQ : (⟨sel+i,hi'.trans hN⟩ : Fin N)≠e := by
      exact Fin.ne_of_lt hi'
    have hY : readBit y (sel+i)=false := by
      rw [readBit_of_lt y (hi'.trans hN),hOff _ (by simp) hQ,← readBit_of_lt x (hi'.trans hN)]
      exact hUnique i hi hne
    simp [hY,hUnique i hi hne,Bool.and_false]
  · rw [branchCodes_eq_phasePauliBranch hw hj' he hN hsite hbond]
    change (Cslib.Quantum.Circuit.ofPhaseCodes N
      (phasePauliBranchCodes e f r (slotAxis address) ts (decide (j%2≠0)))).eval (ket x) = _
    have h1 : e≠f := (Fin.ne_of_lt he).symm
    have h2 : e≠r := (Fin.ne_of_lt (hj'.trans he)).symm
    have h3 : f≠r := (Fin.ne_of_lt hj').symm
    have hnE : e∉ts := fun hh => by
      have hh' := hBelow e hh
      change en<sel at hh'
      omega
    have hnF : f∉ts := fun hh => by
      have hh' := hBelow f hh
      change flag<sel at hh'
      omega
    have hnR : r∉ts := fun hh => by
      have hh' := hBelow r hh
      change sel+j<sel at hh'
      omega
    have heval := phasePauliBranch_ket e f r (slotAxis address) ts (decide (j%2≠0))
      x h1 h2 h3 hnE hnF hnR hz
    dsimp only at heval
    rw [hF,hR] at heval
    simp only [Bool.and_self,Bool.and_true,decide_eq_true_eq] at heval
    by_cases hJ : j%2=0 <;> simpa [hJ,z,y] using heval

private def runtimeReadoutCodes (l w sel flag : ℕ) : List PhaseGateCode :=
  [pH flag] ++
    (List.range (xyzSelectionWidth l)).flatMap (branchCodes l w sel flag (flag+1)) ++
    fallbackCodes (xyzSelectionWidth l) sel flag ++ [pH flag]

/-- On an active selector label, the native readout has the exact
two-Hadamard basis columns for the indicated signed Pauli word. -/
theorem xyzReadout_selected_ket {l w sel flag N j : ℕ}
    (hw : w+l≤sel) (hs : sel+xyzSelectionWidth l≤flag) (hN : flag+3<N)
    (hj : j<xyzSelectionWidth l) (x : Fin N → Bool)
    (hx : readBit x flag=false) (hz : readBit x (flag+1)=false)
    (h₂ : readBit x (flag+2)=false) (h₃ : readBit x (flag+3)=false)
    (hSel : readBit x (sel+j)=true)
    (hUnique : ∀ i<xyzSelectionWidth l, i≠j → readBit x (sel+i)=false) :
    let slot := j/2
    let bond := decide (slot<3*l)
    let address := if bond then slot else slot-3*l
    let site := address/3
    ∀ (hsite : site<l) (hbond : bond=true → site+1<l),
    let f : Fin N := ⟨flag,by omega⟩
    let e : Fin N := ⟨flag+1,by omega⟩
    let ts : List (Fin N) := ⟨w+site,by omega⟩ ::
      (if hb : bond then [⟨w+site+1,by have := hbond hb; omega⟩] else [])
    let x₁ := Function.update x f true
    let z := phasePauliWordAction e (slotAxis address) ts (Function.update x₁ e true)
    let y := Function.update z.2 e false
    let c := (if j%2=0 then (1 : ℂ) else -1)*z.1
    (Cslib.Quantum.Circuit.ofPhaseCodes N (runtimeReadoutCodes l w sel flag)).eval (ket x) =
      (1/2 : ℂ) • (ket x + ket x₁ + c • (ket (Function.update y f false) - ket y)) := by
  intro slot bond address site hsite hbond f e ts x₁ z y c
  let bank := (List.range (xyzSelectionWidth l)).flatMap (branchCodes l w sel flag (flag+1))
  let fallback := fallbackCodes (xyzSelectionWidth l) sel flag
  let U := Cslib.Quantum.Circuit.ofPhaseCodes N bank ++ Cslib.Quantum.Circuit.ofPhaseCodes N fallback
  have he : flag<flag+1 := Nat.lt_succ_self _
  have heN : flag+1<N := by omega
  have hfN : flag<N := by omega
  have hp (i : ℕ) (hi : i<xyzSelectionWidth l) : sel+i<flag := by omega
  have hFlag₀ : x f=false := (readBit_of_lt x hfN).symm.trans hx
  have hFlag₁ : readBit x₁ flag=true := by
    rw [readBit_of_lt _ hfN]
    exact Function.update_self ..
  have hUpdateOff (q : ℕ) (hq : q<N) (hne : q≠flag) : readBit x₁ q=readBit x q := by
    rw [readBit_of_lt _ hq,readBit_of_lt _ hq]
    apply Function.update_of_ne
    intro hh
    exact hne (congrArg Fin.val hh)
  have hC₁ : x₁ e=false := by
    rw [← readBit_of_lt x₁ heN,hUpdateOff _ heN (by omega)]
    exact hz
  have hSame₁ (i : ℕ) (hi : i<xyzSelectionWidth l) : readBit x₁ (sel+i)=readBit x (sel+i) :=
    hUpdateOff _ ((hp i hi).trans hfN) (Nat.ne_of_lt (hp i hi))
  have hSel₁ : readBit x₁ (sel+j)=true := (hSame₁ j hj).trans hSel
  have hUnique₁ (i : ℕ) (hi : i<xyzSelectionWidth l) (hne : i≠j) : readBit x₁ (sel+i)=false :=
    (hSame₁ i hi).trans (hUnique i hi hne)
  have hBank₀ : (Cslib.Quantum.Circuit.ofPhaseCodes N bank).eval (ket x)=ket x :=
    xyzPauliBank_disabled hw hs he heN x ((readBit_of_lt x heN).symm.trans hz)
      (fun i _ => by simp [hx])
  have hBank := @xyzPauliBank_on_labels l w sel flag (flag+1) N j hw hs he heN hj
    x₁ hC₁ hFlag₁ hSel₁ hUnique₁ hsite hbond
  have hBank₁ : (Cslib.Quantum.Circuit.ofPhaseCodes N bank).eval (ket x₁)=c • ket y := hBank.1
  have hOff (q : Fin N) (hq : sel≤q.val) (hne : q≠e) : y q=x₁ q := hBank.2 q hq hne
  have hLabels (q : ℕ) (hq : q<N) (hLo : sel≤q) (hne : q≠flag+1) :
      readBit y q=readBit x₁ q := by
    rw [readBit_of_lt y hq,readBit_of_lt x₁ hq]
    exact hOff ⟨q,hq⟩ hLo (fun hh => hne (congrArg Fin.val hh))
  have hYFlag : y f=true := (readBit_of_lt y hfN).symm.trans
    ((hLabels flag hfN (by omega) (by omega)).trans hFlag₁)
  have hY₂ : readBit y (flag+2)=false := (hLabels _ (by omega) (by omega) (by omega)).trans
    ((hUpdateOff _ (by omega) (by omega)).trans h₂)
  have hY₃ : readBit y (flag+3)=false := (hLabels _ hN (by omega) (by omega)).trans
    ((hUpdateOff _ hN (by omega)).trans h₃)
  have hYSame (i : ℕ) (hi : i<xyzSelectionWidth l) : readBit y (sel+i)=readBit x (sel+i) :=
    (hLabels _ ((hp i hi).trans hfN) (by omega) (by have := hp i hi; omega)).trans (hSame₁ i hi)
  have hAll (i : ℕ) (hi : i<xyzSelectionWidth l) (j' : ℕ) (hj' : j'<xyzSelectionWidth l)
      (hI : readBit x (sel+i)=true) (hJ : readBit x (sel+j')=true) : i=j' := by
    have hi' : i=j := by
      by_contra hn
      rw [hUnique i hi hn] at hI
      contradiction
    have hj'' : j'=j := by
      by_contra hn
      rw [hUnique j' hj' hn] at hJ
      contradiction
    exact hi'.trans hj''.symm
  have h0 : U.eval (ket x)=ket x := by
    dsimp only [U]
    rw [Cslib.Quantum.Circuit.eval_append,hBank₀]
    exact xyzFallback_disabled_of_active hs hN x hAll h₂ h₃ ⟨j,hj,hSel⟩
  have h1 : U.eval (ket x₁)=c • ket y := by
    dsimp only [U]
    rw [Cslib.Quantum.Circuit.eval_append,hBank₁,map_smul]
    have hYU (i : ℕ) (hi : i<xyzSelectionWidth l) (k : ℕ) (hk : k<xyzSelectionWidth l)
        (hI : readBit y (sel+i)=true) (hK : readBit y (sel+k)=true) : i=k :=
      hAll i hi k hk ((hYSame i hi).symm.trans hI) ((hYSame k hk).symm.trans hK)
    have hF := xyzFallback_disabled_of_active hs hN y hYU hY₂ hY₃ ⟨j,hj,(hYSame j hj).trans hSel⟩
    rw [hF]
  have hH : Cslib.Quantum.Circuit.ofPhaseCodes N [pH flag] =
      Cslib.Quantum.Circuit.ofPhaseCodes N [(false,true,f.val,[])] := rfl
  simp only [runtimeReadoutCodes,ofPhaseCodes_append,hH,ofPhaseCodes_flagHadamard]
  simpa only [U,bank,fallback,List.append_assoc] using
    flagHadamard_test_ket f U hFlag₀ hYFlag c h0 h1

/-- The basis columns of the native fair fallback. The record wire retains
which branch of the first Hadamard was taken. -/
theorem xyzReadout_fair_ket {l w sel flag N : ℕ}
    (hw : w+l≤sel) (hs : sel+xyzSelectionWidth l≤flag) (hN : flag+3<N)
    (x : Fin N → Bool) (hx : readBit x flag=false) (hz : readBit x (flag+1)=false)
    (h₂ : readBit x (flag+2)=false) (h₃ : readBit x (flag+3)=false)
    (ha : ∀ i<xyzSelectionWidth l, readBit x (sel+i)=false) :
    let f : Fin N := ⟨flag,by omega⟩
    let d : Fin N := ⟨flag+2,by omega⟩
    let r : Fin N := ⟨flag+3,hN⟩
    let y₀ := Function.update (Function.update x d true) r false
    let y₁ := Function.update (Function.update (Function.update x f true) d true) r true
    (Circuit.ofPhaseCodes N (runtimeReadoutCodes l w sel flag)).eval (ket x) =
      (1/2 : ℂ) • (ket y₀ + ket (Function.update y₀ f true) +
        (ket (Function.update y₁ f false)-ket y₁)) := by
  intro f d r y₀ y₁
  let z := Function.update x f true
  let bank := (List.range (xyzSelectionWidth l)).flatMap (branchCodes l w sel flag (flag+1))
  let fallback := fallbackCodes (xyzSelectionWidth l) sel flag
  let U := Circuit.ofPhaseCodes N bank ++ Circuit.ofPhaseCodes N fallback
  have hEq (q : ℕ) (hq : q<N) (hNe : q≠flag) : readBit z q=readBit x q := by
    rw [readBit_of_lt _ hq,readBit_of_lt _ hq]
    exact Function.update_of_ne (fun h => hNe (congrArg Fin.val h)) _ _
  have hza (i : ℕ) (hi : i<xyzSelectionWidth l) : readBit z (sel+i)=false :=
    (hEq _ (by omega) (by omega)).trans (ha i hi)
  have heN : flag+1<N := by omega
  have hfN : flag<N := by omega
  have hFlag₀ : x f=false := (readBit_of_lt x hfN).symm.trans hx
  have hFlag₁ : z f=true := Function.update_self ..
  have hF (y : Fin N → Bool) (hy : readBit y (flag+1)=false)
      (hb : ∀ i<xyzSelectionWidth l, readBit y (sel+i)=false) :
      (Circuit.ofPhaseCodes N bank).eval (ket y)=ket y :=
    xyzPauliBank_disabled hw hs (by omega) heN y
      ((readBit_of_lt _ heN).symm.trans hy) (fun i hi => by simp [hb i hi,Bool.and_false])
  have h0 : U.eval (ket x)=ket y₀ := by
    dsimp only [U]
    rw [Circuit.eval_append,hF x hz ha,xyzFallback_empty_ket hs hN x ha h₂ h₃,hx]
  have h1 : U.eval (ket z)=(1 : ℂ) • ket y₁ := by
    dsimp only [U]
    rw [Circuit.eval_append,hF z ((hEq _ heN (by omega)).trans hz) hza,
      xyzFallback_empty_ket hs hN z hza ((hEq _ (by omega) (by omega)).trans h₂)
        ((hEq _ hN (by omega)).trans h₃)]
    rw [readBit_of_lt z hfN,hFlag₁,one_smul]
  have hY₀ : y₀ f=false := by
    dsimp only [y₀]
    rw [Function.update_of_ne (show f≠r from (Fin.ne_of_lt (by change flag<flag+3; omega))),
      Function.update_of_ne (show f≠d from Fin.ne_of_lt (by change flag<flag+2; omega))]
    exact hFlag₀
  have hY₁ : y₁ f=true := by
    dsimp only [y₁]
    rw [Function.update_of_ne (show f≠r from (Fin.ne_of_lt (by change flag<flag+3; omega))),
      Function.update_of_ne (show f≠d from Fin.ne_of_lt (by change flag<flag+2; omega))]
    exact hFlag₁
  have hH : Circuit.ofPhaseCodes N [pH flag] =
      Circuit.ofPhaseCodes N [(false,true,f.val,[])] := rfl
  simp only [runtimeReadoutCodes,ofPhaseCodes_append,hH,ofPhaseCodes_flagHadamard]
  simpa only [U,bank,fallback,List.append_assoc,one_smul] using
    flagHadamard_readout_ket f U hFlag₀ hY₀ hY₁ 1 h0 h1

private theorem selectorCode_targets_after_input (arity : ℕ) (s : BooleanCode) :
    ∀ g∈samplerClassicalCodes arity s, arity≤g.2.1 := by
  intro g hg
  rw [samplerClassicalCodes] at hg
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨entry,_,hEntry⟩ := List.mem_flatMap.mp hg
    have hT : g.2.1=arity+entry.2 := by
      obtain ⟨⟨op,args⟩,j⟩ := entry
      cases op <;> simp only [gateCodes] at hEntry <;> (try split_ifs at hEntry) <;>
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at hEntry <;>
        (obtain rfl | rfl | rfl := hEntry) <;> rfl
    omega
  · obtain ⟨entry,_,rfl⟩ := List.mem_map.mp hg
    change arity≤samplerOutputStart arity s+entry.2
    unfold samplerOutputStart samplerZero
    omega

private theorem slotPauliCodes_target_mem (axis en t : ℕ) :
    ∀ g∈slotPauliCodes axis en t, g.2.2.1=en ∨ g.2.2.1=t := by
  unfold slotPauliCodes
  split_ifs <;> exact phaseControlledPauli_target_mem _

private theorem branchCodes_target_range {l w sel flag en j : ℕ} :
    ∀ g∈branchCodes l w sel flag en j, g.2.2.1=en ∨ (w≤g.2.2.1 ∧ g.2.2.1<w+l) := by
  let slot := j/2
  let bond := decide (slot<3*l)
  let address := if bond then slot else slot-3*l
  let site := address/3
  let choose := pX en [flag,sel+j]
  change ∀ g∈(if decide (site<l) && (!bond || decide (site+1<l)) then
    [choose] ++ (if j%2=0 then [] else [(true,false,en,[]),(true,false,en,[])]) ++
      slotPauliCodes address en (w+site) ++ (if bond then slotPauliCodes address en (w+site+1) else []) ++
      [choose] else []), _
  by_cases h : (decide (site<l) && (!bond || decide (site+1<l)))=true
  · rw [ite_eq_left h]
    have hSite := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    have hC : ∀ g∈[choose], g.2.2.1=en ∨ (w≤g.2.2.1 ∧ g.2.2.1<w+l) := by
      intro g hg
      obtain rfl := List.mem_singleton.mp hg
      exact Or.inl rfl
    apply allAppend _ hC
    apply allAppend
    · apply allAppend
      · apply allAppend hC
        by_cases hj : j%2=0
        · simp [hj]
        · simp only [hj,if_false,List.mem_cons,List.mem_nil_iff,or_false,or_self]
          intro g hg
          subst g
          exact Or.inl rfl
      · intro g hg
        rcases slotPauliCodes_target_mem address en (w+site) g hg with hh | hh
        · exact Or.inl hh
        · exact Or.inr ⟨by omega,by omega⟩
    · by_cases hb : bond=true
      · rw [ite_eq_left hb]
        have hSecond : site+1<l := by
          have hr := (Bool.and_eq_true_iff.mp h).2
          rw [hb] at hr
          simpa using hr
        intro g hg
        rcases slotPauliCodes_target_mem address en (w+site+1) g hg with hh | hh
        · exact Or.inl hh
        · exact Or.inr ⟨by omega,by omega⟩
      · rw [ite_eq_right hb]
        simp
  · rw [ite_eq_right h]
    simp

private def runtimePostCoinCodes (l : ℕ) (s : BooleanCode) (i : ℕ) : List PhaseGateCode :=
  let base := roundBase l s i
  let flag := roundFlag l s i
  let select := base+samplerOutputStart (xyzSelectorWidth l) s
  shiftClassical base (samplerClassicalCodes (xyzSelectorWidth l) s) ++
    runtimeReadoutCodes l (l+i*l) select flag

private theorem runtimePostCoinCodes_preserves_coins {l : ℕ} {s : BooleanCode} {i : ℕ}
    (hi : i<openXYZRoundsForLength l) :
    ∀ g∈runtimePostCoinCodes l s i, g.2.2.1<roundBase l s i+l ∨
      roundBase l s i+xyzSelectorWidth l≤g.2.2.1 := by
  let b := roundBase l s i
  let f := roundFlag l s i
  have hFlag : b+xyzSelectorWidth l≤f := by
    unfold b f roundFlag samplerWidth samplerOutputStart samplerZero
    omega
  have hWitness : l+i*l+l≤b := by
    have hProd := Nat.mul_le_mul_right l (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at hProd
    unfold b roundBase xyzWitnessWidth
    omega
  intro g hg
  simp only [runtimePostCoinCodes,runtimeReadoutCodes,← List.append_assoc,List.mem_append,List.mem_singleton] at hg
  rcases hg with (((hg | rfl) | hg) | hg) | rfl
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hg
    have hq' := selectorCode_targets_after_input _ _ q hq
    exact Or.inr (by change b+xyzSelectorWidth l≤q.2.1+b; omega)
  · exact Or.inr hFlag
  · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hg
    rcases branchCodes_target_range g hj with hh | ⟨_,hh⟩
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  · simp only [fallbackCodes,List.mem_append,List.mem_singleton,List.mem_map] at hg
    rcases hg with (rfl | ⟨j,_,rfl⟩) | rfl
    all_goals exact Or.inr (hFlag.trans (Nat.le_add_right _ _))
  · exact Or.inr hFlag

/-- The measured outcomes of a native trial are the uniform average over
selector seeds, including on an arbitrary entangled witness. -/
theorem xyzTrial_probability_as_coin_average {l N : ℕ} {s : BooleanCode} {i : ℕ}
    (hs : s.2.length=xyzSelectionWidth l) (hi : i<openXYZRoundsForLength l)
    (hN : roundFlag l s i+4≤N) (v : Qubits N)
    (hBlank : ∀ y, v.ofLp y≠0 → ∀ j, roundBase l s i+l≤j → readBit y j=false)
    (S : Finset (Fin N → Bool)) :
    let b := roundBase l s i
    let p := xyzSelectorBits l+l
    let v' := (Cslib.Quantum.Circuit.ofCodes N (copyWireCodes b l id)).eval v
    ∀ hCoins : b+l+p≤N,
    measureProb ((Cslib.Quantum.Circuit.ofPhaseCodes N (runtimeTrialCodes l s i)).eval v) S =
      ∑ r : Fin p → Bool, ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^p‖^2 *
        measureProb ((Cslib.Quantum.Circuit.ofPhaseCodes N (runtimePostCoinCodes l s i)).eval
          (coinInsert (blockEmb (b+l) hCoins) r v')) S := by
  intro b p v' hCoins
  have hb : l≤b := by dsimp [b,roundBase]; omega
  have hD : duplicateInput l b=(copyWireCodes b l id).map asPhase := by
    simp [duplicateInput,copyWireCodes,asPhase,pX]
  have hHC : shiftClassical 0 (hadamardCodes (b+l) p) =
      (hadamardCodes (b+l) p).map asPhase := by simp [shiftClassical]
  have hSplit : runtimeTrialCodes l s i = duplicateInput l b ++
      (shiftClassical 0 (hadamardCodes (b+l) p) ++ runtimePostCoinCodes l s i) := by
    simp [runtimeTrialCodes,runtimePostCoinCodes,runtimeReadoutCodes,b,p,List.append_assoc]
  have hC : IsClassical N (copyWireCodes b l id) := by
    apply copyWireCodes_classical (by omega)
    intro k hk
    exact hk.trans_le hb
  have hv : supportedOnBits (fun j : Fin N => b+l≤j.val) (fun _ => false) v := by
    intro y hy j hj
    exact (readBit_fin y j).symm.trans (hBlank y hy j.val hj)
  have hCopies := protected_phaseCodes ((copyWireCodes b l id).map asPhase)
    (fun g hg => by
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hg
      refine ⟨(hC q hq).2,?_⟩
      intro j hj
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hq
      have hk' := List.mem_range.mp hk
      change j.val≠b+k
      omega) v hv
  have hv' : supportedOnBits (fun j : Fin N => b+l≤j.val) (fun _ => false) v' := by
    unfold asPhase at hCopies
    simpa only [Cslib.Quantum.Circuit.ofPhaseCodes_map,v'] using hCopies
  have hX : ∀ y, v'.ofLp y≠0 → ∀ j : Fin p, y (blockEmb (b+l) hCoins j)=false := by
    intro y hy j
    apply hv' y hy
    rw [blockEmb_apply_val]
    omega
  have hTargets (g : PhaseGateCode) (hg : g∈runtimePostCoinCodes l s i) :
      g.WellFormed N ∧ ∀ j : Fin p, (blockEmb (b+l) hCoins j).val≠g.2.2.1 := by
    have hg' : g∈runtimeTrialCodes l s i := by
      rw [hSplit]
      exact List.mem_append_right _ (List.mem_append_right _ hg)
    refine ⟨runtimeTrialCodes_wellFormed_under hs hi hN g hg',?_⟩
    intro j
    rw [blockEmb_apply_val]
    have hj := j.isLt
    have ht := runtimePostCoinCodes_preserves_coins hi g hg
    change j.val<p at hj
    change g.2.2.1<b+l ∨ b+xyzSelectorWidth l≤g.2.2.1 at ht
    dsimp only [p] at hj
    unfold xyzSelectorWidth at ht
    omega
  rw [hSplit,ofPhaseCodes_append,Cslib.Quantum.Circuit.eval_append,hD,hHC]
  unfold asPhase
  rw [Cslib.Quantum.Circuit.ofPhaseCodes_map,ofPhaseCodes_append,Cslib.Quantum.Circuit.ofPhaseCodes_map]
  exact measureProb_phaseCodes_after_coins_state hCoins v' hX _ hTargets S

private def trialScratchWidth (l : ℕ) (s : BooleanCode) : ℕ :=
  samplerWidth (xyzSelectorWidth l) s+4

private def trialLocalWidth (l : ℕ) (s : BooleanCode) : ℕ := l+trialScratchWidth l s

/-- Locally the witness comes first, followed by the copied input, coins,
selector data and readout. Globally all witness wires precede the scratch. -/
private def xyzRoundWire (l : ℕ) (s : BooleanCode) (i t : ℕ) : ℕ :=
  if t<l then l+i*l+t else roundBase l s i+(t-l)

private theorem roundWire_lo {l : ℕ} (s : BooleanCode) (i : ℕ) {t : ℕ} (ht : t<l) :
    xyzRoundWire l s i t=l+i*l+t := if_pos ht

private theorem roundWire_hi_add (l : ℕ) (s : BooleanCode) (i t : ℕ) :
    xyzRoundWire l s i (l+t)=roundBase l s i+t := by
  simp [xyzRoundWire]

private theorem roundWire_hi {l : ℕ} (s : BooleanCode) (i : ℕ) {t : ℕ} (ht : l≤t) :
    xyzRoundWire l s i t=roundBase l s i+(t-l) := if_neg (Nat.not_lt.mpr ht)

private theorem trialBlockIndex_eq {d i j p q : ℕ} (hp : p<d) (hq : q<d)
    (he : i*d+p=j*d+q) : i=j := by
  rcases Nat.lt_trichotomy i j with hh|hh|hh
  · have hh' := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hh)
    rw [Nat.succ_mul] at hh'
    omega
  · exact hh
  · have hh' := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hh)
    rw [Nat.succ_mul] at hh'
    omega

private theorem trialWire_witness_lt {l i t : ℕ} {s : BooleanCode}
    (hi : i<openXYZRoundsForLength l) (ht : t<l) :
    xyzRoundWire l s i t<l+xyzWitnessWidth l := by
  rw [roundWire_lo s i ht]
  have h := Nat.mul_le_mul_right l (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at h
  unfold xyzWitnessWidth
  omega

private theorem trialWire_lt_phaseWidth {l i t : ℕ} {s k : BooleanCode}
    (hi : i<openXYZRoundsForLength l) (ht : t<trialLocalWidth l s) :
    xyzRoundWire l s i t<xyzPhaseWidth l s k := by
  by_cases h : t<l
  · have hh := trialWire_witness_lt (s := s) hi h
    exact hh.trans_le (by unfold xyzPhaseWidth roundBase; omega)
  · rw [roundWire_hi s i (Nat.le_of_not_gt h)]
    have hh := roundBase_mono l s (Nat.succ_le_of_lt hi)
    rw [roundBase_succ] at hh
    unfold roundFlag at hh
    unfold trialLocalWidth trialScratchWidth at ht
    unfold xyzPhaseWidth
    omega

private theorem trialWire_injective {l i j t u : ℕ} {s : BooleanCode}
    (hi : i<openXYZRoundsForLength l) (hj : j<openXYZRoundsForLength l)
    (ht : t<trialLocalWidth l s) (hu : u<trialLocalWidth l s)
    (he : xyzRoundWire l s i t=xyzRoundWire l s j u) : i=j ∧ t=u := by
  by_cases hT : t<l <;> by_cases hU : u<l
  · rw [roundWire_lo s i hT,roundWire_lo s j hU] at he
    have hI := trialBlockIndex_eq hT hU (by omega : i*l+t=j*l+u)
    subst j
    exact ⟨rfl,by omega⟩
  · have hh := trialWire_witness_lt (s := s) hi hT
    rw [he,roundWire_hi s j (Nat.le_of_not_gt hU),roundBase] at hh
    omega
  · have hh := trialWire_witness_lt (s := s) hj hU
    rw [← he,roundWire_hi s i (Nat.le_of_not_gt hT),roundBase] at hh
    omega
  · rw [roundWire_hi s i (Nat.le_of_not_gt hT),roundWire_hi s j (Nat.le_of_not_gt hU)] at he
    have ht' : t-l<trialScratchWidth l s := by unfold trialLocalWidth at ht; omega
    have hu' : u-l<trialScratchWidth l s := by unfold trialLocalWidth at hu; omega
    have he' : i*trialScratchWidth l s+(t-l)=j*trialScratchWidth l s+(u-l) := by
      unfold trialScratchWidth roundBase at *
      omega
    have hI := trialBlockIndex_eq ht' hu' he'
    subst j
    exact ⟨rfl,by omega⟩

private def xyzTrialLayout (l : ℕ) (s k : BooleanCode) :
    Fin (openXYZRoundsForLength l) × Fin (trialLocalWidth l s) ↪ Fin (xyzPhaseWidth l s k) :=
  ⟨fun (i,t) => ⟨xyzRoundWire l s i.val t.val,trialWire_lt_phaseWidth i.isLt t.isLt⟩,by
    rintro ⟨i,t⟩ ⟨j,u⟩ h
    obtain ⟨hI,hT⟩ := trialWire_injective i.isLt j.isLt t.isLt u.isLt (congrArg Fin.val h)
    exact Prod.ext (Fin.ext hI) (Fin.ext hT)⟩

private theorem slotPauliCodes_relabel (ρ : ℕ → ℕ) (j en target : ℕ) :
    (slotPauliCodes j en target).map (PhaseGateCode.relabel ρ) =
      slotPauliCodes j (ρ en) (ρ target) := by
  unfold slotPauliCodes
  split_ifs <;> exact phaseControlledPauli_relabel ..

private theorem branchCodes_relabel (ρ : ℕ → ℕ) {l w sel flag en j : ℕ}
    (hData : ∀ t<l, ρ t=w+t) (hLabel : ρ (sel+j)=ρ sel+j) :
    (branchCodes l 0 sel flag en j).map (PhaseGateCode.relabel ρ) =
      branchCodes l w (ρ sel) (ρ flag) (ρ en) j := by
  let slot := j/2
  let bond := decide (slot<3*l)
  let address := if bond then slot else slot-3*l
  let site := address/3
  let guard := decide (site<l) && (!bond || decide (site+1<l))
  change (if guard then
    [pX en [flag,sel+j]] ++ (if j%2=0 then [] else [(true,false,en,[]),(true,false,en,[])]) ++
      slotPauliCodes address en (0+site) ++ (if bond then slotPauliCodes address en (0+site+1) else []) ++
      [pX en [flag,sel+j]] else []).map _ =
    if guard then
    [pX (ρ en) [ρ flag,ρ sel+j]] ++ (if j%2=0 then [] else [(true,false,ρ en,[]),(true,false,ρ en,[])]) ++
      slotPauliCodes address (ρ en) (w+site) ++
      (if bond then slotPauliCodes address (ρ en) (w+site+1) else []) ++
      [pX (ρ en) [ρ flag,ρ sel+j]] else []
  by_cases hG : guard=true
  · have hSite := of_decide_eq_true (Bool.and_eq_true_iff.mp hG).1
    have hNext (hb : bond=true) : site+1<l := by
      have hh := (Bool.and_eq_true_iff.mp hG).2
      rw [hb] at hh
      simpa using hh
    by_cases hB : bond=true <;> by_cases hJ : j%2=0 <;>
      simp [hG,hB,hJ,slotPauliCodes_relabel,hData site hSite,
        pX,PhaseGateCode.relabel,hLabel]
    all_goals rw [hData (site+1) (hNext hB),Nat.add_assoc]
  · simp [hG]

private theorem xyzRoundWire_add_of_le {l : ℕ} (s : BooleanCode) (i : ℕ) {q : ℕ}
    (hq : l≤q) (j : ℕ) :
    xyzRoundWire l s i (q+j)=xyzRoundWire l s i q+j := by
  rw [roundWire_hi s i (by omega : l≤q+j),roundWire_hi s i hq]
  omega

private theorem selectorBlock_relabel (l : ℕ) (s : BooleanCode) (i : ℕ) (gs : List GateCode) :
    (shiftClassical l gs).map (PhaseGateCode.relabel (xyzRoundWire l s i)) =
      shiftClassical (roundBase l s i) gs := by
  simp only [shiftClassical,List.map_map]
  apply List.map_congr_left
  rintro ⟨kind,t,cs⟩ _
  simp [Function.comp_def,asPhase,GateCode.shift,PhaseGateCode.relabel,List.map_map,
    Nat.add_comm _ l,roundWire_hi_add,Nat.add_comm _ (roundBase l s i)]

private theorem hadamardBlock_relabel (l : ℕ) (s : BooleanCode) (i p : ℕ) :
    (shiftClassical 0 (hadamardCodes (l+l) p)).map
      (PhaseGateCode.relabel (xyzRoundWire l s i)) =
      shiftClassical 0 (hadamardCodes (roundBase l s i+l) p) := by
  simp only [shiftClassical,GateCode.shift_zero,hadamardCodes,List.map_map]
  apply List.map_congr_left
  intro j _
  simp [Function.comp_def,asPhase,PhaseGateCode.relabel,Nat.add_assoc,roundWire_hi_add]

private theorem fallbackBlock_relabel {l : ℕ} (s : BooleanCode) (i : ℕ)
    {sel flag count : ℕ} (hsel : l≤sel) (hf : l≤flag) :
    (fallbackCodes count sel flag).map (PhaseGateCode.relabel (xyzRoundWire l s i)) =
      fallbackCodes count (xyzRoundWire l s i sel) (xyzRoundWire l s i flag) := by
  simp [fallbackCodes,List.map_map,Function.comp_def,PhaseGateCode.relabel,pX,
    xyzRoundWire_add_of_le s i hsel,xyzRoundWire_add_of_le s i hf]

private theorem runtimeBody_relabel (l : ℕ) (s : BooleanCode) (i : ℕ) :
    (runtimeBodyCodes l s 0 l).map (PhaseGateCode.relabel (xyzRoundWire l s i)) =
      runtimeBodyCodes l s (l+i*l) (roundBase l s i) := by
  let select := l+samplerOutputStart (xyzSelectorWidth l) s
  let flag := l+samplerWidth (xyzSelectorWidth l) s
  let ρ := xyzRoundWire l s i
  have hsel : l≤select := Nat.le_add_right _ _
  have hf : l≤flag := Nat.le_add_right _ _
  have hSelect : ρ select=roundBase l s i+samplerOutputStart (xyzSelectorWidth l) s :=
    roundWire_hi_add .. 
  have hFlag : ρ flag=roundBase l s i+samplerWidth (xyzSelectorWidth l) s :=
    roundWire_hi_add ..
  have hEn : ρ (flag+1)=roundBase l s i+samplerWidth (xyzSelectorWidth l) s+1 :=
    (xyzRoundWire_add_of_le s i hf 1).trans (congrArg (·+1) hFlag)
  have hBank :
      ((List.range (xyzSelectionWidth l)).flatMap (branchCodes l 0 select flag (flag+1))).map
          (PhaseGateCode.relabel ρ) =
        (List.range (xyzSelectionWidth l)).flatMap
          (branchCodes l (l+i*l) (ρ select) (ρ flag) (ρ (flag+1))) := by
    rw [List.map_flatMap]
    apply List.flatMap_congr
    intro j _
    exact branchCodes_relabel ρ (fun t ht => roundWire_lo s i ht) (xyzRoundWire_add_of_le s i hsel j)
  change (shiftClassical 0 (hadamardCodes (l+l) (xyzSelectorBits l+l)) ++
    shiftClassical l (samplerClassicalCodes (xyzSelectorWidth l) s) ++ [pH flag] ++
    (List.range (xyzSelectionWidth l)).flatMap (branchCodes l 0 select flag (flag+1)) ++
    fallbackCodes (xyzSelectionWidth l) select flag ++ [pH flag]).map
      (PhaseGateCode.relabel ρ) = _
  rw [List.map_append,List.map_append,List.map_append,List.map_append,List.map_append,
    show ρ = xyzRoundWire l s i from rfl,hadamardBlock_relabel,selectorBlock_relabel]
  rw [hBank,fallbackBlock_relabel s i hsel hf]
  change _ ++ _ ++ [pH (ρ flag)] ++ _ ++ _ ++ [pH (ρ flag)] = _
  rw [hSelect,hFlag,hEn]
  have hS' : xyzRoundWire l s i select=roundBase l s i+samplerOutputStart (xyzSelectorWidth l) s := hSelect
  have hF' : xyzRoundWire l s i flag=roundBase l s i+samplerWidth (xyzSelectorWidth l) s := hFlag
  rw [hS',hF']
  rfl

private def fixedTrialCodes (x : List Bool) (s : BooleanCode) (w b : ℕ) : List PhaseGateCode :=
  (fixedInputCopies x b).map asPhase ++ runtimeBodyCodes x.length s w b

private noncomputable def xyzLocalTrial (x : List Bool) (s : BooleanCode) : Circuit (trialLocalWidth x.length s) :=
  Circuit.ofPhaseCodes _ (fixedTrialCodes x s 0 x.length)

private theorem fixedTrial_relabel (x : List Bool) (s : BooleanCode) (i : ℕ) :
    (fixedTrialCodes x s 0 x.length).map (PhaseGateCode.relabel (xyzRoundWire x.length s i)) =
      fixedTrialCodes x s (x.length+i*x.length) (roundBase x.length s i) := by
  simp only [fixedTrialCodes,List.map_append,runtimeBody_relabel]
  congr 1
  simp [fixedInputCopies,List.map_map,Function.comp_def,asPhase,PhaseGateCode.relabel,roundWire_hi_add]

private theorem xyzLocalTrial_wellFormed (x : List Bool) (s : BooleanCode)
    (hs : s.2.length=xyzSelectionWidth x.length) :
    ∀ g∈fixedTrialCodes x s 0 x.length, g.WellFormed (trialLocalWidth x.length s) := by
  apply allAppend
  · intro g hg
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hg
    exact (fixedInputCopies_classical (by
      unfold trialLocalWidth trialScratchWidth samplerWidth samplerOutputStart samplerZero xyzSelectorWidth
      omega) q hq).2
  · exact runtimeBodyCodes_wellFormed hs (by omega) (by simp [trialLocalWidth,trialScratchWidth,Nat.add_assoc])

private theorem eval_runtimeTrial_eq_mapped (x : List Bool) (s k : BooleanCode)
    (hs : s.2.length=xyzSelectionWidth x.length) (i : Fin (openXYZRoundsForLength x.length))
    (v : Qubits (xyzPhaseWidth x.length s k))
    (hv : ∀ y, v.ofLp y≠0 → ∀ j<x.length, readBit y j=x.getD j false) :
    (Circuit.ofPhaseCodes _ (runtimeTrialCodes x.length s i.val)).eval v =
      (Circuit.mapWires (trialBlock (xyzTrialLayout x.length s k) i) (xyzLocalTrial x s)).eval v := by
  let l := x.length
  let b := roundBase l s i.val
  have hb : l≤b := by unfold b roundBase; omega
  have hN : b+l≤xyzPhaseWidth l s k := by
    have hh := roundBase_mono l s (Nat.succ_le_of_lt i.isLt)
    rw [roundBase_succ] at hh
    have hb' : b+l≤roundFlag l s i.val := by
      unfold b roundFlag samplerWidth samplerOutputStart samplerZero xyzSelectorWidth
      omega
    exact hb'.trans ((Nat.le_add_right _ _).trans (hh.trans (Nat.le_add_right _ _)))
  have hMaps := Circuit.ofPhaseCodes_map_relabel
    (trialBlock (xyzTrialLayout l s k) i) (xyzRoundWire l s i.val) (fun _ => rfl)
    (xyzLocalTrial_wellFormed x s hs)
  rw [fixedTrial_relabel] at hMaps
  change _ = (Circuit.mapWires _ (Circuit.ofPhaseCodes _ (fixedTrialCodes x s 0 l))).eval v
  rw [← hMaps,runtimeTrialCodes_eq_body,fixedTrialCodes,ofPhaseCodes_append,ofPhaseCodes_append,
    Circuit.eval_append,Circuit.eval_append]
  have hDup : duplicateInput l b=(copyWireCodes b l id).map asPhase := by
    simp [duplicateInput,copyWireCodes,pX,asPhase]
  change (Circuit.ofPhaseCodes _ (runtimeBodyCodes l s (l+i.val*l) b)).eval
      ((Circuit.ofPhaseCodes _ (duplicateInput l b)).eval v) = _
  rw [hDup]
  unfold asPhase
  rw [Circuit.ofPhaseCodes_map,Circuit.ofPhaseCodes_map,eval_copyWireCodes_of_fixedInput hb hN v hv]

private theorem trialRange_eq_ofFn (m : ℕ) : List.range m=List.ofFn (fun i : Fin m => i.val) := by
  apply List.ext_getElem (by simp)
  intro i hi h'i
  simp [List.getElem_ofFn,List.getElem_range]

/-- On the fixed computational input, the trial portion of the assembled
verifier is the independent local circuits on their physical register blocks. -/
theorem xyzTrials_eval_eq_parallel (x : List Bool) (s k : BooleanCode)
    (hs : s.2.length=xyzSelectionWidth x.length)
    (v : Qubits (xyzPhaseWidth x.length s k))
    (hv : ∀ y, v.ofLp y≠0 → ∀ j<x.length, readBit y j=x.getD j false) :
    (Circuit.ofPhaseCodes _ ((List.range (openXYZRoundsForLength x.length)).flatMap
      (runtimeTrialCodes x.length s))).eval v =
    (trialBlockCircuit (xyzTrialLayout x.length s k) (xyzLocalTrial x s)).eval v := by
  let l := x.length
  let m := openXYZRoundsForLength l
  let W := xyzPhaseWidth l s k
  let E := xyzTrialLayout l s k
  let C := xyzLocalTrial x s
  let G (i : Fin m) := runtimeTrialCodes l s i.val
  let B (i : Fin m) := Circuit.mapWires (trialBlock E i) C
  have hRun (js : List (Fin m)) (v : Qubits W)
      (hv : ∀ y, v.ofLp y≠0 → ∀ j<l, readBit y j=x.getD j false) :
      (Circuit.ofPhaseCodes W (js.flatMap G)).eval v=Circuit.eval (js.flatMap B : Circuit W) v := by
    induction js generalizing v with
    | nil => rfl
    | cons i js ih =>
      rw [List.flatMap_cons,List.flatMap_cons,ofPhaseCodes_append,Circuit.eval_append,Circuit.eval_append]
      have hStep := eval_runtimeTrial_eq_mapped x s k hs i v hv
      change _=Circuit.eval (js.flatMap B : Circuit W) ((B i).eval v)
      rw [← hStep]
      apply ih
      let input := inputState W x
      let mask (j : Fin W) := j.val<l
      have hPres (g : PhaseGateCode) (hg : g∈G i) :
          g.WellFormed W ∧ ∀ j : Fin W, mask j → j.val≠g.2.2.1 := by
        refine ⟨runtimeTrialCodes_wellFormed hs i.isLt g hg,?_⟩
        intro j hj
        have hLT : j.val<l := hj
        have hGE := runtimeTrialCodes_targets_ge l s i.val g hg
        omega
      have hV : supportedOnBits mask input v := by
        intro y hy j hj
        exact (readBit_fin y j).symm.trans (hv y hy j.val hj)
      have hP := protected_phaseCodes (G i) hPres v hV
      intro y hy j hj
      have hj' : j<W := hj.trans_le (by unfold W xyzPhaseWidth roundBase; omega)
      exact (readBit_of_lt y hj').trans (hP y hy ⟨j,hj'⟩ hj)
  change (Circuit.ofPhaseCodes W ((List.range m).flatMap (runtimeTrialCodes l s))).eval v =
    (trialBlockCircuit E C).eval v
  rw [trialRange_eq_ofFn]
  unfold trialBlockCircuit
  have hLeft : (List.ofFn (fun i : Fin m => i.val)).flatMap (runtimeTrialCodes l s) =
      (List.ofFn (fun i : Fin m => i)).flatMap G := by
    have hh := List.flatMap_map (fun i : Fin m => i.val) (runtimeTrialCodes l s)
      (List.ofFn (fun i : Fin m => i))
    rw [List.map_ofFn] at hh
    exact hh
  have hRight : List.ofFn (trialBlock E)=
      (List.ofFn (fun i : Fin m => i)).map (trialBlock E) := by rw [List.map_ofFn]; rfl
  rw [hLeft]
  change _=Circuit.eval (((List.ofFn (trialBlock E)).flatMap (Circuit.mapWires · C)) : Circuit W) v
  rw [hRight,List.flatMap_map]
  exact hRun _ v hv

private theorem phaseTarget_lt_of_wellFormed {N : ℕ} {g : PhaseGateCode}
    (h : g.WellFormed N) : g.2.2.1<N := by
  obtain ⟨p,kind,t,cs⟩ := g
  cases p <;> cases kind <;> simp only [PhaseGateCode.WellFormed,GateCode.WellFormed] at h
  · exact h.2.2 t (by simp)
  · exact h.1
  · exact h.2.2 t (by simp)
  · exact h.2.2 t (by simp)

set_option backward.isDefEq.respectTransparency false in
/-- The probability of the assembled verifier is the probability that the
trial flags meet the exact threshold decoded from the original input. -/
theorem openXYZPhaseVerifier_probability_as_count {x : OpenXYZInput} {n : ℕ}
    {H : RationalXYZChain n} {a b : ℚ} (h : OpenXYZValid x H a b) :
    let l := (encOpenXYZBits x).length
    let m := openXYZRoundsForLength l
    let s := (selectorCircuit l).code
    let W := openXYZPhaseVerifier.width l
    let T := dyadicVerifierThreshold m (xyzSlotNormalization l) a b
    ∀ v : Qubits (openXYZPhaseVerifier.witnessLength l),
      openXYZPhaseVerifier.acceptProb (encOpenXYZBits x) v =
        let initial := embedState (blockEmb l (openXYZPhaseVerifier.add_witnessLength_le l))
          (inputState W (encOpenXYZBits x)) v
        let trials := (List.range m).flatMap (runtimeTrialCodes l s)
        measureProb ((Cslib.Quantum.Circuit.ofPhaseCodes W trials).eval initial)
          (Finset.univ.filter fun y =>
            T≤(List.ofFn fun i : Fin m => readBit y (roundFlag l s i.val)).count true) := by
  intro l m s W T v
  let k := (counterCircuit l).code
  let base := roundBase l s m
  let trials := (List.range m).flatMap (runtimeTrialCodes l s)
  let e := blockEmb l (openXYZPhaseVerifier.add_witnessLength_le l)
  let input := inputState W (encOpenXYZBits x)
  let initial := embedState e input v
  let mask : Fin W → Prop := fun j => j.val<l ∨ base≤j.val
  have hb : l+xyzWitnessWidth l≤base := Nat.le_add_right _ _
  have hb' : l≤base := by omega
  have hs : s.2.length=xyzSelectionWidth l := by simp [s,Cslib.Circuits.Circuit.code]
  have hTargets (g : PhaseGateCode) (hg : g∈trials) :
      g.WellFormed W ∧ ∀ j, mask j → j.val≠g.2.2.1 := by
    obtain ⟨i,hi,hg⟩ := List.mem_flatMap.mp hg
    have hi' := List.mem_range.mp hi
    have hNext : roundFlag l s i+4≤base := by
      rw [← roundBase_succ l s i]
      exact roundBase_mono l s (Nat.succ_le_of_lt hi')
    have hLT := phaseTarget_lt_of_wellFormed (runtimeTrialCodes_wellFormed_under hs hi' hNext g hg)
    have hGE := runtimeTrialCodes_targets_ge l s i g hg
    refine ⟨runtimeTrialCodes_wellFormed hs hi' g hg,?_⟩
    intro j hj
    rcases hj with hj | hj <;> omega
  have hInitial : supportedOnBits mask input initial := by
    intro y hy j hj
    have hAgree : AgreeOff e y input := by
      by_contra hn
      exact hy (by simp [initial,embedState_apply,hn])
    apply hAgree
    intro i he
    have hei : l+i.val=j.val := by
      have hh := congrArg Fin.val he
      change i.val+l=j.val at hh
      omega
    have hlt : i.val<xyzWitnessWidth l := i.isLt
    rcases hj with hj | hj <;> omega
  have hSupport := protected_phaseCodes trials hTargets initial hInitial
  change measureProb ((Cslib.Quantum.Circuit.ofPhaseCodes W
    (trials++runtimeCounterCodes l s k)).eval initial) (accepting W) = _
  rw [ofPhaseCodes_append,Cslib.Quantum.Circuit.eval_append]
  apply xyzCounter_probability h s
  intro y hy
  change (∀ i<l, readBit y i=(encOpenXYZBits x).getD i false) ∧
    ∀ j, base≤j → readBit y j=false
  constructor
  · intro j hj
    have hj' : j<W := hj.trans_le (openXYZPhaseVerifier.le_width l)
    rw [readBit_of_lt _ hj',hSupport y hy ⟨j,hj'⟩ (Or.inl hj)]
    rfl
  · intro j hj
    by_cases hj' : j<W
    · rw [readBit_of_lt _ hj',hSupport y hy ⟨j,hj'⟩ (Or.inr hj)]
      change (encOpenXYZBits x).getD j false=false
      exact List.getD_eq_default _ false (hb'.trans hj)
    · exact readBit_of_le y (Nat.le_of_not_gt hj')

private theorem measureProb_eq_rayleigh_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℂ ι) (S : Finset ι) :
    measureProb v S = rayleigh (Matrix.diagonal
      (fun j => (((if j∈S then 1 else 0) : ℝ) : ℂ))) v.ofLp := by
  classical
  rw [rayleigh_diagonal_real,measureProb]
  have hS : Finset.univ.filter (fun j => j∈S)=S := by ext j; simp
  calc
    _ = ∑ j : ι, if j∈S then ‖v.ofLp j‖^2 else 0 := by
      rw [← Finset.sum_filter,hS]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j∈S <;> simp [hj,Complex.sq_norm]

private theorem qubitLinearMap_mulVec {m N : ℕ} (U : Qubits m →ₗ[ℂ] Qubits N)
    (v : Qubits m) :
    (U v).ofLp =
      (let A : Matrix (Fin N → Bool) (Fin m → Bool) ℂ := fun y x => (U (ket x)).ofLp y
       A.mulVec v.ofLp) := by
  funext y
  conv_lhs => rw [← sum_smul_ket v]
  rw [map_sum,WithLp.ofLp_sum,Finset.sum_apply]
  change (∑ j : Fin m → Bool, (U (v.ofLp j • ket j)).ofLp y) =
    ∑ j : Fin m → Bool, (U (ket j)).ofLp y*v.ofLp j
  apply Finset.sum_congr rfl
  intro j _
  simp [mul_comm]

/-- Linear map that runs the assembled trial stage on the prepared original
input and witness. -/
noncomputable def openXYZPhaseTrialMap (x : OpenXYZInput) :
    Qubits (openXYZPhaseVerifier.witnessLength (encOpenXYZBits x).length) →ₗ[ℂ]
      Qubits (openXYZPhaseVerifier.width (encOpenXYZBits x).length) :=
  let word := encOpenXYZBits x
  let l := word.length
  let W := openXYZPhaseVerifier.width l
  let s := (selectorCircuit l).code
  let e := blockEmb l (openXYZPhaseVerifier.add_witnessLength_le l)
  let trials := (List.range (openXYZRoundsForLength l)).flatMap (runtimeTrialCodes l s)
  ((Cslib.Quantum.Circuit.ofPhaseCodes W trials).eval.toLinearMap).comp
    (embedState e (inputState W word)).toLinearMap

/-- Acceptance effect of the assembled native phase program on the
length-indexed, possibly entangled witness. -/
noncomputable def openXYZPhaseWitnessEffect (x : OpenXYZInput) (a b : ℚ) :
    Matrix (Fin (openXYZPhaseVerifier.witnessLength (encOpenXYZBits x).length) → Bool)
      (Fin (openXYZPhaseVerifier.witnessLength (encOpenXYZBits x).length) → Bool) ℂ :=
  let l := (encOpenXYZBits x).length
  let m := openXYZRoundsForLength l
  let s := (selectorCircuit l).code
  let W := openXYZPhaseVerifier.width l
  let U := openXYZPhaseTrialMap x
  let T := dyadicVerifierThreshold m (xyzSlotNormalization l) a b
  let S := (Finset.univ : Finset (Fin W → Bool)).filter fun y =>
    T≤(List.ofFn fun i : Fin m => readBit y (roundFlag l s i.val)).count true
  matrixPullback (fun y z => (U (ket z)).ofLp y)
    (Matrix.diagonal (fun y => (((if y∈S then 1 else 0) : ℝ) : ℂ)))

set_option backward.isDefEq.respectTransparency false in
theorem openXYZPhaseVerifier_effect {x : OpenXYZInput} {n : ℕ}
    {H : RationalXYZChain n} {a b : ℚ} (h : OpenXYZValid x H a b)
    (v : Qubits (openXYZPhaseVerifier.witnessLength (encOpenXYZBits x).length)) :
    openXYZPhaseVerifier.acceptProb (encOpenXYZBits x) v =
      rayleigh (openXYZPhaseWitnessEffect x a b) v.ofLp := by
  rw [openXYZPhaseVerifier_probability_as_count h]
  let l := (encOpenXYZBits x).length
  let m := openXYZRoundsForLength l
  let s := (selectorCircuit l).code
  let W := openXYZPhaseVerifier.width l
  let u := openXYZPhaseVerifier.witnessLength l
  let U := openXYZPhaseTrialMap x
  let A : Matrix (Fin W → Bool) (Fin u → Bool) ℂ := fun y z => (U (ket z)).ofLp y
  let T := dyadicVerifierThreshold m (xyzSlotNormalization l) a b
  let S := (Finset.univ : Finset (Fin W → Bool)).filter fun y =>
    T≤(List.ofFn fun i : Fin m => readBit y (roundFlag l s i.val)).count true
  let D : Matrix (Fin W → Bool) (Fin W → Bool) ℂ :=
    Matrix.diagonal (fun y => (((if y∈S then 1 else 0) : ℝ) : ℂ))
  change measureProb (U v) S = rayleigh (matrixPullback A D) v.ofLp
  exact (measureProb_eq_rayleigh_diagonal (U v) S).trans
    ((congrArg (rayleigh D) (qubitLinearMap_mulVec U v)).trans
      (rayleigh_in_basis A D v.ofLp).symm)

/-- On each coin string, the reversible selector writes exactly the flags
computed from the actual binary XYZ input and the two coin registers. -/
theorem xyzSelector_on_coins (x : OpenXYZInput) (slots fractions : List Bool)
    (hs : slots.length=xyzSelectorBits (encOpenXYZBits x).length)
    (hf : fractions.length=(encOpenXYZBits x).length) :
    let l := (encOpenXYZBits x).length
    let C := selectorCircuit l
    let w := samplerWidth (xyzSelectorWidth l) C.code
    ∀ offset N (h : offset+w≤N) (y : Fin N → Bool)
      (_hy : y ∘ blockEmb offset h = inputState w (encOpenXYZBits x++slots++fractions))
      (j : Fin (xyzSelectionWidth l)),
    readBit (classicalRun ((samplerClassicalCodes (xyzSelectorWidth l) C.code).map
      (GateCode.shift offset)) y) (offset+samplerOutputStart (xyzSelectorWidth l) C.code+j.val) =
      (xyzRuntimeSelector (l,encOpenXYZBits x++slots++fractions)).getD j.val false := by
  intro l C w offset N h y hy j
  let word := encOpenXYZBits x++slots++fractions
  have hl : word.length=xyzSelectorWidth l := by simp [word,xyzSelectorWidth,l,hs,hf,Nat.add_assoc]
  let src : Fin (xyzSelectorWidth l) → Bool := fun i => word[i.val]'(by rw [hl]; exact i.isLt)
  have hWord : List.ofFn src=word := by
    apply List.ext_getElem (by simp [hl])
    intro i hi h'i
    rw [List.getElem_ofFn]
  have hOutput := samplerClassicalCodes_shift_output C h y src (hy.trans (by rw [hWord])) j
  have hSem := (Classical.choose_spec xyzRuntimeSelector_uniform).2 l src j
  change C.eval interpretation src j = _ at hSem
  rw [hWord] at hSem
  exact hOutput.trans hSem

/-- The selected flag is determined by the exact rational coefficient tape
and both coin strings. -/
theorem xyzSelector_on_coins_row (x : OpenXYZInput) (slots fractions : List Bool)
    (hs : slots.length=xyzSelectorBits (encOpenXYZBits x).length)
    (hf : fractions.length=(encOpenXYZBits x).length) :
    let l := (encOpenXYZBits x).length
    let C := selectorCircuit l
    let w := samplerWidth (xyzSelectorWidth l) C.code
    ∀ offset N (h : offset+w≤N) (y : Fin N → Bool)
      (_hy : y ∘ blockEmb offset h = inputState w (encOpenXYZBits x++slots++fractions))
      (j : Fin (xyzSelectionWidth l)),
    readBit (classicalRun ((samplerClassicalCodes (xyzSelectorWidth l) C.code).map
      (GateCode.shift offset)) y) (offset+samplerOutputStart (xyzSelectorWidth l) C.code+j.val) =
      selectorRow l (x.1.map BinaryRational.value) (ofBits slots) ((ofBits fractions : ℚ)/(2 : ℚ)^l) j.val := by
  intro l C w offset N h y hy j
  rw [xyzSelector_on_coins x slots fractions hs hf offset N h y hy j,
    xyzRuntimeSelector_exact x slots fractions hs hf]
  rw [List.getD_eq_getElem _ _ (by simpa using j.isLt),List.getElem_map,List.getElem_range]


/-- Copying the original input and filling the two coin registers prepares
the exact seed register consumed by the compiled selector. -/
theorem xyzSelector_seed_register (x : OpenXYZInput) (slots fractions : List Bool)
    (hs : slots.length=xyzSelectorBits (encOpenXYZBits x).length)
    (hf : fractions.length=(encOpenXYZBits x).length) :
    let l := (encOpenXYZBits x).length
    let C := selectorCircuit l
    let w := samplerWidth (xyzSelectorWidth l) C.code
    let p := xyzSelectorBits l+l
    ∀ (offset N : ℕ) (hl : l≤offset) (h : offset+w≤N) (hc : offset+l+p≤N)
      (y : Fin N → Bool)
      (_hin : ∀ i<l, readBit y i=(encOpenXYZBits x).getD i false)
      (_hblank : ∀ j, offset≤j → readBit y j=false),
      let copied := classicalRun (copyWireCodes offset l id) y
      let seed : Fin p → Bool := fun i => (slots++fractions).getD i.val false
      glue (blockEmb (offset+l) hc) seed copied ∘ blockEmb offset h =
        inputState w (encOpenXYZBits x++slots++fractions) := by
  intro l C w p offset N hl h hc y hin hblank copied seed
  have hp : (slots++fractions).length=p := by simp [hs,hf,p,l]
  have hFit : offset+l≤N := by omega
  have hSource (i : ℕ) (hi : i<l) : id i<offset := hi.trans_le hl
  have hLen : (encOpenXYZBits x).length=l := rfl
  funext j
  change glue (blockEmb (offset+l) hc) seed copied (blockEmb offset h j) =
    (encOpenXYZBits x++slots++fractions).getD j.val false
  rw [glue_blockEmb_apply hc,List.append_assoc]
  split
  next hj =>
    simp only [blockEmb_apply_val] at hj
    have hge : l≤j.val := by omega
    rw [List.getD_append_right _ _ _ _ (by simpa only [hLen] using hge)]
    change (slots++fractions).getD ((j.val+offset)-(offset+l)) false =
      (slots++fractions).getD (j.val-l) false
    congr 1
    omega
  next hj =>
    simp only [blockEmb_apply_val] at hj
    change copied (blockEmb offset h j) = _
    rw [← readBit_fin copied (blockEmb offset h j),blockEmb_apply_val,Nat.add_comm j.val offset]
    by_cases hj' : j.val<l
    · have hInit := hblank (offset+j.val) (by omega)
      rw [copyWireCodes_read hFit hSource y hj' hInit]
      change readBit y j.val=_
      rw [hin j.val hj',List.getD_append _ _ _ _ (by simpa only [hLen] using hj')]
    · have hJ : l+p≤j.val := by omega
      have hInit := hblank (offset+j.val) (by omega)
      rw [copyWireCodes_read_other (Or.inr (by omega)) y,hInit]
      symm
      exact List.getD_eq_default _ false (by simp only [List.length_append,hLen,hp]; exact hJ)


/-- Reindex the consecutive witness wires by round and local site. -/
def xyzWitnessRounds (m l : ℕ) : (Fin (m*l) → Bool) ≃ (Fin m → Fin l → Bool) where
  toFun x i j := x (finProdFinEquiv (i,j))
  invFun x j := x (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  left_inv x := by
    funext j
    exact congrArg x (finProdFinEquiv.apply_symm_apply j)
  right_inv x := by funext i j; simp

private def xyzLocalWitnessEmb (l : ℕ) (s : BooleanCode) : Fin l ↪ Fin (trialLocalWidth l s) :=
  blockEmb 0 (by unfold trialLocalWidth; omega)

private noncomputable def xyzLocalInit (l : ℕ) (s : BooleanCode) (z : Fin l → Bool) :
    Fin (trialLocalWidth l s) → Bool :=
  glue (xyzLocalWitnessEmb l s) z (fun _ => false)

private theorem xyzLocalInit_injective (l : ℕ) (s : BooleanCode) :
    Function.Injective (xyzLocalInit l s) := by
  intro x y he
  funext j
  have hh := congrFun he (xyzLocalWitnessEmb l s j)
  simpa [xyzLocalInit] using hh

private def xyzLocalReadout (l : ℕ) (s : BooleanCode) (y : Fin (trialLocalWidth l s) → Bool) : Bool :=
  readBit y (l+samplerWidth (xyzSelectorWidth l) s)

private noncomputable def xyzLocalTrialMatrix (x : List Bool) (s : BooleanCode) :
    Matrix (Fin (trialLocalWidth x.length s) → Bool) (Fin x.length → Bool) ℂ :=
  fun y z => ((xyzLocalTrial x s).matrix : Matrix _ _ ℂ) y (xyzLocalInit x.length s z)

private theorem xyzLocalTrialMatrix_isometry (x : List Bool) (s : BooleanCode) :
    (xyzLocalTrialMatrix x s)ᴴ*xyzLocalTrialMatrix x s=1 := by
  classical
  ext u v : 1
  have h := congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self (xyzLocalTrial x s).matrix)
    (xyzLocalInit x.length s u)) (xyzLocalInit x.length s v)
  simpa [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
    xyzLocalTrialMatrix,Matrix.one_apply,(xyzLocalInit_injective x.length s).eq_iff] using h

/-- Acceptance effect of one compiled trial on its fixed-length witness. -/
noncomputable def xyzLocalAcceptance (x : OpenXYZInput) :
    Matrix (Fin (encOpenXYZBits x).length → Bool) (Fin (encOpenXYZBits x).length → Bool) ℂ :=
  let word := encOpenXYZBits x
  let s := (selectorCircuit word.length).code
  matrixPullback (xyzLocalTrialMatrix word s) (basisReadout (xyzLocalReadout word.length s))

private theorem xyzLocalReadout_on_trialBlock {l : ℕ} {s k : BooleanCode}
    (i : Fin (openXYZRoundsForLength l)) (y : Fin (xyzPhaseWidth l s k) → Bool) :
    xyzLocalReadout l s (y ∘ trialBlock (xyzTrialLayout l s k) i) = readBit y (roundFlag l s i.val) := by
  have ht : l+samplerWidth (xyzSelectorWidth l) s<trialLocalWidth l s := by
    unfold trialLocalWidth trialScratchWidth
    omega
  have ht' : roundFlag l s i.val<xyzPhaseWidth l s k := by
    have hh := roundBase_mono l s (Nat.succ_le_of_lt i.isLt)
    rw [roundBase_succ] at hh
    unfold xyzPhaseWidth
    omega
  unfold xyzLocalReadout
  rw [readBit_of_lt _ ht,readBit_of_lt _ ht']
  apply congrArg y
  apply Fin.ext
  exact roundWire_hi_add l s i.val _

private theorem binarySuccessCount_eq_count {m : ℕ} (f : Fin m → Bool) :
    binarySuccessCount f=((List.ofFn f).count true : ℝ) := by
  induction m with
  | zero => simp [binarySuccessCount]
  | succ m ih =>
    rw [binarySuccessCount,Fin.sum_univ_succ,List.ofFn_succ,List.count_cons]
    have h := ih (fun i : Fin m => f i.succ)
    rw [show (∑ i : Fin m, binarySuccess (f i.succ)) =
      ((List.ofFn (fun i : Fin m => f i.succ)).count true : ℝ) from h]
    cases hb : f 0 <;> simp [hb,binarySuccess,Nat.cast_add,add_comm]

set_option backward.isDefEq.respectTransparency false in
private theorem xyzGlobalInit_eq_trialBlockGlue (x : OpenXYZInput)
    (z : Fin (openXYZPhaseVerifier.witnessLength (encOpenXYZBits x).length) → Bool) :
    let l := (encOpenXYZBits x).length
    let m := openXYZRoundsForLength l
    let W := openXYZPhaseVerifier.width l
    let s := (selectorCircuit l).code
    let k := (counterCircuit l).code
    let e := blockEmb l (openXYZPhaseVerifier.add_witnessLength_le l)
    let input := inputState W (encOpenXYZBits x)
    glue e z input =
      trialBlockGlue (xyzTrialLayout l s k) input (xyzLocalInit l s ∘ xyzWitnessRounds m l z) := by
  intro l m W s k e input
  let E := xyzTrialLayout l s k
  let B := xyzLocalInit l s ∘ xyzWitnessRounds m l z
  have he (i : Fin m) (t : Fin l) :
      e (finProdFinEquiv (i,t))=E (i,xyzLocalWitnessEmb l s t) := by
    apply Fin.ext
    have ht : (xyzLocalWitnessEmb l s t).val=t.val := by simp [xyzLocalWitnessEmb]
    change (e (finProdFinEquiv (i,t))).val=xyzRoundWire l s i.val (xyzLocalWitnessEmb l s t).val
    rw [ht,roundWire_lo s _ t.isLt]
    change ↑(finProdFinEquiv (i,t))+l=l+i.val*l+t.val
    change t.val+l*i.val+l=l+i.val*l+t.val
    ac_rfl
  change glue e z input=trialBlockGlue E input B
  funext j
  by_cases hj : ∃ t, E t=j
  · obtain ⟨⟨i,t⟩,rfl⟩ := hj
    have hr := congrFun (trialBlockGlue_on E input B i) t
    change _ = (trialBlockGlue E input B ∘ trialBlock E i) t
    rw [hr]
    by_cases ht : t.val<l
    · let q : Fin l := ⟨t.val,ht⟩
      have htq : xyzLocalWitnessEmb l s q=t := by apply Fin.ext; simp [xyzLocalWitnessEmb,q]
      rw [← htq,← he i q,glue_apply_emb]
      simp only [B,Function.comp_apply,xyzLocalInit,glue_apply_emb,xyzWitnessRounds,Equiv.coe_fn_mk]
      rfl
    · have hJ : l+m*l≤(E (i,t)).val := by
        change l+m*l≤xyzRoundWire l s i.val t.val
        rw [roundWire_hi s i.val (Nat.le_of_not_gt ht)]
        unfold roundBase xyzWitnessWidth
        dsimp only [m]
        omega
      have hNot (q : Fin (m*l)) : e q≠E (i,t) := by
        intro heq
        have hq := q.isLt
        have he' := congrArg Fin.val heq
        change q.val+l=(E (i,t)).val at he'
        omega
      rw [glue_of_not _ _ _ hNot]
      have hOff (q : Fin l) : xyzLocalWitnessEmb l s q≠t := by
        intro heq
        have hq := congrArg Fin.val heq
        simp [xyzLocalWitnessEmb] at hq
        exact ht (hq ▸ q.isLt)
      change input (E (i,t)) = glue (xyzLocalWitnessEmb l s) _ (fun _ => false) t
      rw [glue_of_not _ _ _ hOff]
      change (encOpenXYZBits x).getD (E (i,t)).val false=false
      exact List.getD_eq_default _ false (by omega)
  · have hNot (q : Fin (m*l)) : e q≠j := by
      intro heq
      let p := (finProdFinEquiv (m := m) (n := l)).symm q
      have hq : finProdFinEquiv p=q := (finProdFinEquiv (m := m) (n := l)).apply_symm_apply _
      exact hj ⟨(p.1,xyzLocalWitnessEmb l s p.2),(he p.1 p.2).symm.trans (hq ▸ heq)⟩
    exact (glue_of_not _ _ _ hNot).trans
      ((agreeOff_of_trialBlockGlue E input B) j (fun q hq => hj ⟨q,hq⟩)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The measured counter of the actual phase circuit pulls back to repeated
measurements of the single local trial on the correctly indexed witness. -/
theorem openXYZPhaseWitnessEffect_parallel (x : OpenXYZInput) (a b : ℚ) :
    let l := (encOpenXYZBits x).length
    let m := openXYZRoundsForLength l
    let T := dyadicVerifierThreshold m (xyzSlotNormalization l) a b
    let e := xyzWitnessRounds m l
    openXYZPhaseWitnessEffect x a b =
      Matrix.reindex e.symm e.symm (repeatedTestAcceptance (xyzLocalAcceptance x) m (T : ℝ)) := by
  intro l m T e
  classical
  let word := encOpenXYZBits x
  let s := (selectorCircuit l).code
  let k := (counterCircuit l).code
  let W := xyzPhaseWidth l s k
  let E := xyzTrialLayout l s k
  let C := xyzLocalTrial word s
  let base := inputState W word
  let init := xyzLocalInit l s
  let out := xyzLocalReadout l s
  let o (y : Fin W → Bool) := decide ((T : ℝ)≤binarySuccessCount
    (fun i : Fin m => out (y ∘ trialBlock E i)))
  let V : Matrix (Fin W → Bool) (Fin m → Fin l → Bool) ℂ := fun y z =>
    (Circuit.matrix (trialBlockCircuit E C) : Matrix _ _ ℂ) y (trialBlockGlue E base (init ∘ z))
  have hs : s.2.length=xyzSelectionWidth l := by simp [s,Cslib.Circuits.Circuit.code]
  have hTensor := trialBlockCircuit_countEffect E C base init out T (xyzLocalTrialMatrix_isometry word s)
  have hLocal : matrixPullback V (basisReadout o) =
      repeatedTestAcceptance (xyzLocalAcceptance x) m (T : ℝ) := hTensor
  have hColumn (z : Fin (m*l) → Bool) (y : Fin W → Bool) :
      ((openXYZPhaseTrialMap x) (ket z)).ofLp y=V y (e z) := by
    let emb := blockEmb l (openXYZPhaseVerifier.add_witnessLength_le l)
    have hInput (y : Fin W → Bool) (hy : (embedState emb base (ket z)).ofLp y≠0)
        (j : ℕ) (hj : j<l) : readBit y j=word.getD j false := by
      have hj' : j<W := hj.trans_le (openXYZPhaseVerifier.le_width l)
      have he : AgreeOff emb y base := by
        by_contra hh
        exact hy (by rw [embedState_apply,ite_eq_right hh])
      rw [readBit_of_lt y hj',he ⟨j,hj'⟩]
      · rfl
      · intro i he'
        have hv := congrArg Fin.val he'
        change i.val+l=j at hv
        omega
    change ((Circuit.ofPhaseCodes W ((List.range m).flatMap (runtimeTrialCodes l s))).eval
      (embedState emb base (ket z))).ofLp y = _
    rw [xyzTrials_eval_eq_parallel word s k hs _ hInput,embedState_ket]
    have hG : glue emb z base=trialBlockGlue E base (init ∘ e z) := xyzGlobalInit_eq_trialBlockGlue x z
    rw [hG,Circuit.eval_ket_apply]
  have hEvent (y : Fin W → Bool) : o y=true ↔
      T≤(List.ofFn fun i : Fin m => readBit y (roundFlag l s i.val)).count true := by
    unfold o
    rw [decide_eq_true_eq]
    have hy : (fun i : Fin m => out (y ∘ trialBlock E i)) =
        fun i => readBit y (roundFlag l s i.val) := funext (fun i => xyzLocalReadout_on_trialBlock i y)
    rw [hy,binarySuccessCount_eq_count]
    exact Nat.cast_le
  have hDiag : Matrix.diagonal (fun y : Fin W → Bool =>
      (((if y ∈ (Finset.univ : Finset (Fin W → Bool)).filter (fun y =>
        T≤(List.ofFn fun i : Fin m => readBit y (roundFlag l s i.val)).count true)
      then 1 else 0) : ℝ) : ℂ)) = basisReadout o := by
    unfold basisReadout
    congr 1
    funext y
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases he : o y=true
    · rw [ite_eq_left ((hEvent y).mp he),ite_eq_left he]
      norm_num
    · rw [ite_eq_right (fun he' => he ((hEvent y).mpr he')),ite_eq_right he]
      norm_num
  have hEffect : openXYZPhaseWitnessEffect x a b =
      matrixPullback (fun y z => ((openXYZPhaseTrialMap x) (ket z)).ofLp y) (basisReadout o) := by
    unfold openXYZPhaseWitnessEffect
    exact congrArg (matrixPullback (fun y z => ((openXYZPhaseTrialMap x) (ket z)).ofLp y)) hDiag
  ext u v : 1
  rw [hEffect,Matrix.reindex_apply,Matrix.submatrix_apply,← hLocal]
  change matrixPullback (fun y z => ((openXYZPhaseTrialMap x) (ket z)).ofLp y) (basisReadout o) u v =
    matrixPullback V (basisReadout o) (e u) (e v)
  rw [readout_pullback_entry,readout_pullback_entry]
  exact Finset.sum_congr rfl fun y _ => by rw [hColumn,hColumn]


private def xyzLocalCoinWidth (l : ℕ) : ℕ := xyzSelectorBits l+l

private theorem localSeed_fits (l : ℕ) (s : BooleanCode) :
    l+xyzSelectorWidth l≤trialLocalWidth l s := by
  unfold trialLocalWidth trialScratchWidth samplerWidth samplerOutputStart samplerZero
  omega

private def xyzLocalCoinEmb (l : ℕ) (s : BooleanCode) : Fin (xyzLocalCoinWidth l) ↪ Fin (trialLocalWidth l s) :=
  blockEmb (l+l) (by unfold xyzLocalCoinWidth; have := localSeed_fits l s; unfold xyzSelectorWidth at this; omega)

private theorem localScratch_zero {l : ℕ} (s : BooleanCode) (z : Fin l → Bool) {q : ℕ}
    (hq : l≤q) : readBit (xyzLocalInit l s z) q=false := by
  by_cases h : q<trialLocalWidth l s
  · rw [readBit_of_lt _ h,xyzLocalInit,glue_of_not]
    intro i he
    have hh := congrArg Fin.val he
    change i.val+0=q at hh
    have := i.isLt
    omega
  · exact readBit_of_le _ (Nat.le_of_not_gt h)

private noncomputable def localCopiedBasis (x : List Bool) (s : BooleanCode)
    (z : Fin x.length → Bool) : Fin (trialLocalWidth x.length s) → Bool :=
  classicalRun (fixedInputCopies x x.length) (xyzLocalInit x.length s z)

private noncomputable def localSeedBasis (x : List Bool) (s : BooleanCode) (z : Fin x.length → Bool)
    (r : Fin (xyzLocalCoinWidth x.length) → Bool) : Fin (trialLocalWidth x.length s) → Bool :=
  glue (xyzLocalCoinEmb x.length s) r (localCopiedBasis x s z)

private theorem localSeedBasis_read_input (x : List Bool) (s : BooleanCode)
    (z : Fin x.length → Bool) (r : Fin (xyzLocalCoinWidth x.length) → Bool)
    {i : ℕ} (hi : i<x.length) :
    readBit (localSeedBasis x s z r) (x.length+i)=x.getD i false := by
  let l := x.length
  have hh : l+l≤trialLocalWidth l s := (by unfold xyzSelectorWidth; omega : l+l≤l+xyzSelectorWidth l).trans (localSeed_fits l s)
  have he (j : Fin (xyzLocalCoinWidth l)) :
      xyzLocalCoinEmb l s j ≠ (⟨l+i,by omega⟩ : Fin (trialLocalWidth l s)) := by
    intro hy
    have hz := congrArg Fin.val hy
    change j.val+(l+l)=l+i at hz
    omega
  have hFit : l+i<trialLocalWidth l s := by omega
  rw [readBit_of_lt _ hFit,localSeedBasis,glue_of_not _ _ _ he,
    ← readBit_of_lt (localCopiedBasis x s z) hFit,localCopiedBasis,
    fixedInputCopies_read hh _ hi,localScratch_zero s z (by omega)]
  simp

private theorem localSeedBasis_read_beyond (x : List Bool) (s : BooleanCode)
    (z : Fin x.length → Bool) (r : Fin (xyzLocalCoinWidth x.length) → Bool)
    {i : ℕ} (hi : x.length + xyzSelectorWidth x.length ≤ i) :
    readBit (localSeedBasis x s z r) i=false := by
  let l := x.length
  by_cases hFit : i<trialLocalWidth l s
  · have hnot (j : Fin (xyzLocalCoinWidth l)) :
        xyzLocalCoinEmb l s j≠(⟨i,hFit⟩ : Fin (trialLocalWidth l s)) := by
      intro he
      have hh := congrArg Fin.val he
      change j.val+(l+l)=i at hh
      have ht : j.val<xyzLocalCoinWidth l := j.isLt
      change (l + xyzSelectorWidth l ≤ i) at hi
      unfold xyzLocalCoinWidth at ht
      unfold xyzSelectorWidth at hi
      omega
    rw [readBit_of_lt _ hFit,localSeedBasis,glue_of_not _ _ _ hnot,
      ← readBit_of_lt (localCopiedBasis x s z) hFit,localCopiedBasis,fixedInputCopies_read_other x (Or.inr (by unfold xyzSelectorWidth at hi; omega)),
      localScratch_zero s z (by unfold xyzSelectorWidth at hi; omega)]
  · exact readBit_of_le _ (Nat.le_of_not_gt hFit)

private theorem localSeedBasis_on_block (x : List Bool) (s : BooleanCode)
    (z : Fin x.length → Bool) (r : Fin (xyzLocalCoinWidth x.length) → Bool)
    (h : x.length+samplerWidth (xyzSelectorWidth x.length) s≤trialLocalWidth x.length s) :
    localSeedBasis x s z r ∘ blockEmb x.length h =
      inputState (samplerWidth (xyzSelectorWidth x.length) s) (x++List.ofFn r) := by
  let l := x.length
  have hLen : (x++List.ofFn r).length=xyzSelectorWidth l := by
    rw [List.length_append,List.length_ofFn]
    exact (Nat.add_assoc l (xyzSelectorBits l) l).symm
  funext j
  have hJ : j.val+l<trialLocalWidth l s := (blockEmb l h j).isLt
  change localSeedBasis x s z r (blockEmb l h j)=(x++List.ofFn r).getD j.val false
  rw [← readBit_fin (localSeedBasis x s z r),blockEmb_apply_val]
  by_cases hj : j.val<l
  · rw [Nat.add_comm j.val l,localSeedBasis_read_input x s z r hj,List.getD_append _ _ _ _ hj]
  · have hj' : l≤j.val := Nat.le_of_not_gt hj
    by_cases hCoin : j.val<xyzSelectorWidth l
    · let i : Fin (xyzLocalCoinWidth l) := ⟨j.val-l,by
        unfold xyzSelectorWidth at hCoin
        unfold xyzLocalCoinWidth
        omega⟩
      have he : blockEmb l h j=xyzLocalCoinEmb l s i := by
        apply Fin.ext
        change j.val+l=i.val+(l+l)
        dsimp [i]
        omega
      rw [readBit_of_lt _ hJ]
      change localSeedBasis x s z r (blockEmb l h j)=_
      rw [he,localSeedBasis,glue_apply_emb,List.getD_append_right _ _ _ _ hj']
      have hi' : j.val-x.length<(List.ofFn r).length := by
        rw [List.length_ofFn]
        exact i.isLt
      rw [List.getD_eq_getElem _ _ hi',List.getElem_ofFn]
    · have hh : x.length+xyzSelectorWidth x.length≤j.val+l := by
        change l+xyzSelectorWidth l≤j.val+l
        omega
      rw [localSeedBasis_read_beyond x s z r hh]
      exact (List.getD_eq_default _ false (by rw [hLen]; omega)).symm

private def xyzLocalSelectorCodes (l : ℕ) (s : BooleanCode) : List GateCode :=
  (samplerClassicalCodes (xyzSelectorWidth l) s).map (GateCode.shift l)

private theorem localSelector_classical (l : ℕ) (s : BooleanCode) :
    IsClassical (trialLocalWidth l s) (xyzLocalSelectorCodes l s) := by
  intro g hg
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hg
  obtain ⟨hClass,hWF⟩ := isClassical_samplerClassicalCodes _ _ q hq
  exact ⟨hClass,hWF.shift (by unfold trialLocalWidth trialScratchWidth; omega)⟩

private noncomputable def localSelectedBasis (x : List Bool) (s : BooleanCode)
    (z : Fin x.length → Bool) (r : Fin (xyzLocalCoinWidth x.length) → Bool) :
    Fin (trialLocalWidth x.length s) → Bool :=
  classicalRun (xyzLocalSelectorCodes x.length s) (localSeedBasis x s z r)

private theorem localSelectedBasis_read_other (x : List Bool) (s : BooleanCode)
    (z : Fin x.length → Bool) (r : Fin (xyzLocalCoinWidth x.length) → Bool) {q : ℕ}
    (hq : q<x.length+xyzSelectorWidth x.length ∨
      x.length+samplerWidth (xyzSelectorWidth x.length) s≤q) :
    readBit (localSelectedBasis x s z r) q=readBit (localSeedBasis x s z r) q := by
  apply readBit_classicalRun_of_forall_ne _ (localSeedBasis x s z r)
  intro g hg
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hg
  have hlo := selectorCode_targets_after_input _ _ c hc
  have hhi := phaseTarget_lt_of_wellFormed (g := asPhase c)
    (isClassical_samplerClassicalCodes _ _ c hc).2
  change c.2.1+x.length≠q
  change xyzSelectorWidth x.length≤c.2.1 at hlo
  change c.2.1<samplerWidth (xyzSelectorWidth x.length) s at hhi
  omega

private theorem localSelectedBasis_scratch_zero (x : List Bool) (s : BooleanCode)
    (z : Fin x.length → Bool) (r : Fin (xyzLocalCoinWidth x.length) → Bool) {q : ℕ}
    (hq : x.length+samplerWidth (xyzSelectorWidth x.length) s≤q) :
    readBit (localSelectedBasis x s z r) q=false := by
  have hl : xyzSelectorWidth x.length≤samplerWidth (xyzSelectorWidth x.length) s := by
    unfold samplerWidth samplerOutputStart samplerZero
    omega
  rw [localSelectedBasis_read_other x s z r (Or.inr hq),localSeedBasis_read_beyond x s z r (by omega)]

private theorem localSeedBasis_on_witness (x : List Bool) (s : BooleanCode)
    (z : Fin x.length → Bool) (r : Fin (xyzLocalCoinWidth x.length) → Bool) (i : Fin x.length) :
    localSeedBasis x s z r (xyzLocalWitnessEmb x.length s i)=z i := by
  have hlt : i.val<trialLocalWidth x.length s := (xyzLocalWitnessEmb x.length s i).isLt
  have he (j : Fin (xyzLocalCoinWidth x.length)) :
      xyzLocalCoinEmb x.length s j≠xyzLocalWitnessEmb x.length s i := by
    intro hh
    have h := congrArg Fin.val hh
    change j.val+(x.length+x.length)=i.val+0 at h
    have hi := i.isLt
    omega
  rw [localSeedBasis,glue_of_not _ _ _ he,← readBit_fin (localCopiedBasis x s z),
    localCopiedBasis]
  change readBit (classicalRun (fixedInputCopies x x.length) (xyzLocalInit x.length s z)) i.val=z i
  rw [fixedInputCopies_read_other x (Or.inl i.isLt),readBit_of_lt _ hlt]
  change xyzLocalInit x.length s z (xyzLocalWitnessEmb x.length s i)=z i
  exact glue_apply_emb ..

private theorem localSelectedBasis_on_witness (x : List Bool) (s : BooleanCode)
    (z : Fin x.length → Bool) (r : Fin (xyzLocalCoinWidth x.length) → Bool) (i : Fin x.length) :
    localSelectedBasis x s z r (xyzLocalWitnessEmb x.length s i)=z i := by
  rw [← readBit_fin (localSelectedBasis x s z r) (xyzLocalWitnessEmb x.length s i),
    localSelectedBasis_read_other x s z r (Or.inl (by
    change i.val+0<x.length+xyzSelectorWidth x.length
    have := i.isLt
    omega)),readBit_fin,localSeedBasis_on_witness]


private theorem localSeedBasis_off_witness (x : List Bool) (s : BooleanCode)
    (z z' : Fin x.length → Bool) (r : Fin (xyzLocalCoinWidth x.length) → Bool)
    (q : Fin (trialLocalWidth x.length s)) (hq : x.length≤q.val) :
    localSeedBasis x s z r q=localSeedBasis x s z' r q := by
  let l := x.length
  by_cases hi : q.val<l+l
  · have hJ : q.val-l<l := by omega
    have he : l+(q.val-l)=q.val := by omega
    have h₁ := localSeedBasis_read_input x s z r hJ
    have h₂ := localSeedBasis_read_input x s z' r hJ
    change readBit (localSeedBasis x s z r) (l+(q.val-l))=_ at h₁
    change readBit (localSeedBasis x s z' r) (l+(q.val-l))=_ at h₂
    rw [he,readBit_fin] at h₁ h₂
    exact h₁.trans h₂.symm
  · by_cases hc : q.val<l+xyzSelectorWidth l
    · let i : Fin (xyzLocalCoinWidth l) := ⟨q.val-(l+l),by
        unfold xyzSelectorWidth at hc
        unfold xyzLocalCoinWidth
        omega⟩
      have he : q=xyzLocalCoinEmb l s i := by
        apply Fin.ext
        change q.val=i.val+(l+l)
        dsimp [i]
        omega
      rw [he]
      change glue (xyzLocalCoinEmb l s) r (localCopiedBasis x s z) (xyzLocalCoinEmb l s i)=
        glue (xyzLocalCoinEmb l s) r (localCopiedBasis x s z') (xyzLocalCoinEmb l s i)
      rw [glue_apply_emb,glue_apply_emb]
    · have h₁ := localSeedBasis_read_beyond x s z r (Nat.le_of_not_gt hc)
      have h₂ := localSeedBasis_read_beyond x s z' r (Nat.le_of_not_gt hc)
      rw [readBit_fin] at h₁ h₂
      exact h₁.trans h₂.symm

private theorem localSelectedBasis_off_witness (x : List Bool) (s : BooleanCode)
    (z z' : Fin x.length → Bool) (r : Fin (xyzLocalCoinWidth x.length) → Bool)
    (q : Fin (trialLocalWidth x.length s)) (hq : x.length≤q.val) :
    localSelectedBasis x s z r q=localSelectedBasis x s z' r q := by
  let l := x.length
  have hFit : l+samplerWidth (xyzSelectorWidth l) s≤trialLocalWidth l s := by
    unfold trialLocalWidth trialScratchWidth
    omega
  have hSame : localSeedBasis x s z r ∘ blockEmb l hFit =
      localSeedBasis x s z' r ∘ blockEmb l hFit :=
    (localSeedBasis_on_block x s z r hFit).trans (localSeedBasis_on_block x s z' r hFit).symm
  unfold localSelectedBasis xyzLocalSelectorCodes
  rw [classicalRun_shift_glue hFit (isClassical_samplerClassicalCodes _ _),
    classicalRun_shift_glue hFit (isClassical_samplerClassicalCodes _ _),hSame]
  by_cases hQ : ∃ i, blockEmb l hFit i=q
  · obtain ⟨i,rfl⟩ := hQ
    simp only [glue_apply_emb]
  · have hh i : blockEmb l hFit i≠q := fun hi => hQ ⟨i,hi⟩
    rw [glue_of_not _ _ _ hh,glue_of_not _ _ _ hh]
    exact localSeedBasis_off_witness x s z z' r q hq

private theorem localSelectedBasis_eq_glue (x : List Bool) (s : BooleanCode)
    (z : Fin x.length → Bool) (r : Fin (xyzLocalCoinWidth x.length) → Bool) :
    localSelectedBasis x s z r =
      glue (xyzLocalWitnessEmb x.length s) z (localSelectedBasis x s (fun _ => false) r) := by
  funext q
  by_cases hq : q.val<x.length
  · let i : Fin x.length := ⟨q.val,hq⟩
    have hi : q=xyzLocalWitnessEmb x.length s i := Fin.ext (by simp [xyzLocalWitnessEmb,i])
    rw [hi,localSelectedBasis_on_witness,glue_apply_emb]
  · have hn (i : Fin x.length) : xyzLocalWitnessEmb x.length s i≠q := by
      intro hi
      have he := congrArg Fin.val hi
      change i.val+0=q.val at he
      exact hq (by have := i.isLt; omega)
    rw [glue_of_not _ _ _ hn]
    exact localSelectedBasis_off_witness x s z _ r q (Nat.le_of_not_gt hq)

private theorem localSelectedBasis_label (x : OpenXYZInput) (slots fractions : List Bool)
    (hs : slots.length=xyzSelectorBits (encOpenXYZBits x).length)
    (hf : fractions.length=(encOpenXYZBits x).length)
    (z : Fin (encOpenXYZBits x).length → Bool)
    (r : Fin (xyzLocalCoinWidth (encOpenXYZBits x).length) → Bool)
    (hword : List.ofFn r=slots++fractions)
    (j : Fin (xyzSelectionWidth (encOpenXYZBits x).length)) :
    let l := (encOpenXYZBits x).length
    let s := (selectorCircuit l).code
    let sel := l+samplerOutputStart (xyzSelectorWidth l) s
    readBit (localSelectedBasis (encOpenXYZBits x) s z r) (sel+j.val) =
      selectorRow l (x.1.map BinaryRational.value) (ofBits slots) ((ofBits fractions : ℚ)/(2 : ℚ)^l) j.val := by
  intro l s sel
  have hFit : l+samplerWidth (xyzSelectorWidth l) s≤trialLocalWidth l s := by
    unfold trialLocalWidth trialScratchWidth
    omega
  have hh := localSeedBasis_on_block (encOpenXYZBits x) s z r hFit
  rw [hword,← List.append_assoc] at hh
  exact xyzSelector_on_coins_row x slots fractions hs hf l _ hFit _ hh j


private def xyzLocalFlag (l : ℕ) (s : BooleanCode) : ℕ :=
  l+samplerWidth (xyzSelectorWidth l) s

private def xyzLocalSelect (l : ℕ) (s : BooleanCode) : ℕ :=
  l+samplerOutputStart (xyzSelectorWidth l) s

private noncomputable def xyzLocalReadoutCircuit (l : ℕ) (s : BooleanCode) : Circuit (trialLocalWidth l s) :=
  Circuit.ofPhaseCodes _ (runtimeReadoutCodes l 0 (xyzLocalSelect l s) (xyzLocalFlag l s))

private noncomputable def xyzLocalSeedMatrix (x : List Bool) (s : BooleanCode)
    (r : Fin (xyzLocalCoinWidth x.length) → Bool) :
    Matrix (Fin (trialLocalWidth x.length s) → Bool) (Fin x.length → Bool) ℂ :=
  fun y z => ((xyzLocalReadoutCircuit x.length s).eval (ket (localSelectedBasis x s z r))).ofLp y

private theorem fixedCopy_local_classical (x : List Bool) (s : BooleanCode) :
    IsClassical (trialLocalWidth x.length s) (fixedInputCopies x x.length) :=
  fixedInputCopies_classical (by have := localSeed_fits x.length s; unfold xyzSelectorWidth at this; omega)

private theorem localCopiedBasis_coins_zero (x : List Bool) (s : BooleanCode)
    (z : Fin x.length → Bool) (i : Fin (xyzLocalCoinWidth x.length)) :
    localCopiedBasis x s z (xyzLocalCoinEmb x.length s i)=false := by
  rw [← readBit_fin (localCopiedBasis x s z) (xyzLocalCoinEmb x.length s i)]
  change readBit (classicalRun (fixedInputCopies x x.length) (xyzLocalInit x.length s z))
    (i.val+(x.length+x.length))=false
  rw [fixedInputCopies_read_other x (Or.inr (by omega)),localScratch_zero s z (by omega)]

private theorem xyzLocalTrialMatrix_eq_seedSum (x : List Bool) (s : BooleanCode) :
    let l := x.length
    let p := xyzLocalCoinWidth l
    xyzLocalTrialMatrix x s =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^p) • ∑ r : Fin p → Bool, xyzLocalSeedMatrix x s r := by
  classical
  intro l p
  let W := trialLocalWidth l s
  let seed := xyzLocalCoinEmb l s
  let g := fixedInputCopies x l
  let h := hadamardCodes (l+l) p
  let sel := xyzLocalSelectorCodes l s
  let D := xyzLocalReadoutCircuit l s
  have hh : l+l+p≤W := by
    have := localSeed_fits l s
    unfold xyzSelectorWidth at this
    unfold p xyzLocalCoinWidth W
    omega
  have hC : xyzLocalTrial x s =
      Circuit.ofCodes W g ++ Circuit.ofCodes W h ++ Circuit.ofCodes W sel ++ D := by
    have hBody : runtimeBodyCodes l s 0 l =
        shiftClassical 0 (hadamardCodes (l+l) p) ++
          shiftClassical l (samplerClassicalCodes (xyzSelectorWidth l) s) ++
          runtimeReadoutCodes l 0 (xyzLocalSelect l s) (xyzLocalFlag l s) := by
      simp only [runtimeBodyCodes,runtimeReadoutCodes,xyzLocalFlag,xyzLocalSelect,p,xyzLocalCoinWidth,List.append_assoc]
    have hH : shiftClassical 0 (hadamardCodes (l+l) p)=h.map asPhase := by simp [shiftClassical,h]
    have hShift : shiftClassical l (samplerClassicalCodes (xyzSelectorWidth l) s)=sel.map asPhase := by
      simp [shiftClassical,sel,xyzLocalSelectorCodes,List.map_map,Function.comp_def]
    change Circuit.ofPhaseCodes W (g.map asPhase++runtimeBodyCodes l s 0 l)=_
    rw [hBody,hH,hShift]
    simp only [ofPhaseCodes_append,List.append_assoc]
    unfold asPhase
    simp only [Circuit.ofPhaseCodes_map]
    rfl
  ext y z : 1
  unfold xyzLocalTrialMatrix
  rw [← Circuit.eval_ket_apply,hC,Circuit.eval_append,Circuit.eval_append,Circuit.eval_append,
    Circuit.eval_ofCodes_ket (fixedCopy_local_classical x s)]
  change ((D.eval ((Circuit.ofCodes W sel).eval ((Circuit.ofCodes W h).eval
    (ket (localCopiedBasis x s z))))).ofLp y) = _
  rw [eval_hadamardCodes_ket hh _ (localCopiedBasis_coins_zero x s z)]
  simp only [map_sum,map_smul,WithLp.ofLp_sum,Finset.sum_apply,WithLp.ofLp_smul,Pi.smul_apply,
    Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have hK : (Circuit.ofCodes W sel).eval (ket (localSeedBasis x s z r)) =
      ket (localSelectedBasis x s z r) :=
    Circuit.eval_ofCodes_ket (localSelector_classical l s) _
  change _ * (D.eval ((Circuit.ofCodes W sel).eval (ket (localSeedBasis x s z r)))).ofLp y=_
  rw [hK]
  rfl

private theorem localSelectedBasis_on_coins (x : List Bool) (s : BooleanCode)
    (z : Fin x.length → Bool) (r : Fin (xyzLocalCoinWidth x.length) → Bool) :
    localSelectedBasis x s z r ∘ xyzLocalCoinEmb x.length s=r := by
  funext i
  change localSelectedBasis x s z r (xyzLocalCoinEmb x.length s i)=r i
  rw [← readBit_fin (localSelectedBasis x s z r) (xyzLocalCoinEmb x.length s i),
    localSelectedBasis_read_other x s z r (Or.inl (by
      change i.val+(x.length+x.length)<x.length+xyzSelectorWidth x.length
      have := i.isLt
      unfold xyzLocalCoinWidth at this
      unfold xyzSelectorWidth
      omega)),readBit_fin,localSeedBasis,glue_apply_emb]

private theorem xyzLocalReadoutCircuit_protects_coins (l : ℕ) (s : BooleanCode)
    (hs : s.2.length=xyzSelectionWidth l) :
    ∀ g∈runtimeReadoutCodes l 0 (xyzLocalSelect l s) (xyzLocalFlag l s),
      g.WellFormed (trialLocalWidth l s) ∧
        ∀ i : Fin (xyzLocalCoinWidth l), (xyzLocalCoinEmb l s i).val≠g.2.2.1 := by
  intro g hg
  have hMem : g∈runtimeBodyCodes l s 0 l := by
    have hEq : runtimeBodyCodes l s 0 l=
        shiftClassical 0 (hadamardCodes (l+l) (xyzSelectorBits l+l)) ++
        shiftClassical l (samplerClassicalCodes (xyzSelectorWidth l) s) ++
        runtimeReadoutCodes l 0 (xyzLocalSelect l s) (xyzLocalFlag l s) := by
      simp [runtimeBodyCodes,runtimeReadoutCodes,xyzLocalSelect,xyzLocalFlag,List.append_assoc]
    rw [hEq]
    exact List.mem_append_right _ hg
  refine ⟨runtimeBodyCodes_wellFormed hs (by omega)
    (by unfold trialLocalWidth trialScratchWidth; omega) g hMem,?_⟩
  intro i
  have hCoin : i.val+l+l<xyzLocalFlag l s := by
    have hi := i.isLt
    unfold xyzLocalCoinWidth at hi
    unfold xyzLocalFlag samplerWidth samplerOutputStart samplerZero xyzSelectorWidth
    omega
  have hCoin' : (xyzLocalCoinEmb l s i).val=i.val+l+l := by
    change i.val+(l+l)=_
    omega
  have hLo : l≤(xyzLocalCoinEmb l s i).val := by omega
  simp only [runtimeReadoutCodes,List.mem_append,List.mem_singleton] at hg
  rcases hg with ((rfl | hg) | hg) | rfl
  · exact Nat.ne_of_lt (by rwa [hCoin'])
  · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hg
    rcases branchCodes_target_range g hj with hh | ⟨_,hh⟩
    · omega
    · omega
  · simp only [fallbackCodes,List.mem_append,List.mem_singleton,List.mem_map] at hg
    rcases hg with (rfl | ⟨j,_,rfl⟩) | rfl
    all_goals change _≠xyzLocalFlag l s+_;
    all_goals omega
  · exact Nat.ne_of_lt (by rwa [hCoin'])

private theorem xyzLocalSeedMatrix_tag (x : List Bool) (s : BooleanCode)
    (hs : s.2.length=xyzSelectionWidth x.length)
    (r : Fin (xyzLocalCoinWidth x.length) → Bool) (y : Fin (trialLocalWidth x.length s) → Bool)
    (z : Fin x.length → Bool) (h : y ∘ xyzLocalCoinEmb x.length s≠r) :
    xyzLocalSeedMatrix x s r y z=0 := by
  let l := x.length
  let e := xyzLocalCoinEmb l s
  let b := localSelectedBasis x s z r
  let P (j : Fin (trialLocalWidth l s)) := ∃ i, e i=j
  have hPrep : supportedOnBits P b (ket b) := by
    intro w hw j hj
    have he : w=b := by
      by_contra hn
      exact hw (by simp [ket_apply,hn])
    rw [he]
  have hLive := protected_phaseCodes
      (runtimeReadoutCodes l 0 (xyzLocalSelect l s) (xyzLocalFlag l s))
      (fun g hg => ⟨(xyzLocalReadoutCircuit_protects_coins l s hs g hg).1,
        fun j hj => by
          obtain ⟨i,rfl⟩ := hj
          exact (xyzLocalReadoutCircuit_protects_coins l s hs g hg).2 i⟩)
      (ket b) hPrep
  by_contra hn
  apply h
  funext i
  exact (hLive y hn (e i) ⟨i,rfl⟩).trans (congrFun (localSelectedBasis_on_coins x s z r) i)

private theorem hadamardSeedWeight (p : ℕ) :
    let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^p
    star c*c=((2^p : ℕ) : ℂ)⁻¹ := by
  intro c
  have hR : ((Real.sqrt 2)⁻¹ : ℝ)^2=2⁻¹ := by rw [inv_pow,Real.sq_sqrt (by norm_num)]
  have hC : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)*(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)=2⁻¹ := by
    rw [← Complex.ofReal_mul,← pow_two,hR]
    norm_num
  dsimp only [c]
  rw [star_pow,Complex.star_def,Complex.conj_ofReal,← mul_pow,hC,inv_pow,Nat.cast_pow,Nat.cast_ofNat]

/-- The measured local trial is the uniform average over the exact
compiled selector branches. -/
theorem xyzLocalAcceptance_eq_seedAverage (x : OpenXYZInput) :
    let l := (encOpenXYZBits x).length
    let s := (selectorCircuit l).code
    let p := xyzLocalCoinWidth l
    xyzLocalAcceptance x = ((2^p : ℕ) : ℂ)⁻¹ •
      ∑ r : Fin p → Bool, matrixPullback (xyzLocalSeedMatrix (encOpenXYZBits x) s r)
        (basisReadout (xyzLocalReadout l s)) := by
  intro l s p
  have hs : s.2.length=xyzSelectionWidth l := by simp [s,Cslib.Circuits.Circuit.code]
  change matrixPullback (xyzLocalTrialMatrix (encOpenXYZBits x) s) (basisReadout (xyzLocalReadout l s))=_
  rw [xyzLocalTrialMatrix_eq_seedSum]
  have hTag := tagged_trial_effect (fun y => y ∘ xyzLocalCoinEmb l s)
    (xyzLocalSeedMatrix (encOpenXYZBits x) s) (xyzLocalReadout l s)
    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^p) (xyzLocalSeedMatrix_tag (encOpenXYZBits x) s hs)
  rw [hadamardSeedWeight] at hTag
  exact hTag


private def xyzLocalFlagWire (l : ℕ) (s : BooleanCode) : Fin (trialLocalWidth l s) :=
  ⟨xyzLocalFlag l s,by unfold xyzLocalFlag trialLocalWidth trialScratchWidth; omega⟩

private def xyzLocalAuxWire (l : ℕ) (s : BooleanCode) (i : Fin 4) : Fin (trialLocalWidth l s) :=
  ⟨xyzLocalFlag l s+i.val,by
    have := i.isLt
    unfold xyzLocalFlag trialLocalWidth trialScratchWidth
    omega⟩

private theorem localWitness_ne_aux {l : ℕ} (s : BooleanCode) (i : Fin l) (j : Fin 4) :
    xyzLocalWitnessEmb l s i≠xyzLocalAuxWire l s j := by
  intro hh
  have he := congrArg Fin.val hh
  change i.val+0=xyzLocalFlag l s+j.val at he
  have := i.isLt
  unfold xyzLocalFlag at he
  omega

private theorem localFlag_ne_record (l : ℕ) (s : BooleanCode) :
    xyzLocalFlagWire l s≠xyzLocalAuxWire l s 3 := by
  intro hh
  have he := congrArg Fin.val hh
  change xyzLocalFlag l s=xyzLocalFlag l s+3 at he
  omega

private noncomputable def xyzLocalFrame {l : ℕ} {s : BooleanCode} (base : Fin (trialLocalWidth l s) → Bool) :
    ((Fin l → Bool) × Bool × Bool) ↪ (Fin (trialLocalWidth l s) → Bool) :=
  readoutFrame (xyzLocalWitnessEmb l s) (xyzLocalFlagWire l s) (xyzLocalAuxWire l s 3)
    (fun i => localWitness_ne_aux s i 0) (fun i => localWitness_ne_aux s i 3)
    (localFlag_ne_record l s) base

private theorem xyzLocalFrame_reads {l : ℕ} {s : BooleanCode} (base : Fin (trialLocalWidth l s) → Bool)
    (z : (Fin l → Bool) × Bool × Bool) :
    xyzLocalReadout l s (xyzLocalFrame (l := l) (s := s) base z)=z.2.1 := by
  change readBit _ (xyzLocalFlagWire l s).val=_
  rw [readBit_fin]
  exact readoutFrame_flag .. 

set_option backward.isDefEq.respectTransparency false in
private theorem xyzLocalSeed_fair_effect (x : List Bool) (s : BooleanCode)
    (hs : s.2.length=xyzSelectionWidth x.length)
    (r : Fin (xyzLocalCoinWidth x.length) → Bool)
    (ha : ∀ z i, i<xyzSelectionWidth x.length →
      readBit (localSelectedBasis x s z r) (xyzLocalSelect x.length s+i)=false) :
    matrixPullback (xyzLocalSeedMatrix x s r) (basisReadout (xyzLocalReadout x.length s)) =
      ((1/2 : ℝ) : ℂ) • 1 := by
  let l := x.length
  let f := xyzLocalFlagWire l s
  let d := xyzLocalAuxWire l s 2
  let q := xyzLocalAuxWire l s 3
  let base := localSelectedBasis x s (fun _ => false) r
  let marked := Function.update base d true
  let ρ := xyzLocalFrame (l := l) (s := s) marked
  have hfr : f≠q := localFlag_ne_record l s
  have hfd : f≠d := by
    intro he
    have hh := congrArg Fin.val he
    change xyzLocalFlag l s=xyzLocalFlag l s+2 at hh
    omega
  have hRows (z : Fin l → Bool) (b c : Bool) :
      ρ (z,b,c)=Function.update (Function.update (Function.update (localSelectedBasis x s z r) d true) f b) q c := by
    change Function.update (Function.update (glue (xyzLocalWitnessEmb l s) z marked) f b) q c=_
    rw [show marked=Function.update base d true from rfl,glue_update_off _ _ _ _ _
      (fun i => localWitness_ne_aux s i 2),← localSelectedBasis_eq_glue]
  apply fairReadout_effect_of_columns (xyzLocalSeedMatrix x s r) ρ
    (xyzLocalReadout l s) (xyzLocalFrame_reads marked)
  intro j z
  let y := localSelectedBasis x s z r
  have hN : xyzLocalFlag l s+3<trialLocalWidth l s := by
    unfold xyzLocalFlag trialLocalWidth trialScratchWidth
    omega
  have hSel : xyzLocalSelect l s+xyzSelectionWidth l≤xyzLocalFlag l s := by
    unfold xyzLocalSelect xyzLocalFlag samplerWidth
    rw [show s.2.length=xyzSelectionWidth l from hs,Nat.add_assoc]
  have h₀ : readBit y (xyzLocalFlag l s)=false := localSelectedBasis_scratch_zero x s z r le_rfl
  have h₁ : readBit y (xyzLocalFlag l s+1)=false := localSelectedBasis_scratch_zero x s z r (Nat.le_add_right (xyzLocalFlag l s) 1)
  have h₂ : readBit y (xyzLocalFlag l s+2)=false := localSelectedBasis_scratch_zero x s z r (Nat.le_add_right (xyzLocalFlag l s) 2)
  have h₃ : readBit y (xyzLocalFlag l s+3)=false := localSelectedBasis_scratch_zero x s z r (Nat.le_add_right (xyzLocalFlag l s) 3)
  have hY₀ : y f=false := (readBit_fin y f).symm.trans h₀
  have hU : Function.update y f false=y := by simpa [hY₀] using Function.update_eq_self f y
  have hR₀ : ρ (z,false,false)=Function.update (Function.update y d true) q false := by
    rw [hRows,Function.update_comm (Ne.symm hfd),hU]
  have hR₂ : ρ (z,true,true)=Function.update (Function.update (Function.update y f true) d true) q true := by
    rw [hRows,Function.update_comm (Ne.symm hfd)]
  have hFlag (b c a : Bool) : Function.update (ρ (z,b,c)) f a=ρ (z,a,c) :=
    readoutFrame_update_flag _ _ _ _ _ _ _ _ _ _ _
  have hRead := xyzReadout_fair_ket (w := 0) (by unfold xyzLocalSelect; omega : 0+l≤xyzLocalSelect l s)
    hSel hN y h₀ h₁ h₂ h₃ (ha z)
  have hRead' : (xyzLocalReadoutCircuit l s).eval (ket y) =
      (1/2 : ℂ) • (ket (Function.update (Function.update y d true) q false) +
        ket (Function.update (Function.update (Function.update y d true) q false) f true) +
        (ket (Function.update (Function.update (Function.update (Function.update y f true) d true) q true) f false) -
         ket (Function.update (Function.update (Function.update y f true) d true) q true))) := hRead
  change ((xyzLocalReadoutCircuit l s).eval (ket y)).ofLp j=_
  rw [hRead',← hR₀,← hR₂,hFlag,hFlag]


private theorem xyzTermLabel_lt {n l : ℕ} (h : n≤l) (t : XYZPauliTerm n) (neg : Bool) {j : ℕ}
    (hj : xyzTermLabel l t neg=some j) : j<xyzSelectionWidth l := by
  rcases t with _|⟨i,p⟩|⟨i,p⟩
  · simp [xyzTermLabel] at hj
  · have hh := Option.some.inj hj
    change 2*(3*i.val+(axisNumber p).val)+neg.toNat=j at hh
    have hi := i.isLt
    have ha := (axisNumber p).isLt
    unfold xyzSelectionWidth
    cases neg <;> simp at hh <;> omega
  · have hh := Option.some.inj hj
    change 2*(3*l+3*i.val+(axisNumber p).val)+neg.toNat=j at hh
    have hi := i.isLt
    have ha := (axisNumber p).isLt
    unfold xyzSelectionWidth
    cases neg <;> simp at hh <;> omega

private theorem xyzTermLabel_layout {n l : ℕ} (h : n≤l) (t : XYZPauliTerm n) (neg : Bool) {j : ℕ}
    (hj : xyzTermLabel l t neg=some j) :
    let slot := j/2
    let bond := decide (slot<3*l)
    let address := if bond then slot else slot-3*l
    let site := address/3
    site<l ∧ (bond=true → site+1<l) ∧ slotAxis address=xyzTermAxis t ∧
      (site :: (if bond then [site+1] else []))=(xyzTermSites t).map Fin.val ∧
      decide (j%2≠0)=neg := by
  rcases t with _|⟨i,p⟩|⟨i,p⟩
  · simp [xyzTermLabel] at hj
  · have hh := Option.some.inj hj
    change 2*(3*i.val+(axisNumber p).val)+neg.toNat=j at hh
    let a := 3*i.val+(axisNumber p).val
    have hI := i.isLt
    have hP := (axisNumber p).isLt
    have hLo : a<3*l := by dsimp [a]; omega
    have ha : a/3=i.val := by dsimp [a]; omega
    have hHalf : j/2=a := by cases neg <;> dsimp only [a] <;> simp at hh <;> omega
    have hNeg : decide (j%2≠0)=neg := by cases neg <;> simp at hh <;> simp <;> omega
    dsimp only
    rw [hHalf]
    have hb : decide (a<3*l)=true := by simp [hLo]
    simp only [hb,ite_true,ha,xyzTermAxis,xyzTermSites,List.map_cons,List.map_nil]
    exact ⟨by omega,fun _ => by omega,slotAxis_physical i.val p,rfl,hNeg⟩
  · have hh := Option.some.inj hj
    change 2*(3*l+3*i.val+(axisNumber p).val)+neg.toNat=j at hh
    let a := 3*i.val+(axisNumber p).val
    have hI := i.isLt
    have hP := (axisNumber p).isLt
    have hLo : ¬3*l+a<3*l := by omega
    have ha : a/3=i.val := by dsimp [a]; omega
    have hHalf : j/2=3*l+a := by cases neg <;> dsimp only [a] <;> simp at hh <;> omega
    have hNeg : decide (j%2≠0)=neg := by cases neg <;> simp at hh <;> simp <;> omega
    dsimp only
    rw [hHalf]
    have hSub : 3*l+a-3*l=a := by omega
    have hb : decide (3*l+a<3*l)=false := by simp [hLo]
    simp only [hb,Bool.false_eq_true,ite_false,hSub,ha,xyzTermAxis,xyzTermSites,List.map_cons,List.map_nil]
    exact ⟨by omega,False.elim,slotAxis_physical i.val p,by trivial,hNeg⟩

private noncomputable def xyzReadoutCols {l : ℕ} {s : BooleanCode} (base : Fin (trialLocalWidth l s) → Bool) :
    ((Fin l → Bool) × Bool) ↪ (Fin (trialLocalWidth l s) → Bool) :=
  ⟨fun z => xyzLocalFrame (l := l) (s := s) base (z.1,z.2,false),fun x y h => by
    have he := (xyzLocalFrame (l := l) (s := s) base).injective h
    exact Prod.ext (congrArg (fun z : (Fin l → Bool) × Bool × Bool => z.1) he)
      (congrArg (fun z : (Fin l → Bool) × Bool × Bool => z.2.1) he)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem xyzLocalSeed_selected_effect (x : List Bool) (s : BooleanCode)
    (hs : s.2.length=xyzSelectionWidth x.length)
    (r : Fin (xyzLocalCoinWidth x.length) → Bool)
    {n : ℕ} (hn : n≤x.length) (t : XYZPauliTerm n) (neg : Bool) {j : ℕ}
    (hj : xyzTermLabel x.length t neg=some j)
    (ha : ∀ z, readBit (localSelectedBasis x s z r) (xyzLocalSelect x.length s+j)=true)
    (hUnique : ∀ z i, i<xyzSelectionWidth x.length → i≠j →
      readBit (localSelectedBasis x s z r) (xyzLocalSelect x.length s+i)=false) :
    matrixPullback (xyzLocalSeedMatrix x s r) (basisReadout (xyzLocalReadout x.length s)) =
      signedPauliTest (if neg then -1 else 1) (xyzPaddedPauli hn t) := by
  let l := x.length
  let f := xyzLocalFlagWire l s
  let d := xyzLocalWitnessEmb l s
  let e := xyzLocalAuxWire l s 1
  let q := xyzLocalAuxWire l s 3
  let base := localSelectedBasis x s (fun _ => false) r
  let ρ := xyzLocalFrame (l := l) (s := s) base
  let R := xyzReadoutCols (l := l) (s := s) base
  let ts := (xyzTermSites t).map (fun i => i.castLE hn)
  let p := xyzTermAxis t
  let out (z : Fin l → Bool) (i : Fin l) := if i∈ts then pauliColumnBit p (z i) else z i
  let α (z : Fin l → Bool) := (ts.map fun i => pauliColumnPhase p (z i)).prod
  have hj' := xyzTermLabel_lt hn t neg hj
  have hN : xyzLocalFlag l s+3<trialLocalWidth l s := by
    unfold xyzLocalFlag trialLocalWidth trialScratchWidth
    omega
  have hSel : xyzLocalSelect l s+xyzSelectionWidth l≤xyzLocalFlag l s := by
    unfold xyzLocalSelect xyzLocalFlag samplerWidth
    rw [show s.2.length=xyzSelectionWidth l from hs,Nat.add_assoc]
  have hw : 0+l≤xyzLocalSelect l s := by unfold xyzLocalSelect; omega
  have ⟨hSite,hBond,hAxis,hTs,hNeg⟩ := xyzTermLabel_layout hn t neg hj
  have hE : e≠f := by
    intro he
    have hh := congrArg Fin.val he
    change xyzLocalFlag l s+1=xyzLocalFlag l s at hh
    omega
  have hER : e≠q := by
    intro he
    have hh := congrArg Fin.val he
    change xyzLocalFlag l s+1=xyzLocalFlag l s+3 at hh
    omega
  have hBase : base e=false := by
    rw [← readBit_fin base e]
    exact localSelectedBasis_scratch_zero x s _ r (by change xyzLocalFlag l s≤xyzLocalFlag l s+1; omega)
  apply selectedReadout_effect_of_columns (xyzLocalSeedMatrix x s r) (xyzPaddedPauli hn t)
    (xyzPaddedPauli_Hermitian hn t) (xyzPaddedPauli_sq hn t) neg R (xyzLocalReadout l s)
    (fun z => xyzLocalFrame_reads base (z.1,z.2,false)) out α
  · intro y z
    exact xyzPaddedPauli_column hn t z y
  · intro j' z
    let y := localSelectedBasis x s z r
    have h₀ : readBit y (xyzLocalFlag l s)=false := localSelectedBasis_scratch_zero x s z r le_rfl
    have h₁ : readBit y (xyzLocalFlag l s+1)=false := localSelectedBasis_scratch_zero x s z r (Nat.le_add_right (xyzLocalFlag l s) 1)
    have h₂ : readBit y (xyzLocalFlag l s+2)=false := localSelectedBasis_scratch_zero x s z r (Nat.le_add_right (xyzLocalFlag l s) 2)
    have h₃ : readBit y (xyzLocalFlag l s+3)=false := localSelectedBasis_scratch_zero x s z r (Nat.le_add_right (xyzLocalFlag l s) 3)
    have hSeed : y=ρ (z,false,false) := by
      symm
      change Function.update (Function.update (glue d z base) f false) q false=y
      rw [← localSelectedBasis_eq_glue]
      have hF : y f=false := (readBit_fin y f).symm.trans h₀
      have hQ : y q=false := (readBit_fin y q).symm.trans h₃
      have hF' : Function.update y f false=y := by simpa [hF] using Function.update_eq_self f y
      have hQ' : Function.update y q false=y := by simpa [hQ] using Function.update_eq_self q y
      change Function.update (Function.update y f false) q false=y
      rw [hF',hQ']
    have hUpdate (v : Fin l → Bool) (b c a : Bool) :
        Function.update (ρ (v,b,c)) f a=ρ (v,a,c) :=
      readoutFrame_update_flag .. 
    have hSeed₁ : Function.update y f true=ρ (z,true,false) := by rw [hSeed,hUpdate]
    have hRead := xyzReadout_selected_ket hw hSel hN hj' y h₀ h₁ h₂ h₃ (ha z)
      (hUnique z) hSite hBond
    let bond := decide (j/2<3*l)
    let address := if bond then j/2 else j/2-3*l
    let site := address/3
    have hSi : site<l := hSite
    have hBo (hb : bond=true) : site+1<l := hBond hb
    let wires : List (Fin (trialLocalWidth l s)) := ⟨0+site,by
        have hFit : l≤trialLocalWidth l s := by unfold trialLocalWidth; omega
        omega⟩ :: (if hb : bond then [⟨0+site+1,by
        have hFit : l≤trialLocalWidth l s := by unfold trialLocalWidth; omega
        have := hBo hb
        omega⟩] else [])
    have hWires : wires=ts.map d := by
      apply (List.map_inj_right (f := Fin.val) (by intro a b h; exact Fin.ext h)).mp
      change wires.map Fin.val=(ts.map d).map Fin.val
      have hL : wires.map Fin.val = site :: (if bond then [site+1] else []) := by
        by_cases hb : bond=true <;> simp [wires,hb]
      rw [hL,hTs]
      dsimp only [ts]
      rw [List.map_map,List.map_map]
      rfl
    have heval := phasePauliWordAction_frame d f q e (fun i => localWitness_ne_aux s i 0)
      (fun i => localWitness_ne_aux s i 3) (localFlag_ne_record l s) (fun i => localWitness_ne_aux s i 1)
      hE hER base hBase p ts ((xyzTermSites_nodup t).map (fun _ _ h => Fin.ext (congrArg (fun z : Fin l => z.val) h))) z true false
    have hPhase : (phasePauliWordAction e p wires (Function.update (Function.update y f true) e true)).1=α z := by
      rw [hWires,hSeed₁]
      exact heval.1
    have hBasis : Function.update (phasePauliWordAction e p wires
          (Function.update (Function.update y f true) e true)).2 e false = ρ (out z,true,false) := by
      rw [hWires,hSeed₁]
      exact heval.2
    have hSign : (if j%2=0 then (1:ℂ) else -1)=(if neg then -1 else 1) := by
      rw [← hNeg]
      by_cases hh : j%2=0 <;> simp [hh]
    have hRead' : (xyzLocalReadoutCircuit l s).eval (ket y) =
        (1/2 : ℂ) • (ket y + ket (Function.update y f true) +
          ((if j%2=0 then 1 else -1) *
            (phasePauliWordAction e (slotAxis address) wires
              (Function.update (Function.update y f true) e true)).1) •
            (ket (Function.update (Function.update
              (phasePauliWordAction e (slotAxis address) wires
                (Function.update (Function.update y f true) e true)).2 e false) f false) -
              ket (Function.update (phasePauliWordAction e (slotAxis address) wires
                (Function.update (Function.update y f true) e true)).2 e false))) :=
      hRead
    unfold xyzLocalSeedMatrix
    change (((xyzLocalReadoutCircuit l s).eval (ket y)).ofLp j')=_
    rw [hRead',hAxis,hPhase,hBasis,hSign,hSeed₁,hSeed,hUpdate]
    rfl


private def xyzPaddingLinear (ι β : Type*) [DecidableEq β] :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix (ι × β) (ι × β) ℂ where
  toFun := xyzPaddedEffect
  map_add' A B := by
    ext x y : 1
    change (if x.2=y.2 then (A x.1 y.1+B x.1 y.1) else 0) =
      (if x.2=y.2 then A x.1 y.1 else 0)+(if x.2=y.2 then B x.1 y.1 else 0)
    split_ifs <;> simp
  map_smul' c A := by
    ext x y : 1
    change (if x.2=y.2 then c*A x.1 y.1 else 0)=c*(if x.2=y.2 then A x.1 y.1 else 0)
    split_ifs <;> simp

private def xyzLocalPaddingLinear {n l : ℕ} (h : n≤l) :
    Matrix (SpinConfig 2 n) (SpinConfig 2 n) ℂ →ₗ[ℂ] Matrix (Fin l → Bool) (Fin l → Bool) ℂ :=
  let e := (xyzLocalSplit h).symm
  (Matrix.reindexLinearEquiv ℂ ℂ e e).toLinearMap.comp (xyzPaddingLinear (SpinConfig 2 n) (Fin (l-n) → Bool))

private theorem xyzLocalPaddingLinear_one {n l : ℕ} (h : n≤l) :
    xyzLocalPaddingLinear h 1=1 := by
  let e := (xyzLocalSplit h).symm
  change Matrix.reindexLinearEquiv ℂ ℂ e e
    (xyzPaddedEffect (β := Fin (l-n) → Bool) (1 : Matrix (SpinConfig 2 n) (SpinConfig 2 n) ℂ))=1
  rw [xyzPaddedEffect_one,Matrix.reindexLinearEquiv_one]

private theorem xyzLocalPaddingLinear_pauli {n l : ℕ} (h : n≤l) (t : XYZPauliTerm n) :
    xyzLocalPaddingLinear h (pauliWord (xyzTermWord t))=xyzPaddedPauli h t := rfl

private theorem xyzLocalPaddingLinear_test {n l : ℕ} (h : n≤l) (t : XYZPauliTerm n) (sign : ℝ) :
    xyzLocalPaddingLinear h (signedPauliTest sign (pauliWord (xyzTermWord t))) =
      signedPauliTest sign (xyzPaddedPauli h t) := by
  simp only [signedPauliTest,map_sub,map_smul,xyzLocalPaddingLinear_one,xyzLocalPaddingLinear_pauli]

private theorem ofBits_coinWord {k : ℕ} (r : Fin k → Bool) :
    ofBits (List.ofFn r)=(Cslib.BitString.equivFin k r).val :=
  (Cslib.BitString.lsbValue_eq_foldr_bit (List.ofFn r)).symm.trans
    (Cslib.BitString.lsbValue_ofFn r)

/-- Every coin seed of the assembled verifier implements the exact grid
point effect on the physical witness, tensored with spectator identity. -/
theorem xyzLocalAcceptance_eq_ideal {x : OpenXYZInput} {n : ℕ} {H : RationalXYZChain n} {a b : ℚ}
    (h : OpenXYZValid x H a b) :
    let l := (encOpenXYZBits x).length
    xyzLocalAcceptance x=xyzLocalPaddingLinear h.sites_le_bits
      (xyzRuntimeEffect (H.onMesh l) (xyzSelectorBits l)) := by
  intro l
  let s := (selectorCircuit l).code
  let p := xyzLocalCoinWidth l
  let D := H.onMesh l
  have hs : s.2.length=xyzSelectionWidth l := by simp [s,Cslib.Circuits.Circuit.code]
  rw [xyzLocalAcceptance_eq_seedAverage,xyzRuntimeEffect_eq_grid,map_smul,map_sum]
  apply congrArg (fun A : Matrix (Fin l → Bool) (Fin l → Bool) ℂ =>
    ((2 ^ p : ℕ) : ℂ)⁻¹ • A)
  apply Finset.sum_congr rfl
  intro r _
  let streams := xyzCoinPair (xyzSelectorBits l) l r
  let wa := List.ofFn streams.1
  let wb := List.ofFn streams.2
  let slot := (xyzCoinGrid (xyzSelectorBits l) l r).1.val
  let num := (xyzCoinGrid (xyzSelectorBits l) l r).2.val
  have hs₁ : wa.length=xyzSelectorBits l := List.length_ofFn
  have hs₂ : wb.length=l := List.length_ofFn
  have hw : List.ofFn r=wa++wb := (xyzCoinPair_words r).symm
  have hSlot : ofBits wa=slot := ofBits_coinWord streams.1
  have hNum : ofBits wb=num := ofBits_coinWord streams.2
  let u := ((num : ℚ)/(2 : ℚ)^l)
  let sel := xyzLocalSelect l s
  have hLabel (w : Fin l → Bool) (j : Fin (xyzSelectionWidth l)) :
      readBit (localSelectedBasis (encOpenXYZBits x) s w r) (sel+j.val) =
        selectorRow l (xyzValues H a b) slot u j.val := by
    have hh := localSelectedBasis_label x wa wb hs₁ hs₂ w r hw j
    rw [hSlot,hNum,h.2.1] at hh
    exact hh
  have hIff (j : ℕ) :
      selectorRow l (xyzValues H a b) slot u j=true ↔
      ∃ (t : XYZPauliTerm n) (neg : Bool), xyzTermLabel l t neg=some j ∧
        xyzGridChoice D slot num=some (t,neg) := selectorRow_grid_iff h slot num j
  change matrixPullback (xyzLocalSeedMatrix (encOpenXYZBits x) s r)
    (basisReadout (xyzLocalReadout l s))=xyzLocalPaddingLinear h.sites_le_bits
      (xyzGridPointEffect D slot num)
  unfold xyzGridPointEffect
  cases hChoice : xyzGridChoice D slot num with
  | none =>
    rw [map_smul,xyzLocalPaddingLinear_one]
    apply xyzLocalSeed_fair_effect (encOpenXYZBits x) s hs r
    intro w j hj
    rw [hLabel w ⟨j,hj⟩]
    cases hb : selectorRow l (xyzValues H a b) slot u j
    · rfl
    · obtain ⟨t,neg,_,hC⟩ := (hIff j).mp hb
      rw [hChoice] at hC
      contradiction
  | some t =>
    obtain ⟨t,neg⟩ := t
    have hTerm : ∃ j, xyzTermLabel l t neg=some j := by
      rcases t with _|_|_
      · exact (xyzGridChoice_nonscalar h hChoice).elim
      · exact ⟨_,rfl⟩
      · exact ⟨_,rfl⟩
    obtain ⟨j,hj⟩ := hTerm
    have hj' := xyzTermLabel_lt h.sites_le_bits t neg hj
    have hOn : selectorRow l (xyzValues H a b) slot u j=true :=
      (hIff j).mpr ⟨t,neg,hj,hChoice⟩
    rw [xyzLocalPaddingLinear_test]
    apply xyzLocalSeed_selected_effect (encOpenXYZBits x) s hs r h.sites_le_bits t neg hj
    · intro w
      exact (hLabel w ⟨j,hj'⟩).trans hOn
    · intro w i hi hne
      rw [hLabel w ⟨i,hi⟩]
      cases he : selectorRow l (xyzValues H a b) slot u i
      · rfl
      · have hNon : 0≤u := by dsimp [u]; positivity
        exact (hne (selectorRow_unique hNon he hOn)).elim

set_option backward.isDefEq.respectTransparency false in
/-- Acceptance of the native verifier, expressed as the amplified physical
effect on the actual witness and its spectator wires. -/
theorem openXYZPhaseVerifier_acceptProb_ideal {x : OpenXYZInput} {n : ℕ} {H : RationalXYZChain n} {a b : ℚ}
    (h : OpenXYZValid x H a b)
    (v : Qubits (openXYZPhaseVerifier.witnessLength (encOpenXYZBits x).length)) :
    let l := (encOpenXYZBits x).length
    let m := openXYZRoundsForLength l
    let T := dyadicVerifierThreshold m (xyzSlotNormalization l) a b
    let e := (xyzWitnessRounds m l).trans (xyzGroupedPadding (xyzLocalSplit h.sites_le_bits) m)
    openXYZPhaseVerifier.acceptProb (encOpenXYZBits x) v =
      xyzPaddedAcceptance (repeatedTestAcceptance (xyzRuntimeEffect (H.onMesh l) (xyzSelectorBits l)) m T)
        (v.ofLp ∘ e.symm) := by
  intro l m T e
  let ψ : (Fin (m*l) → Bool) → ℂ := v.ofLp
  rw [openXYZPhaseVerifier_effect h]
  change rayleigh (openXYZPhaseWitnessEffect x a b) ψ=_
  have hTrials : openXYZPhaseWitnessEffect x a b =
      Matrix.reindex (xyzWitnessRounds m l).symm (xyzWitnessRounds m l).symm
        (repeatedTestAcceptance (xyzLocalAcceptance x) m T) :=
    openXYZPhaseWitnessEffect_parallel x a b
  rw [congrArg (fun A : Matrix (Fin (m*l) → Bool) (Fin (m*l) → Bool) ℂ => rayleigh A ψ) hTrials,
    rayleigh_reindex (xyzWitnessRounds m l).symm _ ψ,xyzLocalAcceptance_eq_ideal h]
  change rayleigh (repeatedTestAcceptance
      (Matrix.reindex (xyzLocalSplit h.sites_le_bits).symm (xyzLocalSplit h.sites_le_bits).symm
        (xyzPaddedEffect (β := Fin (l-n) → Bool) (xyzRuntimeEffect (H.onMesh l) (xyzSelectorBits l)))) m T)
      (ψ ∘ (xyzWitnessRounds m l).symm)=_
  rw [repeatedTestAcceptance_padded,rayleigh_reindex,xyzPaddedEffect_rayleigh]
  rfl

/-- The runtime selector, Pauli readout and counter decide precisely the
original `openXYZ` promise problem under its Cslib binary encoding. -/
theorem openXYZUniformVerifier_isQMAVerifier :
    cslibOpenXYZ.IsQMAVerifier encOpenXYZBits (fun _ => 2/3) (fun _ => 1/3) openXYZUniformVerifier := by
  apply openXYZPhaseVerifier.realify_isQMAVerifier encOpenXYZBits cslibOpenXYZ
  intro x
  constructor
  · rintro ⟨n,H,a,b,h,hY⟩
    let l := (encOpenXYZBits x).length
    let m := openXYZRoundsForLength l
    let e := (xyzWitnessRounds m l).trans (xyzGroupedPadding (xyzLocalSplit h.sites_le_bits) m)
    have hBounds := xyzRuntimeEffect_qubit_promises_of_equiv h (fun _ _ => false) e
    obtain ⟨v,hv,hYes⟩ := hBounds.1 hY
    exact ⟨v,hv,(openXYZPhaseVerifier_acceptProb_ideal h v).symm ▸ hYes⟩
  · rintro ⟨n,H,a,b,h,hN⟩ v hv
    let l := (encOpenXYZBits x).length
    let m := openXYZRoundsForLength l
    let e := (xyzWitnessRounds m l).trans (xyzGroupedPadding (xyzLocalSplit h.sites_le_bits) m)
    have hBounds := xyzRuntimeEffect_qubit_promises_of_equiv h (fun _ _ => false) e
    rw [openXYZPhaseVerifier_acceptProb_ideal h v]
    exact hBounds.2 hN v hv

theorem cslibOpenXYZ_mem_PromiseQMA :
    cslibOpenXYZ ∈ Cslib.Complexity.PromiseQMA (fun _ => 2/3) (fun _ => 1/3) encOpenXYZBits :=
  ⟨openXYZUniformVerifier,openXYZUniformVerifier_isQMAVerifier⟩

/-- Part I, in the Cslib Frontier definition of PromiseQMA-completeness. -/
theorem openXYZ_is_PromiseQMAComplete : OpenXYZIsPromiseQMAComplete :=
  openXYZ_complete_iff_mem.mpr cslibOpenXYZ_mem_PromiseQMA


end QMA1D.PromiseStatement

import QMA1D.BinaryGCD
import QMA1D.BinaryDivisionMachine
import QMA1D.TuringMachineStage
import Mathlib.Data.Fintype.Sum

/-! Euclid's algorithm with two words of the same width interleaved as columns. -/

namespace QMA1D

private def pairWithRemainder : List Bool → List Bool → List (Bool × Bool)
  | [], _ => []
  | a::as, bs => (a,bs.head?.getD false)::pairWithRemainder as bs.tail

private theorem pairWithRemainder_eq (a b : List Bool) :
    pairWithRemainder a b = binaryPadColumns a (b.take a.length) := by
  induction a generalizing b with
  | nil => simp [pairWithRemainder,binaryPadColumns]
  | cons a as ih =>
    cases b with
    | nil =>
      simp [pairWithRemainder,binaryPadColumns,ih]
      cases as <;> rfl
    | cons b bs => simp [pairWithRemainder,binaryPadColumns,ih]

private theorem pairWithRemainder_fst (a b : List Bool) :
    (pairWithRemainder a b).map Prod.fst = a := by
  induction a generalizing b with
  | nil => rfl
  | cons a as ih => simp only [pairWithRemainder,List.map_cons,ih]

private theorem pairWithRemainder_length (a b : List Bool) :
    (pairWithRemainder a b).length = a.length := by
  simpa only [List.length_map] using congrArg List.length (pairWithRemainder_fst a b)

private def gcdLeft (xs : List (Bool × Bool)) : ℕ := binaryValueLE (xs.map Prod.fst)
private def gcdRight (xs : List (Bool × Bool)) : ℕ := binaryValueLE (xs.map Prod.snd)

private def gcdNext (xs : List (Bool × Bool)) : List (Bool × Bool) :=
  let a := xs.map Prod.fst
  let b := xs.map Prod.snd
  pairWithRemainder b (binaryDivideColumns b a).remainder

private theorem gcdNext_length (xs : List (Bool × Bool)) :
    (gcdNext xs).length=xs.length := by
  simp only [gcdNext,pairWithRemainder_length,List.length_map]

private theorem gcdNext_left (xs : List (Bool × Bool)) : gcdLeft (gcdNext xs)=gcdRight xs := by
  rw [gcdLeft,gcdNext,pairWithRemainder_fst]
  rfl

private theorem gcdRight_lt (xs : List (Bool × Bool)) : gcdRight xs<2^xs.length := by
  simpa only [gcdRight,List.length_map] using binaryValueLE_lt_radix (xs.map Prod.snd)

private theorem gcdNext_right (xs : List (Bool × Bool)) (h : 0<gcdRight xs) :
    gcdRight (gcdNext xs)=gcdLeft xs%gcdRight xs := by
  let a := xs.map Prod.fst
  let b := xs.map Prod.snd
  let d := binaryDivideColumns b a
  change binaryValueLE ((pairWithRemainder b d.remainder).map Prod.snd)=_
  rw [pairWithRemainder_eq,(binaryPadColumns_value b _).2]
  rw [binaryValueLE_take _ _ ((binaryDivideColumns_spec a b h).2.trans (binaryValueLE_lt_radix b))]
  exact binaryDivideColumns_remainder a b h

private theorem gcdNext_gcd (xs : List (Bool × Bool)) (h : 0<gcdRight xs) :
    (gcdLeft (gcdNext xs)).gcd (gcdRight (gcdNext xs))=(gcdLeft xs).gcd (gcdRight xs) := by
  rw [gcdNext_left,gcdNext_right _ h,← gcd_mod_right]

private theorem gcdTwo_lt (xs : List (Bool × Bool)) (h : 0<gcdRight xs) (h' : 0<gcdRight (gcdNext xs)) :
    2*gcdRight (gcdNext (gcdNext xs))<gcdRight xs := by
  rw [gcdNext_right _ h',gcdNext_left]
  refine euclid_two_step_lt h _ ?_ h'
  rw [gcdNext_right _ h]
  exact Nat.mod_lt _ h

/-- Two remainder steps per unit of fuel, retaining the original column width. -/
def binaryPairedGCD : ℕ → List (Bool × Bool) → List Bool
  | 0, xs => xs.map Prod.fst
  | f+1, xs =>
    if binaryZero (xs.map Prod.snd) then xs.map Prod.fst
    else
      let ys := gcdNext xs
      if binaryZero (ys.map Prod.snd) then ys.map Prod.fst
      else binaryPairedGCD f (gcdNext ys)

theorem binaryPairedGCD_value (f : ℕ) (xs : List (Bool × Bool)) (hf : gcdRight xs<2^f) :
    binaryValueLE (binaryPairedGCD f xs)=(gcdLeft xs).gcd (gcdRight xs) := by
  induction f generalizing xs with
  | zero =>
    have hz : gcdRight xs=0 := by simpa using hf
    rw [binaryPairedGCD,hz,Nat.gcd_zero_right]
    rfl
  | succ f ih =>
    rw [binaryPairedGCD]
    by_cases h : binaryZero (xs.map Prod.snd)=true
    · have h₀ : gcdRight xs=0 := (binaryZero_spec _).mp h
      rw [if_pos h,h₀,Nat.gcd_zero_right]
      rfl
    · have h₀ : 0<gcdRight xs := Nat.pos_of_ne_zero (fun he => h ((binaryZero_spec _).mpr he))
      let ys := gcdNext xs
      rw [if_neg h]
      change binaryValueLE (if binaryZero (ys.map Prod.snd) then ys.map Prod.fst else binaryPairedGCD f (gcdNext ys))=_
      rw [← gcdNext_gcd _ h₀]
      by_cases h' : binaryZero (ys.map Prod.snd)=true
      · have hz : gcdRight ys=0 := (binaryZero_spec _).mp h'
        rw [if_pos h',hz,Nat.gcd_zero_right]
        rfl
      · have h₁ : 0<gcdRight ys := Nat.pos_of_ne_zero (fun he => h' ((binaryZero_spec _).mpr he))
        have hdec : 2*gcdRight (gcdNext ys)<gcdRight xs := gcdTwo_lt xs h₀ h₁
        rw [pow_succ] at hf
        rw [if_neg h',ih _ (by change 2^f*2>gcdRight xs at hf; omega),gcdNext_gcd _ h₁]

def binaryPairedGCDWord (xs : List (Bool × Bool)) : List Bool :=
  binaryPairedGCD xs.length xs

theorem binaryPairedGCDWord_length (xs : List (Bool × Bool)) :
    (binaryPairedGCDWord xs).length=xs.length := by
  have aux (n : ℕ) (ps : List (Bool × Bool)) : (binaryPairedGCD n ps).length=ps.length := by
    induction n generalizing ps with
    | zero => exact List.length_map _
    | succ n ih =>
      rw [binaryPairedGCD]
      split
      · exact List.length_map _
      · dsimp only
        split
        · rw [List.length_map,gcdNext_length]
        · rw [ih,gcdNext_length,gcdNext_length]
  exact aux _ _

theorem binaryPairedGCDWord_value (xs : List (Bool × Bool)) :
    binaryValueLE (binaryPairedGCDWord xs) =
      (binaryValueLE (xs.map Prod.fst)).gcd (binaryValueLE (xs.map Prod.snd)) :=
  binaryPairedGCD_value _ _ (gcdRight_lt _)


open Turing StateTransition

private inductive GCDStack
  | pairs | reversePairs | savedDivisor | remainder | output
  deriving DecidableEq

private inductive GCDLabel
  | scan | loadDivision | skipQuotient | reverseRemainder | pairRemainder
  | clearRemainder | restorePairs | emit
  deriving DecidableEq

private instance : Fintype GCDStack :=
  ⟨{.pairs,.reversePairs,.savedDivisor,.remainder,.output},by intro k; cases k <;> decide⟩

private instance : Fintype GCDLabel :=
  ⟨{.scan,.loadDivision,.skipQuotient,.reverseRemainder,.pairRemainder,
    .clearRemainder,.restorePairs,.emit},by intro l; cases l <;> decide⟩

private abbrev gcdLocalAlphabet : GCDStack → Type
  | .pairs | .reversePairs => Bool × Bool
  | _ => Bool

private abbrev GCDState := Option (Bool × Bool) × Option Bool × Option (Option Bool) × Bool

private def gcdBlank : GCDState := (none,none,none,false)

private abbrev gcdAlphabet := machineStageAlphabet binaryDivisionMachine.Γ gcdLocalAlphabet
private abbrev GCDControl := binaryDivisionMachine.Λ ⊕ GCDLabel
private abbrev GCDBankState := binaryDivisionMachine.σ × GCDState
private abbrev GCDStmt := TM2.Stmt gcdAlphabet GCDControl GCDBankState

private def gcdGoto (l : GCDLabel) : GCDStmt :=
  .load (fun s => (s.1,gcdBlank)) (.goto (fun _ => .inr l))

private def gcdReadPair (k : GCDStack) (read : gcdLocalAlphabet k → Bool × Bool)
    (action : (GCDBankState → Bool × Bool) → GCDStmt) (done : GCDStmt) : GCDStmt :=
  .pop (.inr k) (fun s a => (s.1,(a.map read,none,none,s.2.2.2.2))) <|
    .branch (fun s => s.2.1.isSome)
      (action (fun s => s.2.1.getD (false,false))) done

private def gcdReadRemainder (action : GCDStmt) (done : GCDStmt) : GCDStmt :=
  .pop (.inl binaryDivisionMachine.k₁) (fun s a => (s.1,(none,none,a,false))) <|
    .branch (fun s => (s.2.2.2.1.bind id).isSome) action done

private def gcdController : GCDLabel → GCDStmt
  | .scan =>
    gcdReadPair .pairs id
      (fun p => .push (.inr .reversePairs) p <|
        .load (fun s => (s.1,(none,none,none,s.2.2.2.2 || (p s).2))) (.goto (fun _ => .inr .scan)))
      (.branch (fun s => s.2.2.2.2) (gcdGoto .loadDivision) (gcdGoto .emit))
  | .loadDivision =>
    gcdReadPair .reversePairs id
      (fun p => .push (.inl binaryDivisionMachine.k₀) p <|
        .push (.inr .savedDivisor) (fun s => (p s).2) (gcdGoto .loadDivision))
      (.load (fun _ => (binaryDivisionMachine.initialState,gcdBlank))
        (.goto (fun _ => .inl binaryDivisionMachine.main)))
  | .skipQuotient => gcdReadRemainder (gcdGoto .skipQuotient) (gcdGoto .reverseRemainder)
  | .reverseRemainder =>
    gcdReadRemainder
      (.push (.inr .remainder) (fun s => (s.2.2.2.1.bind id).getD false) (gcdGoto .reverseRemainder))
      (gcdGoto .pairRemainder)
  | .pairRemainder =>
    .pop (.inr .savedDivisor) (fun s a => (s.1,(none,a,none,false))) <|
      .branch (fun s => s.2.2.1.isSome)
        (.pop (.inr .remainder) (fun s b => (s.1,(none,s.2.2.1,b.map some,false))) <|
          .push (.inr .reversePairs)
            (fun s => (s.2.2.1.getD false,(s.2.2.2.1.bind id).getD false)) (gcdGoto .pairRemainder))
        (gcdGoto .clearRemainder)
  | .clearRemainder =>
    .pop (.inr .remainder) (fun s b => (s.1,(none,b,none,false))) <|
      .branch (fun s => s.2.2.1.isSome) (gcdGoto .clearRemainder) (gcdGoto .restorePairs)
  | .restorePairs =>
    gcdReadPair .reversePairs id (fun p => .push (.inr .pairs) p (gcdGoto .restorePairs))
      (gcdGoto .scan)
  | .emit =>
    gcdReadPair .reversePairs id
      (fun p => .push (.inr .output) (fun s => (p s).1) (gcdGoto .emit))
      (.load (fun _ => (binaryDivisionMachine.initialState,gcdBlank)) .halt)

private def gcdMachine : FinTM2 where
  K := binaryDivisionMachine.K ⊕ GCDStack
  k₀ := .inr .pairs
  k₁ := .inr .output
  Γ := gcdAlphabet
  Λ := GCDControl
  main := .inr .scan
  σ := GCDBankState
  initialState := (binaryDivisionMachine.initialState,gcdBlank)
  kFin := by letI := binaryDivisionMachine.kFin; infer_instance
  ΛFin := by letI := binaryDivisionMachine.ΛFin; infer_instance
  σFin := by letI := binaryDivisionMachine.σFin; infer_instance
  Γk₀Fin := inferInstanceAs (Fintype (Bool × Bool))
  m
    | .inl l => machineStageStatement Sum.inl (.inr .skipQuotient) (binaryDivisionMachine.m l)
    | .inr l => gcdController l

private structure GCDData where
  pairs : List (Bool × Bool) := []
  reversePairs : List (Bool × Bool) := []
  savedDivisor : List Bool := []
  remainder : List Bool := []
  output : List Bool := []

private def gcdBank (x : GCDData) : ∀ k, List (gcdLocalAlphabet k)
  | .pairs => x.pairs
  | .reversePairs => x.reversePairs
  | .savedDivisor => x.savedDivisor
  | .remainder => x.remainder
  | .output => x.output

private def gcdCfg (l : Option GCDControl) (x : GCDData) (seen : Bool := false)
    (A : ∀ k, List (binaryDivisionMachine.Γ k) := fun _ => []) : gcdMachine.Cfg where
  l := l
  var := (binaryDivisionMachine.initialState,(none,none,none,seen))
  stk := machineStageStacks A (gcdBank x)

private def gcdAt (l : GCDLabel) (x : GCDData) (seen : Bool := false)
    (A : ∀ k, List (binaryDivisionMachine.Γ k) := fun _ => []) : gcdMachine.Cfg :=
  gcdCfg (some (.inr l)) x seen A

private def gcdStep {a b : gcdMachine.Cfg} (h : gcdMachine.step a=some b) :
    EvalsToInTime gcdMachine.step a (some b) 1 :=
  ⟨⟨1,by change gcdMachine.step a=some b; exact h⟩,le_rfl⟩

private def gcdRelax {a b : gcdMachine.Cfg} {s t : ℕ}
    (h : EvalsToInTime gcdMachine.step a (some b) s) (h' : s≤t) :
    EvalsToInTime gcdMachine.step a (some b) t :=
  ⟨h.toEvalsTo,h.steps_le_m.trans h'⟩

private def gcdSequence {a b c : gcdMachine.Cfg} {s t : ℕ}
    (h₁ : EvalsToInTime gcdMachine.step a (some b) s)
    (h₂ : EvalsToInTime gcdMachine.step b (some c) t) :
    EvalsToInTime gcdMachine.step a (some c) (s+t) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ h₁ h₂

private def gcdScan_runs (x : GCDData) (xs acc : List (Bool × Bool)) (seen : Bool) :
    EvalsToInTime gcdMachine.step (gcdAt .scan {x with pairs:=xs,reversePairs:=acc} seen)
      (some (gcdAt (if seen || xs.any Prod.snd then .loadDivision else .emit)
        {x with pairs:=[],reversePairs:=xs.reverse++acc})) (xs.length+1) := by
  induction xs generalizing acc seen with
  | nil =>
    apply gcdStep
    cases seen <;>
      refine congrArg (fun A : ∀ k, List (gcdAlphabet k) => some
        ({l:=some (.inr _),var:=gcdMachine.initialState,stk:=A} : gcdMachine.Cfg)) ?_
    all_goals
      funext k
      rcases k with k|k
      · rfl
      · cases k <;> rfl
  | cons a xs ih =>
    have h : gcdMachine.step (gcdAt .scan {x with pairs:=a::xs,reversePairs:=acc} seen) =
        some (gcdAt .scan {x with pairs:=xs,reversePairs:=a::acc} (seen || a.2)) := by
      refine congrArg (fun A : ∀ k, List (gcdAlphabet k) => some
        ({l:=some (.inr .scan),var:=(binaryDivisionMachine.initialState,(none,none,none,seen || a.2)),
          stk:=A} : gcdMachine.Cfg)) ?_
      funext k
      rcases k with k|k
      · rfl
      · cases k <;> rfl
    have hlabel : (seen || (a::xs).any Prod.snd)=((seen || a.2) || xs.any Prod.snd) := by
      rw [List.any_cons,Bool.or_assoc]
    rw [hlabel]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact gcdRelax (gcdSequence (gcdStep h) (ih (a::acc) (seen || a.2))) (by omega)

private theorem gcdSeen_not_zero (xs : List (Bool × Bool)) :
    xs.any Prod.snd = !binaryZero (xs.map Prod.snd) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.any_cons,List.map_cons,binaryZero,List.all_cons, Bool.not_and, Bool.not_not, ih]


private def gcdDividerIn (xs : List (Bool × Bool)) :=
  (initList binaryDivisionMachine xs).stk

private def gcdDividerOut (xs : List (Option Bool)) :=
  (haltList binaryDivisionMachine xs).stk

private def gcdCall (x : GCDData) (xs : List (Bool × Bool)) : gcdMachine.Cfg :=
  machineStageCfg Sum.inl (.inr .skipQuotient) gcdBlank (gcdBank x) (initList binaryDivisionMachine xs)

private theorem gcdDividerIn_nil : gcdDividerIn [] = fun _ => [] := by
  funext k
  cases k <;> rfl

private theorem gcdDividerOut_nil : gcdDividerOut [] = fun _ => [] := by
  funext k
  cases k <;> rfl

private noncomputable def gcdDivision_runs (x : GCDData) (xs : List (Bool × Bool)) :
    EvalsToInTime gcdMachine.step (gcdCall x xs)
      (some (gcdAt .skipQuotient x false (gcdDividerOut (binaryDivisionColumnsWord xs))))
      (32*(xs.length+1)^2) := by
  have he := binaryDivisionColumns_polytime.outputsFun xs
  change TM2OutputsInTime binaryDivisionMachine (xs.map id)
      (some ((binaryDivisionColumnsWord xs).map id))
      ((32*(Polynomial.X+1)^2 : Polynomial ℕ).eval xs.length) at he
  simp only [List.map_id_fun,id,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,TM2OutputsInTime] at he
  exact machineStage_runs Sum.inl (.inr .skipQuotient) binaryDivisionMachine.m gcdMachine.m
    (fun _ => rfl) gcdBlank (gcdBank x) _ _ _ he

private def gcdLoad_runs (x : GCDData) (rev pending : List (Bool × Bool)) (b : List Bool) :
    EvalsToInTime gcdMachine.step
      (gcdAt .loadDivision {x with reversePairs:=rev,savedDivisor:=b} false (gcdDividerIn pending))
      (some (gcdCall {x with reversePairs:=[],savedDivisor:=(rev.map Prod.snd).reverse++b}
        (rev.reverse++pending))) (rev.length+1) := by
  induction rev generalizing pending b with
  | nil =>
    apply gcdStep
    refine congrArg (fun A : ∀ k, List (gcdAlphabet k) => some
      ({l:=some (.inl binaryDivisionMachine.main),var:=gcdMachine.initialState,stk:=A} : gcdMachine.Cfg)) ?_
    funext k
    rcases k with k|k
    · cases k <;> rfl
    · cases k <;> rfl
  | cons a rev ih =>
    have h : gcdMachine.step
        (gcdAt .loadDivision {x with reversePairs:=a::rev,savedDivisor:=b} false (gcdDividerIn pending)) =
        some (gcdAt .loadDivision {x with reversePairs:=rev,savedDivisor:=a.2::b} false
          (gcdDividerIn (a::pending))) := by
      refine congrArg (fun A : ∀ k, List (gcdAlphabet k) => some
        ({l:=some (.inr .loadDivision),var:=gcdMachine.initialState,stk:=A} : gcdMachine.Cfg)) ?_
      funext k
      rcases k with k|k
      · cases k <;> rfl
      · cases k <;> rfl
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_comm 1] using gcdSequence (gcdStep h) (ih (a::pending) (a.2::b))

private def gcdSkip_runs (x : GCDData) (q : List Bool) (remaining : List (Option Bool)) :
    EvalsToInTime gcdMachine.step (gcdAt .skipQuotient x false (gcdDividerOut (q.map some++none::remaining)))
      (some (gcdAt .reverseRemainder x false (gcdDividerOut remaining))) (q.length+1) := by
  induction q with
  | nil =>
    apply gcdStep
    refine congrArg (fun A : ∀ k, List (gcdAlphabet k) => some
      ({l:=some (.inr .reverseRemainder),var:=gcdMachine.initialState,stk:=A} : gcdMachine.Cfg)) ?_
    funext k
    rcases k with k|k
    · cases k <;> rfl
    · cases k <;> rfl
  | cons a q ih =>
    have h : gcdMachine.step (gcdAt .skipQuotient x false (gcdDividerOut ((a::q).map some++none::remaining))) =
        some (gcdAt .skipQuotient x false (gcdDividerOut (q.map some++none::remaining))) := by
      refine congrArg (fun A : ∀ k, List (gcdAlphabet k) => some
        ({l:=some (.inr .skipQuotient),var:=gcdMachine.initialState,stk:=A} : gcdMachine.Cfg)) ?_
      funext k
      rcases k with k|k
      · cases k <;> rfl
      · cases k <;> rfl
    simpa only [List.length_cons,Nat.add_comm 1] using gcdSequence (gcdStep h) ih

private def gcdReverse_runs (x : GCDData) (msb acc : List Bool) :
    EvalsToInTime gcdMachine.step (gcdAt .reverseRemainder {x with remainder:=acc} false (gcdDividerOut (msb.map some)))
      (some (gcdAt .pairRemainder {x with remainder:=msb.reverse++acc})) (msb.length+1) := by
  induction msb generalizing acc with
  | nil =>
    apply gcdStep
    refine congrArg (fun A : ∀ k, List (gcdAlphabet k) => some
      ({l:=some (.inr .pairRemainder),var:=gcdMachine.initialState,stk:=A} : gcdMachine.Cfg)) ?_
    funext k
    rcases k with k|k
    · cases k <;> rfl
    · cases k <;> rfl
  | cons a msb ih =>
    have h : gcdMachine.step (gcdAt .reverseRemainder {x with remainder:=acc} false (gcdDividerOut ((a::msb).map some))) =
        some (gcdAt .reverseRemainder {x with remainder:=a::acc} false (gcdDividerOut (msb.map some))) := by
      refine congrArg (fun A : ∀ k, List (gcdAlphabet k) => some
        ({l:=some (.inr .reverseRemainder),var:=gcdMachine.initialState,stk:=A} : gcdMachine.Cfg)) ?_
      funext k
      rcases k with k|k
      · cases k <;> rfl
      · cases k <;> rfl
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_comm 1] using gcdSequence (gcdStep h) (ih (a::acc))


private def gcdPair_runs (x : GCDData) (bs rs : List Bool) (acc : List (Bool × Bool)) :
    EvalsToInTime gcdMachine.step (gcdAt .pairRemainder {x with savedDivisor:=bs,remainder:=rs,reversePairs:=acc})
      (some (gcdAt .clearRemainder
        {x with savedDivisor:=[],remainder:=rs.drop bs.length,reversePairs:=(pairWithRemainder bs rs).reverse++acc}))
      (bs.length+1) := by
  induction bs generalizing rs acc with
  | nil =>
    apply gcdStep
    refine congrArg (fun A : ∀ k, List (gcdAlphabet k) => some
      ({l:=some (.inr .clearRemainder),var:=gcdMachine.initialState,stk:=A} : gcdMachine.Cfg)) ?_
    funext k
    rcases k with k|k
    · rfl
    · cases k <;> rfl
  | cons b bs ih =>
    let p := (b,rs.head?.getD false)
    have h : gcdMachine.step (gcdAt .pairRemainder {x with savedDivisor:=b::bs,remainder:=rs,reversePairs:=acc}) =
        some (gcdAt .pairRemainder {x with savedDivisor:=bs,remainder:=rs.tail,reversePairs:=p::acc}) := by
      cases rs with
      | nil =>
        refine congrArg (fun A : ∀ k, List (gcdAlphabet k) => some
          ({l:=some (.inr .pairRemainder),var:=gcdMachine.initialState,stk:=A} : gcdMachine.Cfg)) ?_
        funext k
        rcases k with k|k
        · rfl
        · cases k <;> rfl
      | cons a rs =>
        refine congrArg (fun A : ∀ k, List (gcdAlphabet k) => some
          ({l:=some (.inr .pairRemainder),var:=gcdMachine.initialState,stk:=A} : gcdMachine.Cfg)) ?_
        funext k
        rcases k with k|k
        · rfl
        · cases k <;> rfl
    have hDrop : rs.tail.drop bs.length=rs.drop (bs.length+1) := by
      cases rs <;> simp only [List.tail_nil,List.drop_nil,List.tail_cons,List.drop_succ_cons]
    simpa only [pairWithRemainder,p,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      hDrop,Nat.add_comm 1] using gcdSequence (gcdStep h) (ih rs.tail (p::acc))

private def gcdClear_runs (x : GCDData) (rs : List Bool) :
    EvalsToInTime gcdMachine.step (gcdAt .clearRemainder {x with remainder:=rs})
      (some (gcdAt .restorePairs {x with remainder:=[]})) (rs.length+1) := by
  induction rs with
  | nil =>
    apply gcdStep
    refine congrArg (fun A : ∀ k, List (gcdAlphabet k) => some
      ({l:=some (.inr .restorePairs),var:=gcdMachine.initialState,stk:=A} : gcdMachine.Cfg)) ?_
    funext k
    rcases k with k|k
    · rfl
    · cases k <;> rfl
  | cons b rs ih =>
    have h : gcdMachine.step (gcdAt .clearRemainder {x with remainder:=b::rs}) =
        some (gcdAt .clearRemainder {x with remainder:=rs}) := by
      refine congrArg (fun A : ∀ k, List (gcdAlphabet k) => some
        ({l:=some (.inr .clearRemainder),var:=gcdMachine.initialState,stk:=A} : gcdMachine.Cfg)) ?_
      funext k
      rcases k with k|k
      · rfl
      · cases k <;> rfl
    simpa only [List.length_cons,Nat.add_comm 1] using gcdSequence (gcdStep h) ih

private def gcdRestore_runs (x : GCDData) (rev acc : List (Bool × Bool)) :
    EvalsToInTime gcdMachine.step (gcdAt .restorePairs {x with reversePairs:=rev,pairs:=acc})
      (some (gcdAt .scan {x with reversePairs:=[],pairs:=rev.reverse++acc})) (rev.length+1) := by
  induction rev generalizing acc with
  | nil =>
    apply gcdStep
    refine congrArg (fun A : ∀ k, List (gcdAlphabet k) => some
      ({l:=some (.inr .scan),var:=gcdMachine.initialState,stk:=A} : gcdMachine.Cfg)) ?_
    funext k
    rcases k with k|k
    · rfl
    · cases k <;> rfl
  | cons a rev ih =>
    have h : gcdMachine.step (gcdAt .restorePairs {x with reversePairs:=a::rev,pairs:=acc}) =
        some (gcdAt .restorePairs {x with reversePairs:=rev,pairs:=a::acc}) := by
      refine congrArg (fun A : ∀ k, List (gcdAlphabet k) => some
        ({l:=some (.inr .restorePairs),var:=gcdMachine.initialState,stk:=A} : gcdMachine.Cfg)) ?_
      funext k
      rcases k with k|k
      · rfl
      · cases k <;> rfl
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_comm 1] using gcdSequence (gcdStep h) (ih (a::acc))

private def gcdEmit_runs (rev : List (Bool × Bool)) (acc : List Bool) :
    EvalsToInTime gcdMachine.step (gcdAt .emit {reversePairs:=rev,output:=acc})
      (some (gcdCfg none {output:=(rev.map Prod.fst).reverse++acc})) (rev.length+1) := by
  induction rev generalizing acc with
  | nil =>
    apply gcdStep
    refine congrArg (fun A : ∀ k, List (gcdAlphabet k) => some
      ({l:=none,var:=gcdMachine.initialState,stk:=A} : gcdMachine.Cfg)) ?_
    funext k
    rcases k with k|k
    · rfl
    · cases k <;> rfl
  | cons a rev ih =>
    have h : gcdMachine.step (gcdAt .emit {reversePairs:=a::rev,output:=acc}) =
        some (gcdAt .emit {reversePairs:=rev,output:=a.1::acc}) := by
      refine congrArg (fun A : ∀ k, List (gcdAlphabet k) => some
        ({l:=some (.inr .emit),var:=gcdMachine.initialState,stk:=A} : gcdMachine.Cfg)) ?_
      funext k
      rcases k with k|k
      · rfl
      · cases k <;> rfl
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_comm 1] using gcdSequence (gcdStep h) (ih (a.1::acc))

private def gcdFinish_runs (xs : List (Bool × Bool)) (h : binaryZero (xs.map Prod.snd)=true) :
    EvalsToInTime gcdMachine.step (gcdAt .scan {pairs:=xs})
      (some (gcdCfg none {output:=xs.map Prod.fst})) (2*(xs.length+1)) := by
  have h₁ := gcdScan_runs {} xs [] false
  have h₂ := gcdEmit_runs xs.reverse []
  simp only [List.append_nil,Bool.false_or,gcdSeen_not_zero,h,Bool.not_true, Bool.false_eq_true,ite_false] at h₁
  simp only [List.map_reverse,List.reverse_reverse,List.append_nil,List.length_reverse] at h₂
  exact gcdRelax (gcdSequence h₁ h₂) (by omega)

private noncomputable def gcdNext_runs (xs : List (Bool × Bool)) (h : binaryZero (xs.map Prod.snd)≠true) :
    EvalsToInTime gcdMachine.step (gcdAt .scan {pairs:=xs})
      (some (gcdAt .scan {pairs:=gcdNext xs})) (48*(xs.length+1)^2) := by
  let a := xs.map Prod.fst
  let b := xs.map Prod.snd
  let d := binaryDivideColumns b a
  let z := pairWithRemainder b d.remainder
  have hzero : binaryZero (xs.map Prod.snd)=false := Bool.eq_false_iff.mpr h
  have h₁ := gcdScan_runs {} xs [] false
  have h₂ := gcdLoad_runs {} xs.reverse [] []
  have h₃ := gcdDivision_runs {savedDivisor:=b} xs
  have h₄ := gcdSkip_runs {savedDivisor:=b} d.quotient.reverse (d.remainder.reverse.map some)
  have h₅ := gcdReverse_runs {savedDivisor:=b} d.remainder.reverse []
  have h₆ := gcdPair_runs {} b d.remainder []
  have h₇ := gcdClear_runs {reversePairs:=z.reverse} (d.remainder.drop b.length)
  have h₈ := gcdRestore_runs {} z.reverse []
  have hword : binaryDivisionColumnsWord xs = d.quotient.reverse.map some++none::d.remainder.reverse.map some := by
    unfold binaryDivisionColumnsWord
    simp only [List.map_reverse]
    rfl
  simp only [List.append_nil,Bool.false_or,gcdSeen_not_zero,hzero,Bool.not_false,ite_true] at h₁
  simp only [List.map_reverse,List.reverse_reverse,List.append_nil,List.length_reverse,gcdDividerIn_nil] at h₂
  rw [hword] at h₃
  simp only [List.length_reverse] at h₄
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at h₅
  simp only [List.append_nil] at h₆
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at h₈
  have hrun := gcdSequence (gcdSequence (gcdSequence (gcdSequence (gcdSequence
    (gcdSequence (gcdSequence h₁ h₂) h₃) h₄) h₅) h₆) h₇) h₈
  refine gcdRelax hrun ?_
  have hcost := binaryDivideColumns_cost a b
  have ha : a.length=xs.length := List.length_map _
  have hb : b.length=xs.length := List.length_map _
  have hz : z.length=xs.length := (pairWithRemainder_length b _).trans hb
  have hd : d.remainder.length≤2*xs.length := by simpa only [a,b,d,List.length_map,two_mul] using hcost.2.1
  have hq : d.quotient.length=xs.length := hcost.1.trans ha
  have hdr : (d.remainder.drop b.length).length≤d.remainder.length := by
    rw [List.length_drop]
    exact Nat.sub_le ..
  rw [hb] at hdr
  rw [hb,hz,hq]
  nlinarith

private noncomputable def gcdAll_runs (f : ℕ) (xs : List (Bool × Bool)) (hf : gcdRight xs<2^f) :
    EvalsToInTime gcdMachine.step (gcdAt .scan {pairs:=xs})
      (some (gcdCfg none {output:=binaryPairedGCD f xs})) ((f+1)*96*(xs.length+1)^2) := by
  induction f generalizing xs with
  | zero =>
    have hz : gcdRight xs=0 := by simpa using hf
    exact gcdRelax (gcdFinish_runs xs ((binaryZero_spec _).mpr hz)) (by nlinarith)
  | succ f ih =>
    by_cases h : binaryZero (xs.map Prod.snd)=true
    · rw [binaryPairedGCD,if_pos h]
      exact gcdRelax (gcdFinish_runs xs h) (by nlinarith)
    · let ys := gcdNext xs
      have h₁ := gcdNext_runs xs h
      have hY : ys.length=xs.length := gcdNext_length xs
      rw [binaryPairedGCD,if_neg h]
      let out := if binaryZero (ys.map Prod.snd) then ys.map Prod.fst else binaryPairedGCD f (gcdNext ys)
      change EvalsToInTime gcdMachine.step _ (some (gcdCfg none {output:=out})) _
      unfold out
      by_cases h' : binaryZero (ys.map Prod.snd)=true
      · rw [if_pos h']
        exact gcdRelax (gcdSequence h₁ (gcdFinish_runs ys h')) (by rw [hY]; nlinarith)
      · rw [if_neg h']
        have h₂ := gcdNext_runs ys h'
        have h₀ : 0<gcdRight xs := Nat.pos_of_ne_zero (fun e => h ((binaryZero_spec _).mpr e))
        have h₀' : 0<gcdRight ys := Nat.pos_of_ne_zero (fun e => h' ((binaryZero_spec _).mpr e))
        have hdec : 2*gcdRight (gcdNext ys)<gcdRight xs := gcdTwo_lt xs h₀ h₀'
        rw [pow_succ] at hf
        have h₃ := ih (gcdNext ys) (by omega)
        refine gcdRelax (gcdSequence (gcdSequence h₁ h₂) h₃) ?_
        have hYY : (gcdNext ys).length=xs.length := (gcdNext_length ys).trans hY
        rw [hYY,hY]
        exact le_of_eq (by ring)

/-- Euclid's algorithm on paired binary columns has a cubic-time stack machine. -/
noncomputable def binaryPairedGCDWord_polytime :
    TM2ComputableInPolyTime (fun xs : List (Bool × Bool) => xs) (fun ys : List Bool => ys)
      binaryPairedGCDWord where
  tm := gcdMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 96*(Polynomial.X+1)^3
  outputsFun := fun xs => by
    let ys := binaryPairedGCDWord xs
    have hi : initList gcdMachine xs=gcdAt .scan {pairs:=xs} := by
      refine congrArg (fun A : ∀ k, List (gcdAlphabet k) =>
        ({l:=some (.inr .scan),var:=gcdMachine.initialState,stk:=A} : gcdMachine.Cfg)) ?_
      funext k
      rcases k with k|k
      · rfl
      · cases k <;> rfl
    have ho : haltList gcdMachine ys=gcdCfg none {output:=ys} := by
      refine congrArg (fun A : ∀ k, List (gcdAlphabet k) =>
        ({l:=none,var:=gcdMachine.initialState,stk:=A} : gcdMachine.Cfg)) ?_
      funext k
      rcases k with k|k
      · rfl
      · cases k <;> rfl
    change TM2OutputsInTime gcdMachine (xs.map id) (some (ys.map id))
      ((96*(Polynomial.X+1)^3 : Polynomial ℕ).eval xs.length)
    simp only [List.map_id_fun,id,TM2OutputsInTime,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,hi]
    change EvalsToInTime gcdMachine.step _ (some (haltList gcdMachine ys)) _
    rw [ho]
    rw [show 96*(xs.length+1)^3=(xs.length+1)*96*(xs.length+1)^2 by ring]
    exact gcdAll_runs xs.length xs (gcdRight_lt xs)

end QMA1D

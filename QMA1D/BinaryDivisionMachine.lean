import QMA1D.BinaryMultiplicationMachine
import QMA1D.BinarySquareRoot

/-! A finite-control long divider. Its trial subtraction keeps copies of the input
registers until the final borrow determines which remainder to retain. -/

namespace QMA1D

open Turing StateTransition

private inductive DivStack
  | input | dividend | divisor | divisorCopy | remainder | remainderCopy | difference | quotient | output
  | sqrtPairs | sqrtRootCopy
  deriving DecidableEq

private inductive DivLabel
  | parse | prepare | row | subtract | keepOriginal | clearDifference | keepDifference
  | clearOriginal | restoreDivisor | clearDivisor | emitRemainder | emitQuotient
  | sqrtClearTrial | sqrtCopyRoot | sqrtRestoreRoot
  deriving DecidableEq

private instance : Fintype DivStack :=
  ⟨{.input,.dividend,.divisor,.divisorCopy,.remainder,.remainderCopy,.difference,.quotient,.output,.sqrtPairs,.sqrtRootCopy},
    by intro s; cases s <;> decide⟩

private instance : Fintype DivLabel :=
  ⟨{.parse,.prepare,.row,.subtract,.keepOriginal,.clearDifference,.keepDifference,
    .clearOriginal,.restoreDivisor,.clearDivisor,.emitRemainder,.emitQuotient,.sqrtClearTrial,.sqrtCopyRoot,.sqrtRestoreRoot},by intro s; cases s <;> decide⟩

private def divAlphabet : DivStack → Type
  | .input | .sqrtPairs => Bool × Bool
  | .output => Option Bool
  | _ => Bool

private abbrev DivState := Option (Bool × Bool) × Option Bool × Option Bool × Bool
private def divBlank : DivState := (none,none,none,false)
private def divLeft (s : DivState) : Option Bool := s.2.1
private def divRight (s : DivState) : Option Bool := s.2.2.1
private def divBorrow (s : DivState) : Bool := s.2.2.2

private def divBit (s : DivState) : Bool :=
  ((divLeft s).getD false ^^ (divRight s).getD false) ^^ divBorrow s

private def divNext (s : DivState) : Bool :=
  decide (((divLeft s).getD false).toNat < ((divRight s).getD false).toNat+(divBorrow s).toNat)

private abbrev DivStmt := TM2.Stmt divAlphabet DivLabel DivState

private def divGoto (l : DivLabel) : DivStmt :=
  TM2.Stmt.load (fun _ => divBlank) (TM2.Stmt.goto (fun _ => l))

/-- The caller supplies the finite action on a popped symbol. -/
private def divScan (k : DivStack) (read : divAlphabet k → Bool)
    (write : (DivState → Bool) → DivStmt → DivStmt) (again : DivLabel) (done : DivStmt) : DivStmt :=
  TM2.Stmt.pop k (fun _ a => (none,a.map read,none,false)) <|
    TM2.Stmt.branch (fun s => (divLeft s).isSome)
      (write (fun s => (divLeft s).getD false) (divGoto again)) done

private def divProgram (sqrt : Bool) : DivLabel → DivStmt
  | .parse => if sqrt then
      TM2.Stmt.pop .input (fun _ a => (a,none,none,false)) <|
        TM2.Stmt.branch (fun s => s.1.isSome)
          (TM2.Stmt.push .sqrtPairs (fun s => s.1.getD (false,false)) (divGoto .parse))
          (divGoto .row)
    else TM2.Stmt.pop .input (fun _ a => (a,none,none,false)) <|
      TM2.Stmt.branch (fun s => s.1.isSome)
        (TM2.Stmt.push .dividend (fun s => (s.1.getD (false,false)).1) <|
          TM2.Stmt.push .divisorCopy (fun s => (s.1.getD (false,false)).2) <| divGoto .parse)
        (divGoto .prepare)
  | .prepare => divScan .divisorCopy id (fun f g => TM2.Stmt.push (Γ := divAlphabet) DivStack.divisor f g) .prepare (divGoto .row)
  | .row => if sqrt then
      TM2.Stmt.pop .sqrtPairs (fun _ a => (a,none,none,false)) <|
        TM2.Stmt.branch (fun s => s.1.isSome)
          (TM2.Stmt.push .remainder (fun s => (s.1.getD (false,false)).2) <|
            TM2.Stmt.push .remainder (fun s => (s.1.getD (false,false)).1) (divGoto .sqrtClearTrial))
          (divGoto .clearDivisor)
    else divScan .dividend id (fun f _ => TM2.Stmt.push .remainder f (divGoto .subtract))
      .row (divGoto .clearDivisor)
  | .subtract => TM2.Stmt.pop .remainder (fun s a => (none,a,none,divBorrow s)) <|
      TM2.Stmt.pop .divisor (fun s b => (none,divLeft s,b,divBorrow s)) <|
        TM2.Stmt.branch (fun s => (divLeft s).isSome || (divRight s).isSome)
          (TM2.Stmt.push .difference divBit <|
            let jump := TM2.Stmt.load (fun s => (none,none,none,divNext s)) (TM2.Stmt.goto (fun _ => .subtract))
            let saveRight := TM2.Stmt.branch (fun s => (divRight s).isSome)
              (TM2.Stmt.push .divisorCopy (fun s => (divRight s).getD false) jump) jump
            TM2.Stmt.branch (fun s => (divLeft s).isSome)
              (TM2.Stmt.push .remainderCopy (fun s => (divLeft s).getD false) saveRight) saveRight)
          (TM2.Stmt.branch divBorrow (TM2.Stmt.push .quotient (fun _ => false) (divGoto .keepOriginal))
            (TM2.Stmt.push .quotient (fun _ => true) (divGoto .keepDifference)))
  | .keepOriginal => divScan .remainderCopy id (fun f g => TM2.Stmt.push (Γ := divAlphabet) DivStack.remainder f g) .keepOriginal (divGoto .clearDifference)
  | .clearDifference => divScan .difference id (fun _ g => g) .clearDifference (divGoto .restoreDivisor)
  | .keepDifference => divScan .difference id (fun f g => TM2.Stmt.push (Γ := divAlphabet) DivStack.remainder f g) .keepDifference (divGoto .clearOriginal)
  | .clearOriginal => divScan .remainderCopy id (fun _ g => g) .clearOriginal (divGoto .restoreDivisor)
  | .restoreDivisor => divScan .divisorCopy id (fun f g => TM2.Stmt.push (Γ := divAlphabet) DivStack.divisor f g) .restoreDivisor (divGoto .row)
  | .clearDivisor => divScan .divisor id (fun _ g => g) .clearDivisor (divGoto .emitRemainder)
  | .emitRemainder => divScan .remainder id (fun f g => TM2.Stmt.push .output (fun s => some (f s)) g)
      .emitRemainder (TM2.Stmt.push .output (fun _ => none) (divGoto .emitQuotient))
  | .emitQuotient => divScan .quotient id (fun f g => TM2.Stmt.push .output (fun s => some (f s)) g)
      .emitQuotient (TM2.Stmt.load (fun _ => divBlank) TM2.Stmt.halt)

  | .sqrtClearTrial => divScan .divisor id (fun _ q => q) .sqrtClearTrial (divGoto .sqrtCopyRoot)
  | .sqrtCopyRoot =>
    divScan .quotient id (fun f q => TM2.Stmt.push .sqrtRootCopy f q) .sqrtCopyRoot (divGoto .sqrtRestoreRoot)
  | .sqrtRestoreRoot =>
    divScan .sqrtRootCopy id (fun f q => TM2.Stmt.push .quotient f (TM2.Stmt.push .divisor f q))
      .sqrtRestoreRoot (TM2.Stmt.push .divisor (fun _ => false) <|
        TM2.Stmt.push .divisor (fun _ => true) (divGoto .subtract))

private def binaryArithmeticMachine (sqrt : Bool) : FinTM2 where
  K := DivStack
  k₀ := .input
  k₁ := .output
  Γ := divAlphabet
  Λ := DivLabel
  main := .parse
  σ := DivState
  initialState := divBlank
  Γk₀Fin := inferInstanceAs (Fintype (Bool × Bool))
  m := divProgram sqrt

abbrev binaryDivisionMachine : FinTM2 := binaryArithmeticMachine false

private abbrev divStepIn (sqrt : Bool) : binaryDivisionMachine.Cfg → Option binaryDivisionMachine.Cfg :=
  (binaryArithmeticMachine sqrt).step

private structure DivData where
  input : List (Bool × Bool) := []
  dividend : List Bool := []
  divisor : List Bool := []
  divisorCopy : List Bool := []
  remainder : List Bool := []
  remainderCopy : List Bool := []
  difference : List Bool := []
  quotient : List Bool := []
  output : List (Option Bool) := []
  sqrtPairs : List (Bool × Bool) := []
  sqrtRootCopy : List Bool := []

private def divCfg (l : Option DivLabel) (state : DivState) (x : DivData) :
    binaryDivisionMachine.Cfg where
  l := l
  var := state
  stk k := match k with
  | .input => x.input
  | .dividend => x.dividend
  | .divisor => x.divisor
  | .divisorCopy => x.divisorCopy
  | .remainder => x.remainder
  | .remainderCopy => x.remainderCopy
  | .difference => x.difference
  | .quotient => x.quotient
  | .output => x.output
  | .sqrtPairs => x.sqrtPairs
  | .sqrtRootCopy => x.sqrtRootCopy

private def divAt (l : DivLabel) (x : DivData) : binaryDivisionMachine.Cfg :=
  divCfg (some l) divBlank x

private def divSteps_one {sqrt : Bool} {a b : binaryDivisionMachine.Cfg}
    (h : divStepIn sqrt a=some b) : EvalsToInTime (divStepIn sqrt) a (some b) 1 :=
  ⟨⟨1,by change divStepIn sqrt a=some b; exact h⟩,le_rfl⟩

private def divEnlargeTime {sqrt : Bool} {a : binaryDivisionMachine.Cfg} {o : Option binaryDivisionMachine.Cfg}
    {s t : ℕ} (h : EvalsToInTime (divStepIn sqrt) a o s) (h' : s≤t) :
    EvalsToInTime (divStepIn sqrt) a o t :=
  ⟨h.toEvalsTo,h.steps_le_m.trans h'⟩

private theorem divParse_cons (x : DivData) (a : Bool × Bool) (xs : List (Bool × Bool)) :
    binaryDivisionMachine.step (divAt .parse {x with input:=a::xs}) =
      some (divAt .parse {x with input:=xs,dividend:=a.1::x.dividend,divisorCopy:=a.2::x.divisorCopy}) := by
  refine congrArg (fun S : ∀ k, List (divAlphabet k) => some
    ({l:=some .parse,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
  funext k
  cases k <;> rfl

private theorem divParse_nil (x : DivData) :
    binaryDivisionMachine.step (divAt .parse {x with input:=[]}) =
      some (divAt .prepare {x with input:=[]}) := by
  refine congrArg (fun S : ∀ k, List (divAlphabet k) => some
    ({l:=some .prepare,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
  funext k
  cases k <;> rfl

private def divParse_runs (x : DivData) (xs : List (Bool × Bool)) :
    EvalsToInTime binaryDivisionMachine.step (divAt .parse {x with input:=xs})
      (some (divAt .prepare {x with input:=[],dividend:=(xs.map Prod.fst).reverse++x.dividend,divisorCopy:=(xs.map Prod.snd).reverse++x.divisorCopy})) (xs.length+1) := by
  induction xs generalizing x with
  | nil => simpa only [List.map_nil,List.reverse_nil,List.nil_append,List.length_nil,Nat.zero_add]
      using divSteps_one (divParse_nil x)
  | cons a xs ih =>
    have h := EvalsToInTime.trans _ 1 (xs.length+1) _ _ _ (divSteps_one (divParse_cons x a xs))
      (ih {x with dividend:=a.1::x.dividend,divisorCopy:=a.2::x.divisorCopy})
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm 1] using h


private def divTransferRun {sqrt : Bool} {α β : Type} (f : α → β)
    (start : List α → List β → binaryDivisionMachine.Cfg) (finish : List β → binaryDivisionMachine.Cfg)
    (cons : ∀ a xs ys, divStepIn sqrt (start (a::xs) ys)=some (start xs (f a::ys)))
    (nil : ∀ ys, divStepIn sqrt (start [] ys)=some (finish ys))
    (xs : List α) (ys : List β) :
    EvalsToInTime (divStepIn sqrt) (start xs ys) (some (finish ((xs.map f).reverse++ys))) (xs.length+1) := by
  induction xs generalizing ys with
  | nil => simpa only [List.map_nil,List.reverse_nil,List.nil_append,List.length_nil,Nat.zero_add]
      using divSteps_one (nil ys)
  | cons a xs ih =>
    have h := EvalsToInTime.trans _ 1 (xs.length+1) _ _ _ (divSteps_one (cons a xs ys)) (ih (f a::ys))
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm 1] using h

private def divDiscardRun {sqrt : Bool}
    (start : List Bool → binaryDivisionMachine.Cfg) (finish : binaryDivisionMachine.Cfg)
    (cons : ∀ a xs, divStepIn sqrt (start (a::xs))=some (start xs))
    (nil : divStepIn sqrt (start [])=some finish)
    (xs : List Bool) : EvalsToInTime (divStepIn sqrt) (start xs) (some finish) (xs.length+1) := by
  induction xs with
  | nil => exact divSteps_one nil
  | cons a xs ih =>
    have h := EvalsToInTime.trans _ 1 (xs.length+1) _ _ _ (divSteps_one (cons a xs)) ih
    simpa only [List.length_cons,Nat.add_comm 1] using h

private def divPrepare_runs (x : DivData) (xs : List Bool) :
    EvalsToInTime binaryDivisionMachine.step (divAt .prepare {x with divisorCopy:=xs})
      (some (divAt .row {x with divisorCopy:=[],divisor:=(xs.map id).reverse++x.divisor})) (xs.length+1) := by
  let start (xs : List Bool) (ys : List (Bool)) := divAt .prepare {x with divisorCopy:=xs,divisor:=ys}
  let finish (ys : List (Bool)) := divAt .row {x with divisorCopy:=[],divisor:=ys}
  refine divTransferRun id start finish ?_ ?_ xs x.divisor
  · intro a xs ys
    refine congrArg (fun S : ∀ k, List (divAlphabet k) => some
      ({l:=some .prepare,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
    funext k
    cases k <;> rfl
  · intro ys
    refine congrArg (fun S : ∀ k, List (divAlphabet k) => some
      ({l:=some .row,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
    funext k
    cases k <;> rfl

private def divKeepOriginal_runs {sqrt : Bool} (x : DivData) (xs : List Bool) :
    EvalsToInTime (divStepIn sqrt) (divAt .keepOriginal {x with remainderCopy:=xs})
      (some (divAt .clearDifference {x with remainderCopy:=[],remainder:=(xs.map id).reverse++x.remainder})) (xs.length+1) := by
  let start (xs : List Bool) (ys : List (Bool)) := divAt .keepOriginal {x with remainderCopy:=xs,remainder:=ys}
  let finish (ys : List (Bool)) := divAt .clearDifference {x with remainderCopy:=[],remainder:=ys}
  refine divTransferRun id start finish ?_ ?_ xs x.remainder
  · intro a xs ys
    refine congrArg (fun S : ∀ k, List (divAlphabet k) => some
      ({l:=some .keepOriginal,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
    funext k
    cases k <;> rfl
  · intro ys
    refine congrArg (fun S : ∀ k, List (divAlphabet k) => some
      ({l:=some .clearDifference,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
    funext k
    cases k <;> rfl

private def divClearDifference_runs {sqrt : Bool} (x : DivData) (xs : List Bool) :
    EvalsToInTime (divStepIn sqrt) (divAt .clearDifference {x with difference:=xs})
      (some (divAt .restoreDivisor {x with difference:=[]})) (xs.length+1) := by
  refine divDiscardRun (fun xs => divAt .clearDifference {x with difference:=xs}) _ ?_ ?_ xs
  · intro a xs
    refine congrArg (fun S : ∀ k, List (divAlphabet k) => some
      ({l:=some .clearDifference,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
    funext k
    cases k <;> rfl
  · refine congrArg (fun S : ∀ k, List (divAlphabet k) => some
      ({l:=some .restoreDivisor,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
    funext k
    cases k <;> rfl

private def divKeepDifference_runs {sqrt : Bool} (x : DivData) (xs : List Bool) :
    EvalsToInTime (divStepIn sqrt) (divAt .keepDifference {x with difference:=xs})
      (some (divAt .clearOriginal {x with difference:=[],remainder:=(xs.map id).reverse++x.remainder})) (xs.length+1) := by
  let start (xs : List Bool) (ys : List (Bool)) := divAt .keepDifference {x with difference:=xs,remainder:=ys}
  let finish (ys : List (Bool)) := divAt .clearOriginal {x with difference:=[],remainder:=ys}
  refine divTransferRun id start finish ?_ ?_ xs x.remainder
  · intro a xs ys
    refine congrArg (fun S : ∀ k, List (divAlphabet k) => some
      ({l:=some .keepDifference,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
    funext k
    cases k <;> rfl
  · intro ys
    refine congrArg (fun S : ∀ k, List (divAlphabet k) => some
      ({l:=some .clearOriginal,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
    funext k
    cases k <;> rfl

private def divClearOriginal_runs {sqrt : Bool} (x : DivData) (xs : List Bool) :
    EvalsToInTime (divStepIn sqrt) (divAt .clearOriginal {x with remainderCopy:=xs})
      (some (divAt .restoreDivisor {x with remainderCopy:=[]})) (xs.length+1) := by
  refine divDiscardRun (fun xs => divAt .clearOriginal {x with remainderCopy:=xs}) _ ?_ ?_ xs
  · intro a xs
    refine congrArg (fun S : ∀ k, List (divAlphabet k) => some
      ({l:=some .clearOriginal,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
    funext k
    cases k <;> rfl
  · refine congrArg (fun S : ∀ k, List (divAlphabet k) => some
      ({l:=some .restoreDivisor,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
    funext k
    cases k <;> rfl

private def divRestoreDivisor_runs {sqrt : Bool} (x : DivData) (xs : List Bool) :
    EvalsToInTime (divStepIn sqrt) (divAt .restoreDivisor {x with divisorCopy:=xs})
      (some (divAt .row {x with divisorCopy:=[],divisor:=(xs.map id).reverse++x.divisor})) (xs.length+1) := by
  let start (xs : List Bool) (ys : List (Bool)) := divAt .restoreDivisor {x with divisorCopy:=xs,divisor:=ys}
  let finish (ys : List (Bool)) := divAt .row {x with divisorCopy:=[],divisor:=ys}
  refine divTransferRun id start finish ?_ ?_ xs x.divisor
  · intro a xs ys
    refine congrArg (fun S : ∀ k, List (divAlphabet k) => some
      ({l:=some .restoreDivisor,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
    funext k
    cases k <;> rfl
  · intro ys
    refine congrArg (fun S : ∀ k, List (divAlphabet k) => some
      ({l:=some .row,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
    funext k
    cases k <;> rfl

private def divClearDivisor_runs {sqrt : Bool} (x : DivData) (xs : List Bool) :
    EvalsToInTime (divStepIn sqrt) (divAt .clearDivisor {x with divisor:=xs})
      (some (divAt .emitRemainder {x with divisor:=[]})) (xs.length+1) := by
  refine divDiscardRun (fun xs => divAt .clearDivisor {x with divisor:=xs}) _ ?_ ?_ xs
  · intro a xs
    refine congrArg (fun S : ∀ k, List (divAlphabet k) => some
      ({l:=some .clearDivisor,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
    funext k
    cases k <;> rfl
  · refine congrArg (fun S : ∀ k, List (divAlphabet k) => some
      ({l:=some .emitRemainder,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
    funext k
    cases k <;> rfl

private def divEmitRemainder_runs {sqrt : Bool} (x : DivData) (xs : List Bool) :
    EvalsToInTime (divStepIn sqrt) (divAt .emitRemainder {x with remainder:=xs})
      (some (divAt .emitQuotient {x with remainder:=[],output:=none::((xs.map some).reverse++x.output)})) (xs.length+1) := by
  let start (xs : List Bool) (ys : List (Option Bool)) := divAt .emitRemainder {x with remainder:=xs,output:=ys}
  let finish (ys : List (Option Bool)) := divAt .emitQuotient {x with remainder:=[],output:=none::(ys)}
  refine divTransferRun some start finish ?_ ?_ xs x.output
  · intro a xs ys
    refine congrArg (fun S : ∀ k, List (divAlphabet k) => some
      ({l:=some .emitRemainder,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
    funext k
    cases k <;> rfl
  · intro ys
    refine congrArg (fun S : ∀ k, List (divAlphabet k) => some
      ({l:=some .emitQuotient,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
    funext k
    cases k <;> rfl

private def divEmitQuotient_runs {sqrt : Bool} (x : DivData) (xs : List Bool) :
    EvalsToInTime (divStepIn sqrt) (divAt .emitQuotient {x with quotient:=xs})
      (some (divCfg none divBlank {x with quotient:=[],output:=(xs.map some).reverse++x.output})) (xs.length+1) := by
  let start (xs : List Bool) (ys : List (Option Bool)) := divAt .emitQuotient {x with quotient:=xs,output:=ys}
  let finish (ys : List (Option Bool)) := divCfg none divBlank {x with quotient:=[],output:=ys}
  refine divTransferRun some start finish ?_ ?_ xs x.output
  · intro a xs ys
    refine congrArg (fun S : ∀ k, List (divAlphabet k) => some
      ({l:=some .emitQuotient,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
    funext k
    cases k <;> rfl
  · intro ys
    refine congrArg (fun S : ∀ k, List (divAlphabet k) => some
      ({l:=none,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
    funext k
    cases k <;> rfl

private def divSubtractAt (c : Bool) (x : DivData) : binaryDivisionMachine.Cfg :=
  divCfg (some .subtract) (none,none,none,c) x

private def divColumn (c a b : Bool) : Bool × Bool :=
  let y := binarySubtractColumns c [(a,b)]
  (y.1.headD false,y.2)

private theorem divColumn_cons (c a b : Bool) (xs : List (Bool × Bool)) :
    binarySubtractColumns c ((a,b)::xs)=((divColumn c a b).1::(binarySubtractColumns (divColumn c a b).2 xs).1,
      (binarySubtractColumns (divColumn c a b).2 xs).2) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem divPad_nil (xs : List Bool) :
    binaryPadColumns xs []=xs.map (fun b => (b,false)) := by cases xs <;> rfl

private def divChoice (c : Bool) : DivLabel := if c then .keepOriginal else .keepDifference

private theorem divSubtract_nil {sqrt : Bool} (x : DivData) (c : Bool) :
    divStepIn sqrt (divSubtractAt c {x with remainder:=[],divisor:=[]}) =
      some (divAt (divChoice c) {x with remainder:=[],divisor:=[],quotient:=(!c)::x.quotient}) := by
  cases c
  all_goals
    refine congrArg (fun S : ∀ k, List (divAlphabet k) => some
      ({l:=some _,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
    funext k
    cases k <;> rfl

private theorem divSubtract_both {sqrt : Bool} (x : DivData) (c a b : Bool) (xs ys : List Bool) :
    divStepIn sqrt (divSubtractAt c {x with remainder:=a::xs,divisor:=b::ys}) =
      some (divSubtractAt (divColumn c a b).2 {x with remainder:=xs,divisor:=ys,difference:=(divColumn c a b).1::x.difference,remainderCopy:=a::x.remainderCopy,divisorCopy:=b::x.divisorCopy}) := by
  cases c
  all_goals cases a
  all_goals cases b
  all_goals
    refine congrArg (fun S : ∀ k, List (divAlphabet k) => some
      ({l:=some .subtract,var:=(none,none,none,_),stk:=S} : binaryDivisionMachine.Cfg)) ?_
    funext k
    cases k <;> rfl

private theorem divSubtract_left {sqrt : Bool} (x : DivData) (c a : Bool) (xs ys : List Bool) :
    divStepIn sqrt (divSubtractAt c {x with remainder:=a::xs,divisor:=[]}) =
      some (divSubtractAt (divColumn c a false).2 {x with remainder:=xs,divisor:=[],difference:=(divColumn c a false).1::x.difference,remainderCopy:=a::x.remainderCopy}) := by
  cases c
  all_goals cases a
  
  all_goals
    refine congrArg (fun S : ∀ k, List (divAlphabet k) => some
      ({l:=some .subtract,var:=(none,none,none,_),stk:=S} : binaryDivisionMachine.Cfg)) ?_
    funext k
    cases k <;> rfl

private theorem divSubtract_right {sqrt : Bool} (x : DivData) (c b : Bool) (xs ys : List Bool) :
    divStepIn sqrt (divSubtractAt c {x with remainder:=[],divisor:=b::ys}) =
      some (divSubtractAt (divColumn c false b).2 {x with remainder:=[],divisor:=ys,difference:=(divColumn c false b).1::x.difference,divisorCopy:=b::x.divisorCopy}) := by
  cases c
  
  all_goals cases b
  all_goals
    refine congrArg (fun S : ∀ k, List (divAlphabet k) => some
      ({l:=some .subtract,var:=(none,none,none,_),stk:=S} : binaryDivisionMachine.Cfg)) ?_
    funext k
    cases k <;> rfl

private def divSubtractEnd (x : DivData) (c : Bool) (xs ys : List Bool) : binaryDivisionMachine.Cfg :=
  let v := binarySubtractColumns c (binaryPadColumns xs ys)
  divAt (divChoice v.2) {x with remainder:=[],divisor:=[],difference:=v.1.reverse++x.difference, remainderCopy:=xs.reverse++x.remainderCopy, divisorCopy:=ys.reverse++x.divisorCopy, quotient:=(!v.2)::x.quotient}

private noncomputable def divSubtract_runs_bounded {sqrt : Bool} (N : ℕ) :
    ∀ (x : DivData) (c : Bool) (xs ys : List Bool), xs.length+ys.length≤N →
    EvalsToInTime (divStepIn sqrt) (divSubtractAt c {x with remainder:=xs,divisor:=ys})
      (some (divSubtractEnd x c xs ys)) (max xs.length ys.length+1) := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro x c xs ys hN
    cases xs with
    | nil =>
      cases ys with
      | nil =>
        simpa only [divSubtractEnd,binaryPadColumns,List.map_nil,binarySubtractColumns,List.reverse_nil,
          List.nil_append,List.length_nil,max_self,Nat.zero_add] using divSteps_one (divSubtract_nil (sqrt := sqrt) x c)
      | cons b ys =>
        have h := EvalsToInTime.trans _ 1 (max 0 ys.length+1) _ _ _ (divSteps_one (divSubtract_right (sqrt := sqrt) x c b [] ys))
          (ih ys.length (by simp only [List.length_nil,List.length_cons,Nat.zero_add] at hN; omega)
            {x with difference:=(divColumn c false b).1::x.difference,divisorCopy:=b::x.divisorCopy}
            (divColumn c false b).2 [] ys (by simp))
        simpa only [divSubtractEnd,binaryPadColumns,List.map_cons,divColumn_cons,List.reverse_cons,List.reverse_nil,
          List.nil_append,List.append_assoc,List.singleton_append,List.length_cons,List.length_nil,zero_max,Nat.add_comm 1]
          using h
    | cons a xs =>
      cases ys with
      | nil =>
        have h := EvalsToInTime.trans _ 1 (max xs.length 0+1) _ _ _ (divSteps_one (divSubtract_left (sqrt := sqrt) x c a xs []))
          (ih xs.length (by simp only [List.length_cons,List.length_nil,Nat.add_zero] at hN; omega)
            {x with difference:=(divColumn c a false).1::x.difference,remainderCopy:=a::x.remainderCopy}
            (divColumn c a false).2 xs [] (by simp))
        simpa only [divSubtractEnd,binaryPadColumns,divPad_nil,List.map_cons,divColumn_cons,List.reverse_cons,
          List.reverse_nil,List.nil_append,List.append_assoc,List.singleton_append,List.length_cons,List.length_nil,
          max_zero,Nat.add_comm 1] using h
      | cons b ys =>
        have h := EvalsToInTime.trans _ 1 (max xs.length ys.length+1) _ _ _ (divSteps_one (divSubtract_both (sqrt := sqrt) x c a b xs ys))
          (ih (xs.length+ys.length) (by simp only [List.length_cons] at hN; omega)
            {x with difference:=(divColumn c a b).1::x.difference,remainderCopy:=a::x.remainderCopy,divisorCopy:=b::x.divisorCopy}
            (divColumn c a b).2 xs ys le_rfl)
        simpa only [divSubtractEnd,binaryPadColumns,divColumn_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
          List.length_cons,Nat.succ_max_succ,Nat.add_comm 1] using h

private noncomputable def divSubtract_runs {sqrt : Bool} (x : DivData) (c : Bool) (xs ys : List Bool) :
    EvalsToInTime (divStepIn sqrt) (divSubtractAt c {x with remainder:=xs,divisor:=ys})
      (some (divSubtractEnd x c xs ys)) (max xs.length ys.length+1) :=
  divSubtract_runs_bounded (sqrt := sqrt) (xs.length+ys.length) x c xs ys le_rfl

private theorem divRow_cons (x : DivData) (a : Bool) (xs : List Bool) :
    binaryDivisionMachine.step (divAt .row {x with dividend:=a::xs}) =
      some (divSubtractAt false {x with dividend:=xs,remainder:=a::x.remainder}) := by
  refine congrArg (fun S : ∀ k, List (divAlphabet k) => some
    ({l:=some .subtract,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
  funext k
  cases k <;> rfl

private theorem divRow_nil (x : DivData) :
    binaryDivisionMachine.step (divAt .row {x with dividend:=[]}) =
      some (divAt .clearDivisor {x with dividend:=[]}) := by
  refine congrArg (fun S : ∀ k, List (divAlphabet k) => some
    ({l:=some .clearDivisor,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
  funext k
  cases k <;> rfl

private def divRunRow (d r : List Bool) (a : Bool) : Bool × List Bool :=
  let v := binarySubtractColumns false (binaryPadColumns (a::r) d)
  (!v.2,if v.2 then a::r else v.1)

private theorem divRunRow_length (d r : List Bool) (a : Bool) :
    (divRunRow d r a).2.length≤max d.length r.length+1 := by
  dsimp only [divRunRow]
  split
  · simp only [List.length_cons]
    exact Nat.succ_le_succ (le_max_right ..)
  · rw [binarySubtractColumns_length,binaryPadColumns_length,List.length_cons]
    exact max_le (Nat.succ_le_succ (le_max_right ..)) ((le_max_left ..).trans (Nat.le_succ _))

private def divTrialResult (d u : List Bool) : Bool × List Bool :=
  let v := binarySubtractColumns false (binaryPadColumns u d)
  (!v.2,if v.2 then u else v.1)

private noncomputable def divTrial_runs (sqrt : Bool) (d u q xs : List Bool) (ps : List (Bool × Bool)) :
    EvalsToInTime (divStepIn sqrt)
      (divSubtractAt false {divisor:=d,remainder:=u,quotient:=q,dividend:=xs,sqrtPairs:=ps})
      (some (divAt .row
        {divisor:=d,remainder:=(divTrialResult d u).2,quotient:=(divTrialResult d u).1::q,dividend:=xs,sqrtPairs:=ps}))
      (4*max u.length d.length+4) := by
  let v := binarySubtractColumns false (binaryPadColumns u d)
  let Y := max u.length d.length
  have hv : v.1.length=Y := by simp only [v,Y,binarySubtractColumns_length,binaryPadColumns_length]
  have hr : u.length≤Y := le_max_left ..
  have hd : d.length≤Y := le_max_right ..
  have hs := divSubtract_runs (sqrt := sqrt) {quotient:=q,dividend:=xs,sqrtPairs:=ps} false u d
  let C := divSubtractEnd {quotient:=q,dividend:=xs,sqrtPairs:=ps} false u d
  have hS : EvalsToInTime (divStepIn sqrt) _ (some C) (Y+1) := hs
  have hStart := hS
  by_cases hb : v.2=true
  · let Q := (!v.2)::q
    have hc : C=divAt .keepOriginal
        {quotient:=Q,dividend:=xs,sqrtPairs:=ps,difference:=v.1.reverse,remainderCopy:=u.reverse,divisorCopy:=d.reverse} := by
      change divAt (divChoice v.2) _=_
      rw [show divChoice v.2 = DivLabel.keepOriginal by simp [divChoice,hb]]
      simp only [List.append_nil]
      rfl
    rw [hc] at hStart
    have h₁ := divKeepOriginal_runs (sqrt := sqrt)
      {quotient:=Q,dividend:=xs,sqrtPairs:=ps,difference:=v.1.reverse,divisorCopy:=d.reverse} u.reverse
    have h₂ := divClearDifference_runs (sqrt := sqrt) {quotient:=Q,dividend:=xs,sqrtPairs:=ps,divisorCopy:=d.reverse,remainder:=u} v.1.reverse
    have h₃ := divRestoreDivisor_runs (sqrt := sqrt) {quotient:=Q,dividend:=xs,sqrtPairs:=ps,remainder:=u} d.reverse
    have h₁' : EvalsToInTime (divStepIn sqrt)
        (divAt .keepOriginal {quotient:=Q,dividend:=xs,sqrtPairs:=ps,difference:=v.1.reverse,remainderCopy:=u.reverse,divisorCopy:=d.reverse})
        (some (divAt .clearDifference {quotient:=Q,dividend:=xs,sqrtPairs:=ps,difference:=v.1.reverse,divisorCopy:=d.reverse,remainder:=u}))
        (u.length+1) := by simpa only [List.map_id_fun,id,List.reverse_reverse,List.append_nil,List.length_reverse,List.length_cons] using h₁
    rw [List.length_reverse,hv] at h₂
    have h₃' : EvalsToInTime (divStepIn sqrt)
        (divAt .restoreDivisor {quotient:=Q,dividend:=xs,sqrtPairs:=ps,remainder:=u,divisorCopy:=d.reverse})
        (some (divAt .row {quotient:=Q,dividend:=xs,sqrtPairs:=ps,divisor:=d,remainder:=u})) (d.length+1) := by
      simpa only [List.map_id_fun,id,List.reverse_reverse,List.append_nil,List.length_reverse] using h₃
    have h := EvalsToInTime.trans _ _ _ _ _ _
      (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ hStart h₁') h₂) h₃'
    have hRun : divTrialResult d u=(!v.2,u) := by
      change (!v.2,if v.2 then u else v.1)=(!v.2,u)
      rw [if_pos hb]
    rw [hRun]
    exact divEnlargeTime h (by omega)
  · let Q := (!v.2)::q
    have hc : C=divAt .keepDifference
        {quotient:=Q,dividend:=xs,sqrtPairs:=ps,difference:=v.1.reverse,remainderCopy:=u.reverse,divisorCopy:=d.reverse} := by
      change divAt (divChoice v.2) _=_
      rw [show divChoice v.2 = DivLabel.keepDifference by simp [divChoice,hb]]
      simp only [List.append_nil]
      rfl
    rw [hc] at hStart
    have h₁ := divKeepDifference_runs (sqrt := sqrt)
      {quotient:=Q,dividend:=xs,sqrtPairs:=ps,remainderCopy:=u.reverse,divisorCopy:=d.reverse} v.1.reverse
    have h₂ := divClearOriginal_runs (sqrt := sqrt) {quotient:=Q,dividend:=xs,sqrtPairs:=ps,divisorCopy:=d.reverse,remainder:=v.1} u.reverse
    have h₃ := divRestoreDivisor_runs (sqrt := sqrt) {quotient:=Q,dividend:=xs,sqrtPairs:=ps,remainder:=v.1} d.reverse
    have h₁' : EvalsToInTime (divStepIn sqrt)
        (divAt .keepDifference {quotient:=Q,dividend:=xs,sqrtPairs:=ps,difference:=v.1.reverse,remainderCopy:=u.reverse,divisorCopy:=d.reverse})
        (some (divAt .clearOriginal {quotient:=Q,dividend:=xs,sqrtPairs:=ps,remainderCopy:=u.reverse,divisorCopy:=d.reverse,remainder:=v.1}))
        (Y+1) := by simpa only [List.map_id_fun,id,List.reverse_reverse,List.append_nil,List.length_reverse,hv] using h₁
    rw [List.length_reverse] at h₂
    have h₃' : EvalsToInTime (divStepIn sqrt)
        (divAt .restoreDivisor {quotient:=Q,dividend:=xs,sqrtPairs:=ps,remainder:=v.1,divisorCopy:=d.reverse})
        (some (divAt .row {quotient:=Q,dividend:=xs,sqrtPairs:=ps,divisor:=d,remainder:=v.1})) (d.length+1) := by
      simpa only [List.map_id_fun,id,List.reverse_reverse,List.append_nil,List.length_reverse] using h₃
    have h := EvalsToInTime.trans _ _ _ _ _ _
      (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ hStart h₁') h₂) h₃'
    have hRun : divTrialResult d u=(!v.2,v.1) := by
      change (!v.2,if v.2 then u else v.1)=(!v.2,v.1)
      rw [if_neg hb]
    rw [hRun]
    exact divEnlargeTime h (by omega)

private noncomputable def divRow_runs (d r q xs : List Bool) (a : Bool) :
    EvalsToInTime binaryDivisionMachine.step
      (divAt .row {divisor:=d,remainder:=r,quotient:=q,dividend:=a::xs})
      (some (divAt .row {divisor:=d,remainder:=(divRunRow d r a).2,quotient:=(divRunRow d r a).1::q,dividend:=xs}))
      (4*(max d.length r.length+1)+5) := by
  have ha := divSteps_one (sqrt := false) (divRow_cons {divisor:=d,remainder:=r,quotient:=q} a xs)
  have ht := divTrial_runs false d (a::r) q xs []
  refine divEnlargeTime (sqrt := false) (EvalsToInTime.trans _ _ _ _ _ _ ha ht) ?_
  have hY : max (a::r).length d.length≤max d.length r.length+1 := by
    change max (r.length+1) d.length≤_
    exact max_le (Nat.succ_le_succ (le_max_right ..)) ((le_max_left ..).trans (Nat.le_succ _))
  omega

private def divRunRows (d : List Bool) (x : List Bool × List Bool) (a : Bool) : List Bool × List Bool :=
  let v := divRunRow d x.2 a
  (v.1::x.1,v.2)

private def divOutputWord (q r : List Bool) : List (Option Bool) :=
  (q.map some).reverse++none::(r.map some).reverse

private noncomputable def divRows_runs (d r q xs : List Bool) :
    let result := xs.foldl (divRunRows d) (q,r)
    EvalsToInTime binaryDivisionMachine.step (divAt .row {divisor:=d,remainder:=r,quotient:=q,dividend:=xs})
      (some (divCfg none divBlank {output:=divOutputWord result.1 result.2}))
      ((xs.length+1)*(6*(max d.length r.length+xs.length)+q.length+xs.length+12)) := by
  intro result
  induction xs generalizing r q with
  | nil =>
    have h₀ := divSteps_one (divRow_nil {divisor:=d,remainder:=r,quotient:=q})
    have h₁ := divClearDivisor_runs (sqrt := false) {remainder:=r,quotient:=q} d
    have h₂ := divEmitRemainder_runs (sqrt := false) {quotient:=q} r
    have h₃ := divEmitQuotient_runs (sqrt := false) {output:=none::(r.map some).reverse} q
    have h := EvalsToInTime.trans _ _ _ _ _ _
      (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ h₀ h₁)
        (by simpa only [List.append_nil] using h₂)) h₃
    refine divEnlargeTime h ?_
    have hd := le_max_left d.length r.length
    have hr := le_max_right d.length r.length
    simp only [List.length_nil,Nat.add_zero,Nat.zero_add,one_mul]
    omega
  | cons a xs ih =>
    let v := divRunRow d r a
    have h := EvalsToInTime.trans _ _ _ _ _ _ (divRow_runs d r q xs a) (ih v.2 (v.1::q))
    refine divEnlargeTime h ?_
    have hv : max d.length v.2.length≤max d.length r.length+1 :=
      max_le ((le_max_left ..).trans (Nat.le_succ _)) (divRunRow_length d r a)
    let B := 6*(max d.length r.length+(xs.length+1))+q.length+(xs.length+1)+12
    have hT : 6*(max d.length v.2.length+xs.length)+(v.1::q).length+xs.length+12≤B := by
      unfold B
      simp only [List.length_cons]
      omega
    calc
      _ ≤ (xs.length+1)*B+B := Nat.add_le_add (Nat.mul_le_mul_left _ hT) (by unfold B; omega)
      _ = _ := by simp only [List.length_cons,B]; ring

private theorem divFold_exact (xs ys : List Bool) :
    xs.reverse.foldl (divRunRows ys) ([],[]) =
      ((binaryDivideColumns ys xs).quotient,(binaryDivideColumns ys xs).remainder) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [List.reverse_cons,List.foldl_append,ih]
    simp only [List.foldl_cons,List.foldl_nil,divRunRows,divRunRow,binaryDivideColumns]
    split <;> simp_all

def binaryDivisionColumnsWord (xs : List (Bool × Bool)) : List (Option Bool) :=
  let v := binaryDivideColumns (xs.map Prod.snd) (xs.map Prod.fst)
  divOutputWord v.quotient v.remainder

/-- Long division yields both the quotient and the remainder on one tape. Both digit
strings are written most-significant first and the separator is `none`. -/
noncomputable def binaryDivisionColumns_polytime :
    TM2ComputableInPolyTime (fun xs : List (Bool × Bool) => xs) (fun ys : List (Option Bool) => ys)
      binaryDivisionColumnsWord where
  tm := binaryDivisionMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 32*(Polynomial.X+1)^2
  outputsFun := fun xs => by
    let a := xs.map Prod.fst
    let b := xs.map Prod.snd
    let z := binaryDivisionColumnsWord xs
    have ha : a.length=xs.length := List.length_map Prod.fst
    have hb : b.length=xs.length := List.length_map Prod.snd
    have h₀ := divParse_runs {} xs
    have h₁ := divPrepare_runs {dividend:=a.reverse} b.reverse
    have h₂ := divRows_runs b [] [] a.reverse
    have h₀' : EvalsToInTime binaryDivisionMachine.step (divAt .parse {input:=xs})
        (some (divAt .prepare {dividend:=a.reverse,divisorCopy:=b.reverse})) (xs.length+1) := by
      simpa only [List.append_nil,a,b] using h₀
    have h₁' : EvalsToInTime binaryDivisionMachine.step (divAt .prepare {dividend:=a.reverse,divisorCopy:=b.reverse})
        (some (divAt .row {dividend:=a.reverse,divisor:=b})) (xs.length+1) := by
      simpa only [List.map_id_fun,id,List.reverse_reverse,List.append_nil,List.length_reverse,hb] using h₁
    have h₂' : EvalsToInTime binaryDivisionMachine.step (divAt .row {dividend:=a.reverse,divisor:=b})
        (some (divCfg none divBlank {output:=z})) ((xs.length+1)*(6*(xs.length+xs.length)+xs.length+12)) := by
      simpa only [divFold_exact,List.length_nil,max_zero,List.length_reverse,ha,hb,Nat.add_zero,z,
        binaryDivisionColumnsWord,a,b] using h₂
    have hin : initList binaryDivisionMachine xs=divAt .parse {input:=xs} := by
      refine congrArg (fun S : ∀ k, List (divAlphabet k) => ({l:=some .parse,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
      funext k
      cases k <;> rfl
    have hout : haltList binaryDivisionMachine z=divCfg none divBlank {output:=z} := by
      refine congrArg (fun S : ∀ k, List (divAlphabet k) => ({l:=none,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
      funext k
      cases k <;> rfl
    change TM2OutputsInTime binaryDivisionMachine (xs.map id) (some (z.map id))
      ((32*(Polynomial.X+1)^2 : Polynomial ℕ).eval xs.length)
    simp only [List.map_id_fun,id,TM2OutputsInTime,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,hin]
    change EvalsToInTime binaryDivisionMachine.step _ (some (haltList binaryDivisionMachine z)) _
    rw [hout]
    refine divEnlargeTime (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ h₀' h₁') h₂') ?_
    nlinarith


private def sqrtParse_runs (x : DivData) (xs acc : List (Bool × Bool)) :
    EvalsToInTime (divStepIn true) (divAt .parse {x with input:=xs,sqrtPairs:=acc})
      (some (divAt .row {x with input:=[],sqrtPairs:=xs.reverse++acc})) (xs.length+1) := by
  let start (xs acc : List (Bool × Bool)) := divAt .parse {x with input:=xs,sqrtPairs:=acc}
  let finish (ys : List (Bool × Bool)) := divAt .row {x with input:=[],sqrtPairs:=ys}
  simpa only [List.map_id_fun,id] using
    (divTransferRun (sqrt := true) id start finish
      (by
        intro a xs ys
        refine congrArg (fun S : ∀ k, List (divAlphabet k) => some
          ({l:=some .parse,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
        funext k
        cases k <;> rfl)
      (by
        intro ys
        refine congrArg (fun S : ∀ k, List (divAlphabet k) => some
          ({l:=some .row,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
        funext k
        cases k <;> rfl)
      xs acc)

private def sqrtClearTrial_runs (x : DivData) (d : List Bool) :
    EvalsToInTime (divStepIn true) (divAt .sqrtClearTrial {x with divisor:=d})
      (some (divAt .sqrtCopyRoot {x with divisor:=[]})) (d.length+1) := by
  refine divDiscardRun (sqrt := true) (fun d => divAt .sqrtClearTrial {x with divisor:=d}) _ ?_ ?_ d
  · intro a xs
    refine congrArg (fun S : ∀ k, List (divAlphabet k) => some
      ({l:=some .sqrtClearTrial,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
    funext k
    cases k <;> rfl
  · refine congrArg (fun S : ∀ k, List (divAlphabet k) => some
      ({l:=some .sqrtCopyRoot,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
    funext k
    cases k <;> rfl

private def sqrtCopyRoot_runs (x : DivData) (q : List Bool) :
    EvalsToInTime (divStepIn true) (divAt .sqrtCopyRoot {x with quotient:=q})
      (some (divAt .sqrtRestoreRoot {x with quotient:=[],sqrtRootCopy:=q.reverse++x.sqrtRootCopy}))
      (q.length+1) := by
  let start (q acc : List Bool) := divAt .sqrtCopyRoot {x with quotient:=q,sqrtRootCopy:=acc}
  let finish (acc : List Bool) := divAt .sqrtRestoreRoot {x with quotient:=[],sqrtRootCopy:=acc}
  simpa only [List.map_id_fun,id] using
    (divTransferRun (sqrt := true) id start finish
      (by
        intro a xs ys
        refine congrArg (fun S : ∀ k, List (divAlphabet k) => some
          ({l:=some .sqrtCopyRoot,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
        funext k
        cases k <;> rfl)
      (by
        intro ys
        refine congrArg (fun S : ∀ k, List (divAlphabet k) => some
          ({l:=some .sqrtRestoreRoot,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
        funext k
        cases k <;> rfl)
      q x.sqrtRootCopy)

private def sqrtRestoreRoot_runs (x : DivData) (rev q : List Bool) :
    EvalsToInTime (divStepIn true)
      (divAt .sqrtRestoreRoot {x with sqrtRootCopy:=rev,quotient:=q,divisor:=q})
      (some (divSubtractAt false
        {x with sqrtRootCopy:=[],quotient:=rev.reverse++q,divisor:=true::false::(rev.reverse++q)}))
      (rev.length+1) := by
  let start (rev q : List Bool) := divAt .sqrtRestoreRoot {x with sqrtRootCopy:=rev,quotient:=q,divisor:=q}
  let finish (q : List Bool) := divSubtractAt false {x with sqrtRootCopy:=[],quotient:=q,divisor:=true::false::q}
  simpa only [List.map_id_fun,id] using
    (divTransferRun (sqrt := true) id start finish
      (by
        intro a xs ys
        refine congrArg (fun S : ∀ k, List (divAlphabet k) => some
          ({l:=some .sqrtRestoreRoot,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
        funext k
        cases k <;> rfl)
      (by
        intro ys
        refine congrArg (fun S : ∀ k, List (divAlphabet k) => some
          ({l:=some .subtract,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
        funext k
        cases k <;> rfl)
      rev q)

private theorem sqrtRow_cons (d r q : List Bool) (ps : List (Bool × Bool)) (a b : Bool) :
    divStepIn true (divAt .row {divisor:=d,remainder:=r,quotient:=q,sqrtPairs:=(a,b)::ps}) =
      some (divAt .sqrtClearTrial {divisor:=d,remainder:=a::b::r,quotient:=q,sqrtPairs:=ps}) := by
  refine congrArg (fun S : ∀ k, List (divAlphabet k) => some
    ({l:=some .sqrtClearTrial,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
  funext k
  cases k <;> rfl

private theorem sqrtRow_nil (x : DivData) :
    divStepIn true (divAt .row {x with sqrtPairs:=[]}) =
      some (divAt .clearDivisor {x with sqrtPairs:=[]}) := by
  refine congrArg (fun S : ∀ k, List (divAlphabet k) => some
    ({l:=some .clearDivisor,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
  funext k
  cases k <;> rfl

private theorem sqrtRow_exact (done : List (Bool × Bool)) (a b : Bool) :
    let before := binarySquareRoot done
    let after := binarySquareRoot ((a,b)::done)
    let trial := true::false::before.root
    let z := divTrialResult trial (a::b::before.remainder)
    (z.1::before.root,z.2)=(after.root,after.remainder) := by
  dsimp only [divTrialResult,binarySquareRoot]
  cases (binarySubtractColumns false
    (binaryPadColumns (a::b::(binarySquareRoot done).remainder) (true::false::(binarySquareRoot done).root))).2 <;> rfl

private noncomputable def sqrtRow_runs (d : List Bool) (done ps : List (Bool × Bool)) (a b : Bool)
    (hd : d.length≤done.length+2) :
    let before := binarySquareRoot done
    let after := binarySquareRoot ((a,b)::done)
    EvalsToInTime (divStepIn true)
      (divAt .row {divisor:=d,remainder:=before.remainder,quotient:=before.root,sqrtPairs:=(a,b)::ps})
      (some (divAt .row
        {divisor:=true::false::before.root,remainder:=after.remainder,quotient:=after.root,sqrtPairs:=ps}))
      (16*(done.length+1)+16) := by
  intro before after
  let u := a::b::before.remainder
  let trial := true::false::before.root
  let x : DivData := {remainder:=u,sqrtPairs:=ps}
  have h₀ := divSteps_one (sqrt := true) (sqrtRow_cons d before.remainder before.root ps a b)
  have h₁ := sqrtClearTrial_runs {x with quotient:=before.root} d
  have h₂ := sqrtCopyRoot_runs x before.root
  have h₃ := sqrtRestoreRoot_runs x before.root.reverse []
  have h₄ := divTrial_runs true trial u before.root [] ps
  have hEq := sqrtRow_exact done a b
  have hx : x.sqrtRootCopy=[] := rfl
  rw [hx,List.append_nil] at h₂
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at h₃
  have h := EvalsToInTime.trans _ _ _ _ _ _
    (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _
      (EvalsToInTime.trans _ _ _ _ _ _ h₀ h₁) h₂) h₃) h₄
  have hEq₁ : (divTrialResult trial u).1::before.root=after.root := congrArg Prod.fst hEq
  have hEq₂ : (divTrialResult trial u).2=after.remainder := congrArg Prod.snd hEq
  rw [hEq₁,hEq₂] at h
  refine divEnlargeTime (sqrt := true) h ?_
  have hcost := binarySquareRoot_cost done
  have hq : before.root.length=done.length := hcost.1
  have hr : before.remainder.length≤2*done.length := hcost.2.1
  have hm : max u.length trial.length≤2*done.length+2 := by
    refine max_le ?_ ?_
    · change before.remainder.length+1+1≤_
      omega
    · change before.root.length+1+1≤_
      omega
  omega

private noncomputable def sqrtRows_runs (ps done : List (Bool × Bool)) (d : List Bool) (hd : d.length≤done.length+2) :
    let before := binarySquareRoot done
    let z := binarySquareRoot (ps.reverse++done)
    EvalsToInTime (divStepIn true)
      (divAt .row {divisor:=d,remainder:=before.remainder,quotient:=before.root,sqrtPairs:=ps})
      (some (divCfg none divBlank {output:=divOutputWord z.root z.remainder}))
      ((ps.length+1)*(16*(ps.length+done.length+1)+16)) := by
  intro before z
  induction ps generalizing done d with
  | nil =>
    have h₀ := divSteps_one (sqrt := true) (sqrtRow_nil {divisor:=d,remainder:=before.remainder,quotient:=before.root})
    have h₁ := divClearDivisor_runs (sqrt := true) {remainder:=before.remainder,quotient:=before.root} d
    have h₂ := divEmitRemainder_runs (sqrt := true) {quotient:=before.root} before.remainder
    have h₃ := divEmitQuotient_runs (sqrt := true) {output:=none::(before.remainder.map some).reverse} before.root
    simp only [List.append_nil] at h₂
    have h := EvalsToInTime.trans _ _ _ _ _ _
      (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ h₀ h₁) h₂) h₃
    refine divEnlargeTime (sqrt := true) h ?_
    have hcost := binarySquareRoot_cost done
    have hq : before.root.length=done.length := hcost.1
    have hr : before.remainder.length≤2*done.length := hcost.2.1
    simp only [List.length_nil,Nat.add_zero,Nat.zero_add,one_mul]
    omega
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    let trial := true::false::before.root
    have hd' : trial.length≤((a,b)::done).length+2 := by
      have hh : before.root.length=done.length := (binarySquareRoot_cost done).1
      change before.root.length+1+1≤done.length+1+2
      omega
    have h₁ := sqrtRow_runs d done ps a b hd
    have h₂ := ih ((a,b)::done) trial hd'
    have h := EvalsToInTime.trans _ _ _ _ _ _ h₁ h₂
    have he : (((a,b)::ps).reverse++done)=ps.reverse++(a,b)::done := by
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    change EvalsToInTime (divStepIn true) _
      (some (divCfg none divBlank {output:=divOutputWord (binarySquareRoot (((a,b)::ps).reverse++done)).root (binarySquareRoot (((a,b)::ps).reverse++done)).remainder})) _
    rw [he]
    refine divEnlargeTime (sqrt := true) h ?_
    simp only [List.length_cons]
    nlinarith

def binarySquareRootWord (xs : List (Bool × Bool)) : List (Option Bool) :=
  let z := binarySquareRoot xs
  divOutputWord z.root z.remainder

/-- The divider's finite subtraction controller also implements digit-by-digit
square root, outputting the root and remainder most-significant digit first. -/
noncomputable def binarySquareRootWord_polytime :
    TM2ComputableInPolyTime (fun xs : List (Bool × Bool) => xs) (fun ys : List (Option Bool) => ys)
      binarySquareRootWord where
  tm := binaryArithmeticMachine true
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 40*(Polynomial.X+1)^2
  outputsFun := fun xs => by
    let z := binarySquareRootWord xs
    have h₀ := sqrtParse_runs {} xs []
    have h₁ := sqrtRows_runs xs.reverse [] [] (by decide)
    simp only [List.append_nil] at h₀
    simp only [List.length_reverse,List.reverse_reverse,List.append_nil,List.length_nil,Nat.add_zero] at h₁
    have h := EvalsToInTime.trans _ _ _ _ _ _ h₀ h₁
    have hin : initList (binaryArithmeticMachine true) xs=divAt .parse {input:=xs} := by
      refine congrArg (fun S : ∀ k, List (divAlphabet k) =>
        ({l:=some .parse,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
      funext k
      cases k <;> rfl
    have hout : haltList (binaryArithmeticMachine true) z=divCfg none divBlank {output:=z} := by
      refine congrArg (fun S : ∀ k, List (divAlphabet k) =>
        ({l:=none,var:=divBlank,stk:=S} : binaryDivisionMachine.Cfg)) ?_
      funext k
      cases k <;> rfl
    change TM2OutputsInTime (binaryArithmeticMachine true) (xs.map id) (some (z.map id))
      ((40*(Polynomial.X+1)^2 : Polynomial ℕ).eval xs.length)
    simp only [List.map_id_fun,id,TM2OutputsInTime,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,hin]
    change EvalsToInTime (divStepIn true) _ (some (haltList (binaryArithmeticMachine true) z)) _
    rw [hout]
    exact divEnlargeTime (sqrt := true) h (by nlinarith)

end QMA1D

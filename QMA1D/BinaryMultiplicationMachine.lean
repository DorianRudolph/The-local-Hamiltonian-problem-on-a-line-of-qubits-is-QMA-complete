import QMA1D.BinaryColumnMachine

/-! A finite-control shift-and-add multiplier. The first pass splits the paired input;
subsequent passes keep the multiplicand and accumulate the product. -/

namespace QMA1D

open Turing StateTransition

private inductive MulStack
  | input | left | reversedLeft | right | product | sum | savedLeft
  deriving DecidableEq

private inductive MulLabel
  | parse | prepare | row | add | restore | transfer | clear
  deriving DecidableEq

private instance : Fintype MulStack :=
  ⟨{.input,.left,.reversedLeft,.right,.product,.sum,.savedLeft},by intro x; cases x <;> decide⟩

private instance : Fintype MulLabel :=
  ⟨{.parse,.prepare,.row,.add,.restore,.transfer,.clear},by intro x; cases x <;> decide⟩

private def mulAlphabet : MulStack → Type
  | .input => Bool × Bool
  | _ => Bool

private abbrev MulState := Option (Bool × Bool) × Option Bool × Option Bool × Bool

private def mulBlank : MulState := (none,none,none,false)

private def mulBorrow (s : MulState) : Bool := s.2.2.2
private def mulLeftBit (s : MulState) : Option Bool := s.2.1
private def mulRightBit (s : MulState) : Option Bool := s.2.2.1

private def mulSumBit (s : MulState) : Bool :=
  ((mulLeftBit s).getD false ^^ (mulRightBit s).getD false) ^^ mulBorrow s

private def mulNextCarry (s : MulState) : Bool :=
  let a := (mulLeftBit s).getD false
  let b := (mulRightBit s).getD false
  (a && b) || (mulBorrow s && (a || b))

private abbrev MulStmt := TM2.Stmt mulAlphabet MulLabel MulState

private def branchMulOutput (g : MulStmt) : MulStmt :=
  TM2.Stmt.branch (fun s => (mulLeftBit s).isSome)
    (TM2.Stmt.push .savedLeft (fun s => (mulLeftBit s).getD false) g) g

private def mulProgram : MulLabel → MulStmt
  | .parse => TM2.Stmt.pop .input (fun _ q => (q,none,none,false)) <|
      TM2.Stmt.branch (fun s => s.1.isSome)
        (TM2.Stmt.push .reversedLeft (fun s => (s.1.getD (false,false)).1) <|
          TM2.Stmt.push .right (fun s => (s.1.getD (false,false)).2) <|
            TM2.Stmt.load (fun _ => mulBlank) (TM2.Stmt.goto (fun _ => .parse)))
        (TM2.Stmt.goto (fun _ => .prepare))
  | .prepare => TM2.Stmt.pop .reversedLeft (fun _ a => (none,a,none,false)) <|
      TM2.Stmt.branch (fun s => (mulLeftBit s).isSome)
        (TM2.Stmt.push .left (fun s => (mulLeftBit s).getD false) <|
          TM2.Stmt.load (fun _ => mulBlank) (TM2.Stmt.goto (fun _ => .prepare)))
        (TM2.Stmt.goto (fun _ => .row))
  | .row => TM2.Stmt.pop .right (fun _ b => (none,none,b,false)) <|
      TM2.Stmt.branch (fun s => (mulRightBit s).isSome)
        (TM2.Stmt.push .product (fun _ => false) <|
          TM2.Stmt.branch (fun s => (mulRightBit s).getD false)
            (TM2.Stmt.load (fun _ => mulBlank) (TM2.Stmt.goto (fun _ => .add)))
            (TM2.Stmt.load (fun _ => mulBlank) (TM2.Stmt.goto (fun _ => .row))))
        (TM2.Stmt.goto (fun _ => .clear))
  | .add => TM2.Stmt.pop .left (fun s a => (none,a,none,mulBorrow s)) <|
      TM2.Stmt.pop .product (fun s b => (none,mulLeftBit s,b,mulBorrow s)) <|
        TM2.Stmt.branch (fun s => (mulLeftBit s).isSome || (mulRightBit s).isSome)
          (TM2.Stmt.push .sum mulSumBit <| branchMulOutput <|
            TM2.Stmt.load (fun s => (none,none,none,mulNextCarry s)) (TM2.Stmt.goto (fun _ => .add)))
          (TM2.Stmt.push .sum mulBorrow <|
            TM2.Stmt.load (fun _ => mulBlank) (TM2.Stmt.goto (fun _ => .restore)))
  | .restore => TM2.Stmt.pop .savedLeft (fun _ a => (none,a,none,false)) <|
      TM2.Stmt.branch (fun s => (mulLeftBit s).isSome)
        (TM2.Stmt.push .left (fun s => (mulLeftBit s).getD false) <|
          TM2.Stmt.load (fun _ => mulBlank) (TM2.Stmt.goto (fun _ => .restore)))
        (TM2.Stmt.goto (fun _ => .transfer))
  | .transfer => TM2.Stmt.pop .sum (fun _ a => (none,a,none,false)) <|
      TM2.Stmt.branch (fun s => (mulLeftBit s).isSome)
        (TM2.Stmt.push .product (fun s => (mulLeftBit s).getD false) <|
          TM2.Stmt.load (fun _ => mulBlank) (TM2.Stmt.goto (fun _ => .transfer)))
        (TM2.Stmt.goto (fun _ => .row))
  | .clear => TM2.Stmt.pop .left (fun _ a => (none,a,none,false)) <|
      TM2.Stmt.branch (fun s => (mulLeftBit s).isSome)
        (TM2.Stmt.load (fun _ => mulBlank) (TM2.Stmt.goto (fun _ => .clear)))
        TM2.Stmt.halt

private def binaryMultiplicationMachine : FinTM2 where
  K := MulStack
  k₀ := .input
  k₁ := .product
  Γ := mulAlphabet
  Λ := MulLabel
  main := .parse
  σ := MulState
  initialState := mulBlank
  Γk₀Fin := inferInstanceAs (Fintype (Bool × Bool))
  m := mulProgram

private structure MulData where
  input : List (Bool × Bool) := []
  left : List Bool := []
  reversedLeft : List Bool := []
  right : List Bool := []
  product : List Bool := []
  sum : List Bool := []
  savedLeft : List Bool := []

private def mulCfg (l : Option MulLabel) (s : MulState) (x : MulData) :
    binaryMultiplicationMachine.Cfg where
  l := l
  var := s
  stk k := match k with
  | .input => x.input
  | .left => x.left
  | .reversedLeft => x.reversedLeft
  | .right => x.right
  | .product => x.product
  | .sum => x.sum
  | .savedLeft => x.savedLeft

private def mulAt (l : MulLabel) (x : MulData) : binaryMultiplicationMachine.Cfg :=
  mulCfg (some l) mulBlank x

private def mulSteps_one {a b : binaryMultiplicationMachine.Cfg}
    (h : binaryMultiplicationMachine.step a=some b) :
    EvalsToInTime binaryMultiplicationMachine.step a (some b) 1 :=
  ⟨⟨1,by change binaryMultiplicationMachine.step a=some b; exact h⟩,le_rfl⟩

private theorem mulParse_cons (x : MulData) (a : Bool × Bool) (xs : List (Bool × Bool)) :
    binaryMultiplicationMachine.step (mulAt .parse {x with input:=a::xs}) =
      some (mulAt .parse {x with input:=xs,reversedLeft:=a.1::x.reversedLeft,right:=a.2::x.right}) := by
  refine congrArg (fun S : ∀ k, List (mulAlphabet k) => some
    ({l:=some .parse,var:=mulBlank,stk:=S} : binaryMultiplicationMachine.Cfg)) ?_
  funext k
  cases k <;> rfl

private theorem mulParse_nil (x : MulData) :
    binaryMultiplicationMachine.step (mulAt .parse {x with input:=[]}) =
      some (mulAt .prepare {x with input:=[]}) := by
  refine congrArg (fun S : ∀ k, List (mulAlphabet k) => some
    ({l:=some .prepare,var:=mulBlank,stk:=S} : binaryMultiplicationMachine.Cfg)) ?_
  funext k
  cases k <;> rfl

private def mulParse_runs (x : MulData) (xs : List (Bool × Bool)) :
    EvalsToInTime binaryMultiplicationMachine.step (mulAt .parse {x with input:=xs})
      (some (mulAt .prepare {x with input:=[],reversedLeft:=(xs.map Prod.fst).reverse++x.reversedLeft, right:=(xs.map Prod.snd).reverse++x.right})) (xs.length+1) := by
  induction xs generalizing x with
  | nil => simpa only [List.map_nil,List.reverse_nil,List.nil_append,List.length_nil,Nat.zero_add]
      using mulSteps_one (mulParse_nil x)
  | cons a xs ih =>
    have h := EvalsToInTime.trans _ 1 (xs.length+1) _ _ _ (mulSteps_one (mulParse_cons x a xs))
      (ih {x with reversedLeft:=a.1::x.reversedLeft,right:=a.2::x.right})
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm 1] using h


private theorem mulPrepare_cons (x : MulData) (a : Bool) (xs : List Bool) :
    binaryMultiplicationMachine.step (mulAt .prepare {x with reversedLeft:=a::xs}) =
      some (mulAt .prepare {x with reversedLeft:=xs,left:=a::x.left}) := by
  refine congrArg (fun S : ∀ k, List (mulAlphabet k) => some
    ({l:=some .prepare,var:=mulBlank,stk:=S} : binaryMultiplicationMachine.Cfg)) ?_
  funext k
  cases k <;> rfl

private theorem mulPrepare_nil (x : MulData) :
    binaryMultiplicationMachine.step (mulAt .prepare {x with reversedLeft:=[]}) =
      some (mulAt .row {x with reversedLeft:=[]}) := by
  refine congrArg (fun S : ∀ k, List (mulAlphabet k) => some
    ({l:=some .row,var:=mulBlank,stk:=S} : binaryMultiplicationMachine.Cfg)) ?_
  funext k
  cases k <;> rfl

private def mulPrepare_runs (x : MulData) (xs : List Bool) :
    EvalsToInTime binaryMultiplicationMachine.step (mulAt .prepare {x with reversedLeft:=xs})
      (some (mulAt .row {x with reversedLeft:=[],left:=xs.reverse++x.left})) (xs.length+1) := by
  induction xs generalizing x with
  | nil => simpa only [List.reverse_nil,List.nil_append,List.length_nil,Nat.zero_add]
      using mulSteps_one (mulPrepare_nil x)
  | cons a xs ih =>
    have h := EvalsToInTime.trans _ 1 (xs.length+1) _ _ _ (mulSteps_one (mulPrepare_cons x a xs))
      (ih {x with left:=a::x.left})
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm 1] using h

private theorem mulRestore_cons (x : MulData) (a : Bool) (xs : List Bool) :
    binaryMultiplicationMachine.step (mulAt .restore {x with savedLeft:=a::xs}) =
      some (mulAt .restore {x with savedLeft:=xs,left:=a::x.left}) := by
  refine congrArg (fun S : ∀ k, List (mulAlphabet k) => some
    ({l:=some .restore,var:=mulBlank,stk:=S} : binaryMultiplicationMachine.Cfg)) ?_
  funext k
  cases k <;> rfl

private theorem mulRestore_nil (x : MulData) :
    binaryMultiplicationMachine.step (mulAt .restore {x with savedLeft:=[]}) =
      some (mulAt .transfer {x with savedLeft:=[]}) := by
  refine congrArg (fun S : ∀ k, List (mulAlphabet k) => some
    ({l:=some .transfer,var:=mulBlank,stk:=S} : binaryMultiplicationMachine.Cfg)) ?_
  funext k
  cases k <;> rfl

private def mulRestore_runs (x : MulData) (xs : List Bool) :
    EvalsToInTime binaryMultiplicationMachine.step (mulAt .restore {x with savedLeft:=xs})
      (some (mulAt .transfer {x with savedLeft:=[],left:=xs.reverse++x.left})) (xs.length+1) := by
  induction xs generalizing x with
  | nil => simpa only [List.reverse_nil,List.nil_append,List.length_nil,Nat.zero_add]
      using mulSteps_one (mulRestore_nil x)
  | cons a xs ih =>
    have h := EvalsToInTime.trans _ 1 (xs.length+1) _ _ _ (mulSteps_one (mulRestore_cons x a xs))
      (ih {x with left:=a::x.left})
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm 1] using h

private theorem mulTransfer_cons (x : MulData) (a : Bool) (xs : List Bool) :
    binaryMultiplicationMachine.step (mulAt .transfer {x with sum:=a::xs}) =
      some (mulAt .transfer {x with sum:=xs,product:=a::x.product}) := by
  refine congrArg (fun S : ∀ k, List (mulAlphabet k) => some
    ({l:=some .transfer,var:=mulBlank,stk:=S} : binaryMultiplicationMachine.Cfg)) ?_
  funext k
  cases k <;> rfl

private theorem mulTransfer_nil (x : MulData) :
    binaryMultiplicationMachine.step (mulAt .transfer {x with sum:=[]}) =
      some (mulAt .row {x with sum:=[]}) := by
  refine congrArg (fun S : ∀ k, List (mulAlphabet k) => some
    ({l:=some .row,var:=mulBlank,stk:=S} : binaryMultiplicationMachine.Cfg)) ?_
  funext k
  cases k <;> rfl

private def mulTransfer_runs (x : MulData) (xs : List Bool) :
    EvalsToInTime binaryMultiplicationMachine.step (mulAt .transfer {x with sum:=xs})
      (some (mulAt .row {x with sum:=[],product:=xs.reverse++x.product})) (xs.length+1) := by
  induction xs generalizing x with
  | nil => simpa only [List.reverse_nil,List.nil_append,List.length_nil,Nat.zero_add]
      using mulSteps_one (mulTransfer_nil x)
  | cons a xs ih =>
    have h := EvalsToInTime.trans _ 1 (xs.length+1) _ _ _ (mulSteps_one (mulTransfer_cons x a xs))
      (ih {x with product:=a::x.product})
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm 1] using h

private theorem mulClear_cons (x : MulData) (a : Bool) (xs : List Bool) :
    binaryMultiplicationMachine.step (mulAt .clear {x with left:=a::xs}) =
      some (mulAt .clear {x with left:=xs}) := by
  refine congrArg (fun S : ∀ k, List (mulAlphabet k) => some
    ({l:=some .clear,var:=mulBlank,stk:=S} : binaryMultiplicationMachine.Cfg)) ?_
  funext k
  cases k <;> rfl

private theorem mulClear_nil (x : MulData) :
    binaryMultiplicationMachine.step (mulAt .clear {x with left:=[]}) =
      some (mulCfg none mulBlank {x with left:=[]}) := by
  refine congrArg (fun S : ∀ k, List (mulAlphabet k) => some
    ({l:=none,var:=mulBlank,stk:=S} : binaryMultiplicationMachine.Cfg)) ?_
  funext k
  cases k <;> rfl

private def mulClear_runs (x : MulData) (xs : List Bool) :
    EvalsToInTime binaryMultiplicationMachine.step (mulAt .clear {x with left:=xs})
      (some (mulCfg none mulBlank {x with left:=[]})) (xs.length+1) := by
  induction xs with
  | nil => simpa only [List.length_nil,Nat.zero_add] using mulSteps_one (mulClear_nil x)
  | cons a xs ih =>
    have h := EvalsToInTime.trans _ 1 (xs.length+1) _ _ _ (mulSteps_one (mulClear_cons x a xs)) ih
    simpa only [List.length_cons,Nat.add_comm 1] using h

private theorem mulRow_step (x : MulData) (b : Bool) (r : List Bool) :
    binaryMultiplicationMachine.step (mulAt .row {x with right:=b::r}) =
      some (mulAt (if b then .add else .row) {x with right:=r,product:=false::x.product}) := by
  cases b
  all_goals
    refine congrArg (fun S : ∀ k, List (mulAlphabet k) => some
      ({l:=some _,var:=mulBlank,stk:=S} : binaryMultiplicationMachine.Cfg)) ?_
    funext k
    cases k <;> rfl

private theorem mulRow_nil (x : MulData) :
    binaryMultiplicationMachine.step (mulAt .row {x with right:=[]}) =
      some (mulAt .clear {x with right:=[]}) := by
  refine congrArg (fun S : ∀ k, List (mulAlphabet k) => some
    ({l:=some .clear,var:=mulBlank,stk:=S} : binaryMultiplicationMachine.Cfg)) ?_
  funext k
  cases k <;> rfl


private def mulAddAt (carry : Bool) (x : MulData) : binaryMultiplicationMachine.Cfg :=
  mulCfg (some .add) (none,none,none,carry) x

private def mulColumn (carry a b : Bool) : Bool × Bool :=
  let v := binaryAddLE carry [(a,b)]
  (v.headD false,v.getLastD false)

private theorem binaryAddLE_cons_mulColumn (c a b : Bool) (xs : List (Bool × Bool)) :
    binaryAddLE c ((a,b)::xs)=(mulColumn c a b).1::binaryAddLE (mulColumn c a b).2 xs := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem mulAdd_nil (x : MulData) (c : Bool) :
    binaryMultiplicationMachine.step (mulAddAt c {x with left:=[],product:=[]}) =
      some (mulAt .restore {x with left:=[],product:=[],sum:=c::x.sum}) := by
  refine congrArg (fun S : ∀ k, List (mulAlphabet k) => some
    ({l:=some .restore,var:=mulBlank,stk:=S} : binaryMultiplicationMachine.Cfg)) ?_
  funext k
  cases k <;> rfl

private theorem mulAdd_both (x : MulData) (c a b : Bool) (xs ys : List Bool) :
    binaryMultiplicationMachine.step (mulAddAt c {x with left:=a::xs,product:=b::ys}) =
      some (mulAddAt (mulColumn c a b).2 {x with left:=xs,product:=ys,sum:=(mulColumn c a b).1::x.sum, savedLeft:=a::x.savedLeft}) := by
  cases c <;> cases a <;> cases b
  all_goals
    refine congrArg (fun S : ∀ k, List (mulAlphabet k) => some
      ({l:=some .add,var:=(none,none,none,_),stk:=S} : binaryMultiplicationMachine.Cfg)) ?_
    funext k
    cases k <;> rfl

private theorem mulAdd_left (x : MulData) (c a : Bool) (xs : List Bool) :
    binaryMultiplicationMachine.step (mulAddAt c {x with left:=a::xs,product:=[]}) =
      some (mulAddAt (mulColumn c a false).2 {x with left:=xs,product:=[],sum:=(mulColumn c a false).1::x.sum, savedLeft:=a::x.savedLeft}) := by
  cases c <;> cases a
  all_goals
    refine congrArg (fun S : ∀ k, List (mulAlphabet k) => some
      ({l:=some .add,var:=(none,none,none,_),stk:=S} : binaryMultiplicationMachine.Cfg)) ?_
    funext k
    cases k <;> rfl

private theorem mulAdd_right (x : MulData) (c b : Bool) (ys : List Bool) :
    binaryMultiplicationMachine.step (mulAddAt c {x with left:=[],product:=b::ys}) =
      some (mulAddAt (mulColumn c false b).2 {x with left:=[],product:=ys,sum:=(mulColumn c false b).1::x.sum}) := by
  cases c <;> cases b
  all_goals
    refine congrArg (fun S : ∀ k, List (mulAlphabet k) => some
      ({l:=some .add,var:=(none,none,none,_),stk:=S} : binaryMultiplicationMachine.Cfg)) ?_
    funext k
    cases k <;> rfl

private theorem mulPad_nil (xs : List Bool) :
    binaryPadColumns xs []=xs.map (fun b => (b,false)) := by cases xs <;> rfl

private noncomputable def mulAdd_runs_bounded (N : ℕ) :
    ∀ (x : MulData) (c : Bool) (xs ys : List Bool), xs.length+ys.length≤N →
    EvalsToInTime binaryMultiplicationMachine.step (mulAddAt c {x with left:=xs,product:=ys})
      (some (mulAt .restore {x with left:=[],product:=[],sum:=(binaryAddLE c (binaryPadColumns xs ys)).reverse++x.sum, savedLeft:=xs.reverse++x.savedLeft})) (max xs.length ys.length+1) := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro x c xs ys hN
    cases xs with
    | nil =>
      cases ys with
      | nil =>
        simpa only [binaryPadColumns,List.map_nil,binaryAddLE,List.reverse_singleton,List.singleton_append,
          List.reverse_nil,List.nil_append,List.length_nil,max_self,Nat.zero_add] using mulSteps_one (mulAdd_nil x c)
      | cons b ys =>
        have h := EvalsToInTime.trans _ 1 (max 0 ys.length+1) _ _ _ (mulSteps_one (mulAdd_right x c b ys))
          (ih ys.length (by simp only [List.length_nil,List.length_cons,Nat.zero_add] at hN; omega)
            {x with sum:=(mulColumn c false b).1::x.sum} (mulColumn c false b).2 [] ys (by simp))
        simpa only [binaryPadColumns,List.map_cons,binaryAddLE_cons_mulColumn,List.reverse_cons,List.reverse_nil,
          List.nil_append,List.append_assoc,List.singleton_append,List.length_cons,List.length_nil,zero_max,Nat.add_comm 1] using h
    | cons a xs =>
      cases ys with
      | nil =>
        have h := EvalsToInTime.trans _ 1 (max xs.length 0+1) _ _ _ (mulSteps_one (mulAdd_left x c a xs))
          (ih xs.length (by simp only [List.length_cons,List.length_nil,Nat.add_zero] at hN; omega)
            {x with sum:=(mulColumn c a false).1::x.sum,savedLeft:=a::x.savedLeft}
            (mulColumn c a false).2 xs [] (by simp))
        simpa only [binaryPadColumns,List.map_cons,binaryAddLE_cons_mulColumn,List.reverse_cons,List.append_assoc,
          List.singleton_append,List.length_cons,List.length_nil,max_zero,Nat.add_comm 1,mulPad_nil] using h
      | cons b ys =>
        have h := EvalsToInTime.trans _ 1 (max xs.length ys.length+1) _ _ _ (mulSteps_one (mulAdd_both x c a b xs ys))
          (ih (xs.length+ys.length) (by simp only [List.length_cons] at hN; omega)
            {x with sum:=(mulColumn c a b).1::x.sum,savedLeft:=a::x.savedLeft}
            (mulColumn c a b).2 xs ys le_rfl)
        simpa only [binaryPadColumns,binaryAddLE_cons_mulColumn,List.reverse_cons,List.append_assoc,List.singleton_append,
          List.length_cons,Nat.succ_max_succ,Nat.add_comm 1] using h

private noncomputable def mulAdd_runs (x : MulData) (c : Bool) (xs ys : List Bool) :
    EvalsToInTime binaryMultiplicationMachine.step (mulAddAt c {x with left:=xs,product:=ys})
      (some (mulAt .restore {x with left:=[],product:=[],sum:=(binaryAddLE c (binaryPadColumns xs ys)).reverse++x.sum, savedLeft:=xs.reverse++x.savedLeft})) (max xs.length ys.length+1):=
  mulAdd_runs_bounded (xs.length+ys.length) x c xs ys le_rfl

private def mulRowStep (xs z : List Bool) (b : Bool) : List Bool :=
  if b then binaryAddLE false (binaryPadColumns xs (false::z)) else false::z

private theorem mulRowStep_length (xs z : List Bool) (b : Bool) :
    (mulRowStep xs z b).length≤max xs.length z.length+2 := by
  cases b
  · exact (Nat.succ_le_succ (le_max_right ..)).trans (Nat.le_succ _)
  · change (binaryAddLE false (binaryPadColumns xs (false::z))).length≤_
    rw [binaryAddLE_length,binaryPadColumns_length,List.length_cons]
    exact Nat.succ_le_succ (max_le (by have := le_max_left xs.length z.length; omega)
      (Nat.succ_le_succ (le_max_right ..)))

private def mulEnlargeTime {a : binaryMultiplicationMachine.Cfg} {o : Option binaryMultiplicationMachine.Cfg}
    {s t : ℕ} (h : EvalsToInTime binaryMultiplicationMachine.step a o s) (h' : s≤t) :
    EvalsToInTime binaryMultiplicationMachine.step a o t :=
  ⟨h.toEvalsTo,h.steps_le_m.trans h'⟩

private noncomputable def mulRow_runs (xs z rest : List Bool) (b : Bool) :
    EvalsToInTime binaryMultiplicationMachine.step
      (mulAt .row {left:=xs,product:=z,right:=b::rest})
      (some (mulAt .row {left:=xs,product:=mulRowStep xs z b,right:=rest}))
      (3*(max xs.length z.length)+8) := by
  cases b
  · exact mulEnlargeTime (mulSteps_one (mulRow_step {left:=xs,product:=z} false rest)) (by omega)
  · let Q := binaryAddLE false (binaryPadColumns xs (false::z))
    let t := max xs.length (false::z).length+1
    have hQ : Q.length=t := by
      simp only [Q,t,binaryAddLE_length,binaryPadColumns_length]
    let h₀ := mulSteps_one (mulRow_step {left:=xs,product:=z} true rest)
    let h₁ := mulAdd_runs {right:=rest} false xs (false::z)
    let h₂ := mulRestore_runs {right:=rest,sum:=Q.reverse} xs.reverse
    let h₃ := mulTransfer_runs {right:=rest,left:=xs} Q.reverse
    have hh₂ : EvalsToInTime binaryMultiplicationMachine.step
        (mulAt .restore {right:=rest,sum:=Q.reverse,savedLeft:=xs.reverse})
        (some (mulAt .transfer {right:=rest,left:=xs,sum:=Q.reverse})) (xs.length+1) := by
      simpa only [List.reverse_reverse,List.append_nil,List.length_reverse] using h₂
    have hh₃ : EvalsToInTime binaryMultiplicationMachine.step
        (mulAt .transfer {right:=rest,left:=xs,sum:=Q.reverse})
        (some (mulAt .row {right:=rest,left:=xs,product:=Q})) (t+1) := by
      simpa only [List.reverse_reverse,List.append_nil,List.length_reverse,hQ] using h₃
    have hh₁ : EvalsToInTime binaryMultiplicationMachine.step
        (mulAt .add {right:=rest,left:=xs,product:=false::z})
        (some (mulAt .restore {right:=rest,sum:=Q.reverse,savedLeft:=xs.reverse})) t := by
      simpa only [mulAt,mulAddAt,mulBlank,List.append_nil,Q,t] using h₁
    have h := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _
      (EvalsToInTime.trans _ _ _ _ _ _ h₀ hh₁) hh₂) hh₃
    refine mulEnlargeTime h ?_
    have ht : t≤max xs.length z.length+2 := by
      unfold t
      simp only [List.length_cons]
      exact Nat.succ_le_succ (max_le (by have := le_max_left xs.length z.length; omega)
        (Nat.succ_le_succ (le_max_right ..)))
    have hx := le_max_left xs.length z.length
    omega

private theorem mulFold_exact (xs ys : List Bool) :
    ys.reverse.foldl (mulRowStep xs) []=(binaryMultiplyColumns xs ys).1 := by
  induction ys with
  | nil => rfl
  | cons b ys ih =>
    rw [List.reverse_cons,List.foldl_append,ih]
    cases b <;> rfl

private noncomputable def mulRows_runs (xs ys z : List Bool) :
    EvalsToInTime binaryMultiplicationMachine.step (mulAt .row {left:=xs,right:=ys,product:=z})
      (some (mulCfg none mulBlank {product:=ys.foldl (mulRowStep xs) z}))
      ((ys.length+1)*(3*(max xs.length z.length+2*ys.length)+8)) := by
  induction ys generalizing z with
  | nil =>
    have h₀ := mulSteps_one (mulRow_nil {left:=xs,product:=z})
    have h₁ := mulClear_runs {product:=z} xs
    have h := EvalsToInTime.trans _ _ _ _ _ _ h₀ h₁
    refine mulEnlargeTime h ?_
    simp only [List.length_nil,mul_zero,Nat.add_zero,Nat.zero_add,one_mul]
    have hx := le_max_left xs.length z.length
    omega
  | cons b ys ih =>
    let Z := mulRowStep xs z b
    have h := EvalsToInTime.trans _ _ _ _ _ _ (mulRow_runs xs z ys b) (ih Z)
    refine mulEnlargeTime h ?_
    have hZ : max xs.length Z.length≤max xs.length z.length+2 :=
      max_le ((le_max_left ..).trans (Nat.le_add_right ..)) (mulRowStep_length xs z b)
    have hT : 3*(max xs.length Z.length+2*ys.length)+8≤
        3*(max xs.length z.length+2*(ys.length+1))+8 := by omega
    let t := 3*(max xs.length z.length+2*(ys.length+1))+8
    calc
      _ ≤ (ys.length+1)*t+t := Nat.add_le_add (Nat.mul_le_mul_left _ hT) (by unfold t; omega)
      _ = _ := by simp only [List.length_cons,t]; ring

/-- Shift-and-add multiplication on the left and right columns of a paired input word, with the
exact output bits used by the executable reduction. -/
noncomputable def binaryMultiplicationColumns_polytime :
    TM2ComputableInPolyTime (fun xs : List (Bool × Bool) => xs) (fun ys : List Bool => ys)
      (fun xs => (binaryMultiplyColumns (xs.map Prod.fst) (xs.map Prod.snd)).1) where
  tm := binaryMultiplicationMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 24*(Polynomial.X+1)^2
  outputsFun := fun xs => by
    let a := xs.map Prod.fst
    let b := xs.map Prod.snd
    let z := (binaryMultiplyColumns a b).1
    have ha : a.length=xs.length := List.length_map Prod.fst
    have hb : b.length=xs.length := List.length_map Prod.snd
    have h₀ := mulParse_runs {} xs
    have h₁ := mulPrepare_runs {right:=b.reverse} a.reverse
    have h₂ := mulRows_runs a b.reverse []
    have h₀' : EvalsToInTime binaryMultiplicationMachine.step (mulAt .parse {input:=xs})
        (some (mulAt .prepare {right:=b.reverse,reversedLeft:=a.reverse})) (xs.length+1) := by
      simpa only [List.append_nil,a,b] using h₀
    have h₁' : EvalsToInTime binaryMultiplicationMachine.step (mulAt .prepare {right:=b.reverse,reversedLeft:=a.reverse})
        (some (mulAt .row {right:=b.reverse,left:=a})) (xs.length+1) := by
      simpa only [List.reverse_reverse,List.append_nil,List.length_reverse,ha] using h₁
    have h₂' : EvalsToInTime binaryMultiplicationMachine.step (mulAt .row {right:=b.reverse,left:=a})
        (some (mulCfg none mulBlank {product:=z})) ((xs.length+1)*(3*(3*xs.length)+8)) := by
      have hh : xs.length+2*xs.length=3*xs.length := by omega
      simpa only [mulFold_exact,List.length_nil,max_zero,List.length_reverse,ha,hb,hh,z] using h₂
    have hin : initList binaryMultiplicationMachine xs=mulAt .parse {input:=xs} := by
      refine congrArg (fun S : ∀ k, List (mulAlphabet k) => ({l:=some .parse,var:=mulBlank,stk:=S} : binaryMultiplicationMachine.Cfg)) ?_
      funext k
      cases k <;> rfl
    have hout : haltList binaryMultiplicationMachine z=mulCfg none mulBlank {product:=z} := by
      refine congrArg (fun S : ∀ k, List (mulAlphabet k) => ({l:=none,var:=mulBlank,stk:=S} : binaryMultiplicationMachine.Cfg)) ?_
      funext k
      cases k <;> rfl
    change TM2OutputsInTime binaryMultiplicationMachine (xs.map id) (some (z.map id))
      ((24*(Polynomial.X+1)^2 : Polynomial ℕ).eval xs.length)
    simp only [List.map_id_fun,id,TM2OutputsInTime,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,hin]
    change EvalsToInTime binaryMultiplicationMachine.step _ (some (haltList binaryMultiplicationMachine z)) _
    rw [hout]
    refine mulEnlargeTime (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ h₀' h₁') h₂') ?_
    nlinarith

end QMA1D

import QMA1D.TuringMachineIndexedRead

/-! Indexed replacement on encoded register words, preserving the other
register values and the record layout. -/

namespace QMA1D

open Turing StateTransition

abbrev RegisterWriteCell (α : Type) := Option α ⊕ RegisterCell α

private def writeRecords {α : Type} (xs : List (List α)) : List (RegisterWriteCell α) :=
  (registerRows xs).map Sum.inr

def registerWriteInput {α : Type} (p : {p : ℕ × List (List α) × List α // p.1<p.2.1.length}) :
    List (RegisterWriteCell α) :=
  p.val.2.2.reverse.map (fun x => .inl (some x))++
    Sum.inl none::(List.replicate p.val.1 (.inr none)++writeRecords p.val.2.1)

private inductive WriteStack
  | input | replacement | index | output
  deriving DecidableEq

private inductive WriteLabel
  | load | address | choose | copyRow | dropRow | insert | rest
  deriving DecidableEq

private instance : Fintype WriteStack :=
  ⟨{.input,.replacement,.index,.output},by intro k; cases k <;> decide⟩

private instance : Fintype WriteLabel :=
  ⟨{.load,.address,.choose,.copyRow,.dropRow,.insert,.rest},by intro l; cases l <;> decide⟩

private abbrev writeAlphabet (α : Type) : WriteStack → Type
  | .input => RegisterWriteCell α
  | .replacement => α
  | .index => Unit
  | .output => RegisterCell α

private abbrev WriteState (α : Type) := Option (RegisterWriteCell α) × Option α × Bool
private abbrev WriteStmt (α : Type) := TM2.Stmt (writeAlphabet α) WriteLabel (WriteState α)

section Write

variable {α : Type} [Fintype α] (blank : α)

private def writeGoto (l : WriteLabel) : WriteStmt α :=
  .load (fun _ => (none,none,false)) (.goto (fun _ => l))

private def incomingNew (s : WriteState α) : Option α :=
  s.1.bind (Sum.elim id (fun _ => none))

private def incomingOld (s : WriteState α) : Option (RegisterCell α) :=
  s.1.bind (Sum.elim (fun _ => none) some)

private def oldData (s : WriteState α) : Option α := ((incomingOld s).bind id).bind id

private def writeProgram : WriteLabel → WriteStmt α
  | .load =>
    .pop .input (fun _ a => (a,none,false)) <|
      .branch (fun s => (incomingNew s).isSome)
        (.push .replacement (fun s => (incomingNew s).getD blank) (writeGoto .load))
        (writeGoto .address)
  | .address =>
    .peek .input (fun _ a => (a,none,false)) <|
      .branch (fun s => (incomingOld s).isSome && ((incomingOld s).bind id).isNone)
        (.pop .input (fun s _ => s) <| .push .index (fun _ => ()) (writeGoto .address))
        (writeGoto .choose)
  | .choose =>
    .pop .index (fun _ a => (none,none,a.isSome)) <|
      .branch (fun s => s.2.2) (writeGoto .copyRow) (writeGoto .dropRow)
  | .copyRow =>
    .pop .input (fun _ a => (a,none,false)) <|
      .push .output (fun s => (incomingOld s).getD (some none)) <|
        .branch (fun s => (oldData s).isSome) (writeGoto .copyRow) (writeGoto .choose)
  | .dropRow =>
    .pop .input (fun _ a => (a,none,false)) <|
      .branch (fun s => (oldData s).isSome) (writeGoto .dropRow) (writeGoto .insert)
  | .insert =>
    .pop .replacement (fun _ a => (none,a,false)) <|
      .branch (fun s => s.2.1.isSome)
        (.push .output (fun s => some (some (s.2.1.getD blank))) (writeGoto .insert))
        (.push .output (fun _ => some none) (writeGoto .rest))
  | .rest =>
    .pop .input (fun _ a => (a,none,false)) <|
      .branch (fun s => (incomingOld s).isSome)
        (.push .output (fun s => (incomingOld s).getD (some none)) (writeGoto .rest))
        (.load (fun _ => (none,none,false)) .halt)

private def writeMachine : FinTM2 where
  K := WriteStack
  k₀ := .input
  k₁ := .output
  Γ := writeAlphabet α
  Λ := WriteLabel
  main := .load
  σ := WriteState α
  initialState := (none,none,false)
  Γk₀Fin := inferInstanceAs (Fintype (RegisterWriteCell α))
  m := writeProgram blank

private def writeCfg (l : Option WriteLabel) (xs : List (RegisterWriteCell α)) (repl : List α)
    (idx : List Unit) (out : List (RegisterCell α)) : (writeMachine blank).Cfg where
  l := l
  var := (none,none,false)
  stk
    | .input => xs
    | .replacement => repl
    | .index => idx
    | .output => out

private def writeAt (l : WriteLabel) (xs : List (RegisterWriteCell α)) (repl : List α)
    (idx : List Unit) (out : List (RegisterCell α)) : (writeMachine blank).Cfg :=
  writeCfg blank (some l) xs repl idx out

private def writeOne {a b : (writeMachine blank).Cfg} (h : (writeMachine blank).step a=some b) :
    EvalsToInTime (writeMachine blank).step a (some b) 1 :=
  ⟨⟨1,by change (writeMachine blank).step a=some b; exact h⟩,le_rfl⟩

private def writeExtend {a b : (writeMachine blank).Cfg} {s t : ℕ}
    (h : EvalsToInTime (writeMachine blank).step a (some b) s) (h' : s≤t) :
    EvalsToInTime (writeMachine blank).step a (some b) t :=
  ⟨h.toEvalsTo,h.steps_le_m.trans h'⟩

private def writeSequence {a b c : (writeMachine blank).Cfg} {s t : ℕ}
    (h : EvalsToInTime (writeMachine blank).step a (some b) s)
    (g : EvalsToInTime (writeMachine blank).step b (some c) t) :
    EvalsToInTime (writeMachine blank).step a (some c) (s+t) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ h g

private def writeLoad (rev : List α) (xs : List (RegisterWriteCell α)) (acc : List α) :
    EvalsToInTime (writeMachine blank).step
      (writeAt blank .load (rev.map (fun a => .inl (some a))++Sum.inl none::xs) acc [] [])
      (some (writeAt blank .address xs (rev.reverse++acc) [] [])) (rev.length+1) := by
  induction rev generalizing acc with
  | nil =>
    apply writeOne
    refine congrArg (fun S : ∀ k, List (writeAlphabet α k) => some
      ({l:=some .address,var:=(none,none,false),stk:=S} : (writeMachine blank).Cfg)) ?_
    funext k
    cases k <;> rfl
  | cons a rev ih =>
    have h : (writeMachine blank).step
        (writeAt blank .load ((a::rev).map (fun a => .inl (some a))++Sum.inl none::xs) acc [] []) =
        some (writeAt blank .load (rev.map (fun a => .inl (some a))++Sum.inl none::xs) (a::acc) [] []) := by
      refine congrArg (fun S : ∀ k, List (writeAlphabet α k) => some
        ({l:=some .load,var:=(none,none,false),stk:=S} : (writeMachine blank).Cfg)) ?_
      funext k
      cases k <;> rfl
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm 1] using
      writeSequence blank (writeOne blank h) (ih (a::acc))

private theorem writeAddressEnd (xs : List (List α)) (repl : List α) (idx : List Unit) :
    (writeMachine blank).step (writeAt blank .address (writeRecords xs) repl idx []) =
      some (writeAt blank .choose (writeRecords xs) repl idx []) := by
  cases xs with
  | nil =>
    refine congrArg (fun S : ∀ k, List (writeAlphabet α k) => some
      ({l:=some .choose,var:=(none,none,false),stk:=S} : (writeMachine blank).Cfg)) ?_
    funext k
    cases k <;> rfl
  | cons row xs =>
    cases row <;>
      refine congrArg (fun S : ∀ k, List (writeAlphabet α k) => some
        ({l:=some .choose,var:=(none,none,false),stk:=S} : (writeMachine blank).Cfg)) ?_
    all_goals funext k; cases k <;> rfl

private def writeAddress (n : ℕ) (xs : List (List α)) (repl : List α) (idx : List Unit) :
    EvalsToInTime (writeMachine blank).step
      (writeAt blank .address (List.replicate n (.inr none)++writeRecords xs) repl idx [])
      (some (writeAt blank .choose (writeRecords xs) repl (List.replicate n ()++idx) [])) (n+1) := by
  induction n generalizing idx with
  | zero => exact writeOne blank (writeAddressEnd blank xs repl idx)
  | succ n ih =>
    have h : (writeMachine blank).step
        (writeAt blank .address (Sum.inr none::(List.replicate n (.inr none)++writeRecords xs)) repl idx []) =
        some (writeAt blank .address (List.replicate n (.inr none)++writeRecords xs) repl (()::idx) []) := by
      refine congrArg (fun S : ∀ k, List (writeAlphabet α k) => some
        ({l:=some .address,var:=(none,none,false),stk:=S} : (writeMachine blank).Cfg)) ?_
      funext k
      cases k <;> rfl
    have he := EvalsToInTime.trans _ _ _ _ _ _ (writeOne blank h) (ih (()::idx))
    have hj : List.replicate n ()++()::idx=List.replicate (n+1) ()++idx := by
      rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    rw [hj] at he
    simpa only [List.replicate_succ,List.cons_append] using he

private theorem writeChoose (xs : List (RegisterWriteCell α)) (repl : List α) (idx : List Unit)
    (out : List (RegisterCell α)) :
    (writeMachine blank).step (writeAt blank .choose xs repl idx out) =
      some (writeAt blank (if idx.isEmpty then .dropRow else .copyRow) xs repl idx.tail out) := by
  cases idx <;> refine congrArg (fun S : ∀ k, List (writeAlphabet α k) => some
    ({l:=some _,var:=(none,none,false),stk:=S} : (writeMachine blank).Cfg)) ?_
  all_goals funext k; cases k <;> rfl

private def writeCopyRow (row : List α) (xs : List (RegisterWriteCell α)) (repl : List α)
    (idx : List Unit) (out : List (RegisterCell α)) :
    EvalsToInTime (writeMachine blank).step
      (writeAt blank .copyRow ((registerRow row).map Sum.inr++xs) repl idx out)
      (some (writeAt blank .choose xs repl idx ((registerRow row).reverse++out))) (row.length+1) := by
  induction row generalizing out with
  | nil =>
    apply writeOne
    refine congrArg (fun S : ∀ k, List (writeAlphabet α k) => some
      ({l:=some .choose,var:=(none,none,false),stk:=S} : (writeMachine blank).Cfg)) ?_
    funext k
    cases k <;> rfl
  | cons a row ih =>
    have h : (writeMachine blank).step
        (writeAt blank .copyRow ((registerRow (a::row)).map Sum.inr++xs) repl idx out) =
        some (writeAt blank .copyRow ((registerRow row).map Sum.inr++xs) repl idx (some (some a)::out)) := by
      refine congrArg (fun S : ∀ k, List (writeAlphabet α k) => some
        ({l:=some .copyRow,var:=(none,none,false),stk:=S} : (writeMachine blank).Cfg)) ?_
      funext k
      cases k <;> rfl
    have hh := EvalsToInTime.trans _ _ _ _ _ _ (writeOne blank h) (ih (some (some a)::out))
    have he : registerRow (a::row)=some (some a)::registerRow row := rfl
    simpa only [he,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons] using hh

private def writeDropRow (row : List α) (xs : List (RegisterWriteCell α)) (repl : List α)
    (out : List (RegisterCell α)) :
    EvalsToInTime (writeMachine blank).step
      (writeAt blank .dropRow ((registerRow row).map Sum.inr++xs) repl [] out)
      (some (writeAt blank .insert xs repl [] out)) (row.length+1) := by
  induction row with
  | nil =>
    apply writeOne
    refine congrArg (fun S : ∀ k, List (writeAlphabet α k) => some
      ({l:=some .insert,var:=(none,none,false),stk:=S} : (writeMachine blank).Cfg)) ?_
    funext k
    cases k <;> rfl
  | cons a row ih =>
    have h : (writeMachine blank).step
        (writeAt blank .dropRow ((registerRow (a::row)).map Sum.inr++xs) repl [] out) =
        some (writeAt blank .dropRow ((registerRow row).map Sum.inr++xs) repl [] out) := by
      refine congrArg (fun S : ∀ k, List (writeAlphabet α k) => some
        ({l:=some .dropRow,var:=(none,none,false),stk:=S} : (writeMachine blank).Cfg)) ?_
      funext k
      cases k <;> rfl
    exact EvalsToInTime.trans _ _ _ _ _ _ (writeOne blank h) ih

private def writeInsert (repl : List α) (xs : List (RegisterWriteCell α)) (out : List (RegisterCell α)) :
    EvalsToInTime (writeMachine blank).step (writeAt blank .insert xs repl [] out)
      (some (writeAt blank .rest xs [] [] ((registerRow repl).reverse++out))) (repl.length+1) := by
  induction repl generalizing out with
  | nil =>
    apply writeOne
    refine congrArg (fun S : ∀ k, List (writeAlphabet α k) => some
      ({l:=some .rest,var:=(none,none,false),stk:=S} : (writeMachine blank).Cfg)) ?_
    funext k
    cases k <;> rfl
  | cons a repl ih =>
    have h : (writeMachine blank).step (writeAt blank .insert xs (a::repl) [] out) =
        some (writeAt blank .insert xs repl [] (some (some a)::out)) := by
      refine congrArg (fun S : ∀ k, List (writeAlphabet α k) => some
        ({l:=some .insert,var:=(none,none,false),stk:=S} : (writeMachine blank).Cfg)) ?_
      funext k
      cases k <;> rfl
    have hh := EvalsToInTime.trans _ _ _ _ _ _ (writeOne blank h) (ih (some (some a)::out))
    have he : registerRow (a::repl)=some (some a)::registerRow repl := rfl
    simpa only [he,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons] using hh

private def writeRest (xs out : List (RegisterCell α)) :
    EvalsToInTime (writeMachine blank).step (writeAt blank .rest (xs.map Sum.inr) [] [] out)
      (some (writeCfg blank none [] [] [] (xs.reverse++out))) (xs.length+1) := by
  induction xs generalizing out with
  | nil =>
    apply writeOne
    refine congrArg (fun S : ∀ k, List (writeAlphabet α k) => some
      ({l:=none,var:=(none,none,false),stk:=S} : (writeMachine blank).Cfg)) ?_
    funext k
    cases k <;> rfl
  | cons a xs ih =>
    have h : (writeMachine blank).step (writeAt blank .rest ((a::xs).map Sum.inr) [] [] out) =
        some (writeAt blank .rest (xs.map Sum.inr) [] [] (a::out)) := by
      refine congrArg (fun S : ∀ k, List (writeAlphabet α k) => some
        ({l:=some .rest,var:=(none,none,false),stk:=S} : (writeMachine blank).Cfg)) ?_
      funext k
      cases k <;> rfl
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons] using
      EvalsToInTime.trans _ _ _ _ _ _ (writeOne blank h) (ih (a::out))

private theorem writeRecords_cons (row : List α) (xs : List (List α)) :
    writeRecords (row::xs)=(registerRow row).map Sum.inr++writeRecords xs := by
  simp only [writeRecords,registerRows,List.flatMap_cons,List.map_append]

private def writeQuery (n : ℕ) (xs : List (List α)) (repl : List α) (out : List (RegisterCell α))
    (hidx : n<xs.length) :
    EvalsToInTime (writeMachine blank).step (writeAt blank .choose (writeRecords xs) repl (List.replicate n ()) out)
      (some (writeCfg blank none [] [] [] ((registerRows (xs.set n repl)).reverse++out)))
      (2*n+(registerRows xs).length+repl.length+4) := by
  induction n generalizing xs out with
  | zero =>
    cases xs with
    | nil => exact False.elim (Nat.not_lt_zero 0 hidx)
    | cons row xs =>
      have h₀ := writeOne blank (writeChoose blank (writeRecords (row::xs)) repl [] out)
      have h₁ := writeDropRow blank row (writeRecords xs) repl out
      have h₂ := writeInsert blank repl (writeRecords xs) out
      have h₃ := writeRest blank (registerRows xs) ((registerRow repl).reverse++out)
      rw [← writeRecords_cons] at h₁
      have h := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _
        (EvalsToInTime.trans _ _ _ _ _ _ h₀ h₁) h₂) h₃
      have he : (registerRows ((row::xs).set 0 repl)).reverse++out=
          (registerRows xs).reverse++((registerRow repl).reverse++out) := by
        simp only [List.set_cons_zero,registerRows,List.flatMap_cons,List.reverse_append,List.append_assoc]
      rw [he]
      refine writeExtend blank h ?_
      simp only [registerRows,List.flatMap_cons,registerRow,List.length_append,List.length_map,List.length_singleton]
      omega
  | succ n ih =>
    cases xs with
    | nil => exact False.elim (Nat.not_lt_zero _ hidx)
    | cons row xs =>
      have h₀ := writeOne blank (writeChoose blank (writeRecords (row::xs)) repl (()::List.replicate n ()) out)
      have h₁ := writeCopyRow blank row (writeRecords xs) repl (List.replicate n ()) out
      have h₂ := ih xs ((registerRow row).reverse++out) (Nat.lt_of_succ_lt_succ hidx)
      rw [← writeRecords_cons] at h₁
      have h := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ h₀ h₁) h₂
      have he : (registerRows ((row::xs).set (n+1) repl)).reverse++out=
          (registerRows (xs.set n repl)).reverse++((registerRow row).reverse++out) := by
        simp only [List.set_cons_succ,registerRows,List.flatMap_cons,List.reverse_append,List.append_assoc]
      rw [he]
      refine writeExtend blank h ?_
      simp only [registerRows,List.flatMap_cons,registerRow,List.length_append,List.length_map,List.length_singleton]
      omega

private noncomputable def registerWriteReverse_polytime :
    TM2ComputableInPolyTime registerWriteInput (fun ys : List (RegisterCell α) => ys)
      (fun p => (registerRows (p.val.2.1.set p.val.1 p.val.2.2)).reverse) where
  tm := writeMachine blank
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 4*(Polynomial.X+1)
  outputsFun := fun p => by
    let tm := writeMachine blank
    let xs := registerWriteInput p
    let ys := (registerRows (p.val.2.1.set p.val.1 p.val.2.2)).reverse
    let repl := p.val.2.2
    let records := p.val.2.1
    let index := p.val.1
    have h₀ := writeLoad blank repl.reverse (List.replicate index (Sum.inr none)++writeRecords records) []
    simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at h₀
    have h₁ := writeAddress blank index records repl []
    simp only [List.append_nil] at h₁
    have h₂ := writeQuery blank index records repl [] p.property
    simp only [List.append_nil] at h₂
    have h := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ h₀ h₁) h₂
    have hi : initList tm xs=writeAt blank .load xs [] [] [] := by
      refine congrArg (fun S : ∀ k, List (writeAlphabet α k) =>
        ({l:=some .load,var:=(none,none,false),stk:=S} : tm.Cfg)) ?_
      funext k
      cases k <;> rfl
    have ho : haltList tm ys=writeCfg blank none [] [] [] ys := by
      refine congrArg (fun S : ∀ k, List (writeAlphabet α k) =>
        ({l:=none,var:=(none,none,false),stk:=S} : tm.Cfg)) ?_
      funext k
      cases k <;> rfl
    change TM2OutputsInTime tm (xs.map id) (some (ys.map id)) ((4*(Polynomial.X+1) : Polynomial ℕ).eval xs.length)
    simp only [List.map_id_fun,id,TM2OutputsInTime,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,
      Polynomial.eval_one,Polynomial.eval_ofNat,hi]
    change EvalsToInTime tm.step _ (some (haltList tm ys)) _
    rw [ho]
    refine writeExtend blank h ?_
    simp only [xs,registerWriteInput,List.length_append,List.length_map,List.length_reverse,List.length_cons,
      List.length_replicate,writeRecords,index,repl,records]
    omega

/-- Replace one addressed register and preserve the other registers. -/
noncomputable def registerWrite_polytime :
    TM2ComputableInPolyTime (registerWriteInput (α := α)) registerRows
      (fun p => p.val.2.1.set p.val.1 p.val.2.2) := by
  let F := machineComposition_polytime (registerWriteReverse_polytime blank) (wordReverse_polytime (some (some blank)))
    (some (some blank))
  refine {tm:=F.tm,inputAlphabet:=F.inputAlphabet,outputAlphabet:=F.outputAlphabet,time:=F.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,List.reverse_reverse] using F.outputsFun p

end Write

end QMA1D

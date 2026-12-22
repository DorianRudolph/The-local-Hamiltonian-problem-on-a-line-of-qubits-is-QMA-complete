import QMA1D.BinaryCanonicalMachine

/-! Indexed access to a list of encoded register words on a Turing machine.
The address is written in unary and the record delimiters are separate
alphabet symbols. -/

namespace QMA1D

open Turing StateTransition

abbrev RegisterCell (α : Type) := Option (Option α)

def registerRow {α : Type} (xs : List α) : List (RegisterCell α) :=
  xs.map (some ∘ some)++[some none]

def registerRows {α : Type} (xs : List (List α)) : List (RegisterCell α) :=
  xs.flatMap registerRow

def registerReadInput {α : Type} (p : ℕ × List (List α)) : List (RegisterCell α) :=
  List.replicate p.1 none++registerRows p.2

private inductive ReadStack
  | input | index | output
  deriving DecidableEq

private inductive ReadLabel
  | parse | choose | skip | read | clear
  deriving DecidableEq

private instance : Fintype ReadStack :=
  ⟨{.input,.index,.output},by intro k; cases k <;> decide⟩

private instance : Fintype ReadLabel :=
  ⟨{.parse,.choose,.skip,.read,.clear},by intro l; cases l <;> decide⟩

private abbrev readAlphabet (α : Type) : ReadStack → Type
  | .input => RegisterCell α
  | .index => Unit
  | .output => α

private abbrev ReadState (α : Type) := Option (RegisterCell α) × Bool
private abbrev ReadStmt (α : Type) := TM2.Stmt (readAlphabet α) ReadLabel (ReadState α)

section Read

variable {α : Type} [Fintype α] (blank : α)

private def readGoto (l : ReadLabel) : ReadStmt α :=
  .load (fun _ => (none,false)) (.goto (fun _ => l))

private def readSymbol (s : ReadState α) : Option α := (s.1.bind id).bind id

private def readProgram : ReadLabel → ReadStmt α
  | .parse =>
    .peek .input (fun _ a => (a,false)) <|
      .branch (fun s => s.1.isSome && (s.1.bind id).isNone)
        (.pop .input (fun s _ => s) <| .push .index (fun _ => ()) (readGoto .parse))
        (readGoto .choose)
  | .choose =>
    .pop .index (fun _ a => (none,a.isSome)) <|
      .branch (fun s => s.2) (readGoto .skip) (readGoto .read)
  | .skip =>
    .pop .input (fun _ a => (a,false)) <|
      .branch (fun s => (readSymbol s).isSome) (readGoto .skip) (readGoto .choose)
  | .read =>
    .pop .input (fun _ a => (a,false)) <|
      .branch (fun s => (readSymbol s).isSome)
        (.push .output (fun s => (readSymbol s).getD blank) (readGoto .read)) (readGoto .clear)
  | .clear =>
    .pop .input (fun _ a => (a,false)) <|
      .branch (fun s => s.1.isSome) (readGoto .clear) (.load (fun _ => (none,false)) .halt)

private def readMachine : FinTM2 where
  K := ReadStack
  k₀ := .input
  k₁ := .output
  Γ := readAlphabet α
  Λ := ReadLabel
  main := .parse
  σ := ReadState α
  initialState := (none,false)
  Γk₀Fin := inferInstanceAs (Fintype (RegisterCell α))
  m := readProgram blank

private def readCfg (l : Option ReadLabel) (xs : List (RegisterCell α)) (idx : List Unit)
    (out : List α) : (readMachine blank).Cfg where
  l := l
  var := (none,false)
  stk
    | .input => xs
    | .index => idx
    | .output => out

private def readAt (l : ReadLabel) (xs : List (RegisterCell α)) (idx : List Unit) (out : List α) :
    (readMachine blank).Cfg :=
  readCfg blank (some l) xs idx out

private def readOne {a b : (readMachine blank).Cfg} (h : (readMachine blank).step a=some b) :
    EvalsToInTime (readMachine blank).step a (some b) 1 :=
  ⟨⟨1,by change (readMachine blank).step a=some b; exact h⟩,le_rfl⟩

private def readExtend {a b : (readMachine blank).Cfg} {s t : ℕ}
    (h : EvalsToInTime (readMachine blank).step a (some b) s) (h' : s≤t) :
    EvalsToInTime (readMachine blank).step a (some b) t :=
  ⟨h.toEvalsTo,h.steps_le_m.trans h'⟩

private theorem readParseWord (xs : List (List α)) (idx : List Unit) :
    (readMachine blank).step (readAt blank .parse (registerRows xs) idx []) =
      some (readAt blank .choose (registerRows xs) idx []) := by
  cases xs with
  | nil =>
    refine congrArg (fun S : ∀ k, List (readAlphabet α k) => some
      ({l:=some .choose,var:=(none,false),stk:=S} : (readMachine blank).Cfg)) ?_
    funext k
    cases k <;> rfl
  | cons a xs =>
    cases a <;>
      refine congrArg (fun S : ∀ k, List (readAlphabet α k) => some
        ({l:=some .choose,var:=(none,false),stk:=S} : (readMachine blank).Cfg)) ?_
    all_goals funext k; cases k <;> rfl

private def readParse (n : ℕ) (xs : List (List α)) (idx : List Unit) :
    EvalsToInTime (readMachine blank).step (readAt blank .parse (List.replicate n none++registerRows xs) idx [])
      (some (readAt blank .choose (registerRows xs) (List.replicate n ()++idx) [])) (n+1) := by
  induction n generalizing idx with
  | zero => exact readOne blank (readParseWord blank xs idx)
  | succ n ih =>
    have h : (readMachine blank).step
        (readAt blank .parse (none::(List.replicate n none++registerRows xs)) idx []) =
        some (readAt blank .parse (List.replicate n none++registerRows xs) (()::idx) []) := by
      refine congrArg (fun S : ∀ k, List (readAlphabet α k) => some
        ({l:=some .parse,var:=(none,false),stk:=S} : (readMachine blank).Cfg)) ?_
      funext k
      cases k <;> rfl
    have he := EvalsToInTime.trans _ _ _ _ _ _ (readOne blank h) (ih (()::idx))
    have hj : List.replicate n ()++()::idx=List.replicate (n+1) ()++idx := by
      rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    rw [hj] at he
    simpa only [List.replicate_succ,List.cons_append] using he

private theorem readChooseIndex (xs : List (RegisterCell α)) (idx : List Unit) :
    (readMachine blank).step (readAt blank .choose xs idx []) =
      some (readAt blank (if idx.isEmpty then .read else .skip) xs idx.tail []) := by
  cases idx <;>
    refine congrArg (fun S : ∀ k, List (readAlphabet α k) => some
      ({l:=some _,var:=(none,false),stk:=S} : (readMachine blank).Cfg)) ?_
  all_goals funext k; cases k <;> rfl

private def readSkip (row : List α) (rest : List (RegisterCell α)) (idx : List Unit) :
    EvalsToInTime (readMachine blank).step (readAt blank .skip (registerRow row++rest) idx [])
      (some (readAt blank .choose rest idx [])) (row.length+1) := by
  induction row with
  | nil =>
    apply readOne
    refine congrArg (fun S : ∀ k, List (readAlphabet α k) => some
      ({l:=some .choose,var:=(none,false),stk:=S} : (readMachine blank).Cfg)) ?_
    funext k
    cases k <;> rfl
  | cons a row ih =>
    have h : (readMachine blank).step (readAt blank .skip (registerRow (a::row)++rest) idx []) =
        some (readAt blank .skip (registerRow row++rest) idx []) := by
      refine congrArg (fun S : ∀ k, List (readAlphabet α k) => some
        ({l:=some .skip,var:=(none,false),stk:=S} : (readMachine blank).Cfg)) ?_
      funext k
      cases k <;> rfl
    exact EvalsToInTime.trans _ _ _ _ _ _ (readOne blank h) ih

private def readRow (row : List α) (rest : List (RegisterCell α)) (acc : List α) :
    EvalsToInTime (readMachine blank).step (readAt blank .read (registerRow row++rest) [] acc)
      (some (readAt blank .clear rest [] (row.reverse++acc))) (row.length+1) := by
  induction row generalizing acc with
  | nil =>
    apply readOne
    refine congrArg (fun S : ∀ k, List (readAlphabet α k) => some
      ({l:=some .clear,var:=(none,false),stk:=S} : (readMachine blank).Cfg)) ?_
    funext k
    cases k <;> rfl
  | cons a row ih =>
    have h : (readMachine blank).step (readAt blank .read (registerRow (a::row)++rest) [] acc) =
        some (readAt blank .read (registerRow row++rest) [] (a::acc)) := by
      refine congrArg (fun S : ∀ k, List (readAlphabet α k) => some
        ({l:=some .read,var:=(none,false),stk:=S} : (readMachine blank).Cfg)) ?_
      funext k
      cases k <;> rfl
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons] using
      EvalsToInTime.trans _ _ _ _ _ _ (readOne blank h) (ih (a::acc))

private def readClear (xs : List (RegisterCell α)) (out : List α) :
    EvalsToInTime (readMachine blank).step (readAt blank .clear xs [] out)
      (some (readCfg blank none [] [] out)) (xs.length+1) := by
  induction xs with
  | nil =>
    apply readOne
    refine congrArg (fun S : ∀ k, List (readAlphabet α k) => some
      ({l:=none,var:=(none,false),stk:=S} : (readMachine blank).Cfg)) ?_
    funext k
    cases k <;> rfl
  | cons a xs ih =>
    have h : (readMachine blank).step (readAt blank .clear (a::xs) [] out) =
        some (readAt blank .clear xs [] out) := by
      refine congrArg (fun S : ∀ k, List (readAlphabet α k) => some
        ({l:=some .clear,var:=(none,false),stk:=S} : (readMachine blank).Cfg)) ?_
      funext k
      cases k <;> rfl
    exact EvalsToInTime.trans _ _ _ _ _ _ (readOne blank h) ih

private theorem readEmpty_skip (idx : List Unit) :
    (readMachine blank).step (readAt blank .skip [] idx [])=some (readAt blank .choose [] idx []) := by
  refine congrArg (fun S : ∀ k, List (readAlphabet α k) => some
    ({l:=some .choose,var:=(none,false),stk:=S} : (readMachine blank).Cfg)) ?_
  funext k
  cases k <;> rfl

private theorem readEmpty_read :
    (readMachine blank).step (readAt blank .read [] [] [])=some (readAt blank .clear [] [] []) := by
  refine congrArg (fun S : ∀ k, List (readAlphabet α k) => some
    ({l:=some .clear,var:=(none,false),stk:=S} : (readMachine blank).Cfg)) ?_
  funext k
  cases k <;> rfl

private def readQuery (n : ℕ) (xs : List (List α)) :
    EvalsToInTime (readMachine blank).step (readAt blank .choose (registerRows xs) (List.replicate n ()) [])
      (some (readCfg blank none [] [] ((xs[n]?).getD []).reverse))
      (2*n+(registerRows xs).length+3) := by
  induction n generalizing xs with
  | zero =>
    have h₀ := readOne blank (readChooseIndex blank (registerRows xs) [])
    cases xs with
    | nil =>
      have h := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ h₀
        (readOne blank (readEmpty_read blank))) (readClear blank [] [])
      exact readExtend blank h (by change (3 : ℕ)≤3; exact le_rfl)
    | cons row xs =>
      have h₁ := readRow blank row (registerRows xs) []
      have h₂ := readClear blank (registerRows xs) row.reverse
      simp only [List.append_nil] at h₁
      have h := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ h₀ h₁) h₂
      refine readExtend blank h ?_
      simp only [registerRows,List.flatMap_cons,registerRow,List.length_append,List.length_map,List.length_singleton]
      omega
  | succ n ih =>
    have h₀ := readOne blank (readChooseIndex blank (registerRows xs) (()::List.replicate n ()))
    cases xs with
    | nil =>
      have h := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ h₀
        (readOne blank (readEmpty_skip blank (List.replicate n ())))) (ih [])
      exact readExtend blank h (by simp only [registerRows,List.flatMap_nil,List.length_nil]; omega)
    | cons row xs =>
      have h₁ := readSkip blank row (registerRows xs) (List.replicate n ())
      have h := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ h₀ h₁) (ih xs)
      refine readExtend blank h ?_
      simp only [registerRows,List.flatMap_cons,registerRow,List.length_append,List.length_map,List.length_singleton]
      omega

private noncomputable def registerReadReverse_polytime :
    TM2ComputableInPolyTime registerReadInput (fun ys : List α => ys)
      (fun p => ((p.2[p.1]?).getD []).reverse) where
  tm := readMachine blank
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 4*(Polynomial.X+1)
  outputsFun := fun p => by
    let tm := readMachine blank
    let xs := registerReadInput p
    let ys := ((p.2[p.1]?).getD []).reverse
    have h₀ := readParse blank p.1 p.2 []
    simp only [List.append_nil] at h₀
    have h₁ := readQuery blank p.1 p.2
    have h := EvalsToInTime.trans _ _ _ _ _ _ h₀ h₁
    have hi : initList tm xs=readAt blank .parse xs [] [] := by
      refine congrArg (fun S : ∀ k, List (readAlphabet α k) =>
        ({l:=some .parse,var:=(none,false),stk:=S} : tm.Cfg)) ?_
      funext k
      cases k <;> rfl
    have ho : haltList tm ys=readCfg blank none [] [] ys := by
      refine congrArg (fun S : ∀ k, List (readAlphabet α k) =>
        ({l:=none,var:=(none,false),stk:=S} : tm.Cfg)) ?_
      funext k
      cases k <;> rfl
    change TM2OutputsInTime tm (xs.map id) (some (ys.map id)) ((4*(Polynomial.X+1) : Polynomial ℕ).eval xs.length)
    simp only [List.map_id_fun,id,TM2OutputsInTime,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,
      Polynomial.eval_one,Polynomial.eval_ofNat,hi]
    change EvalsToInTime tm.step _ (some (haltList tm ys)) _
    rw [ho]
    exact readExtend blank h (by simp only [xs,registerReadInput,List.length_append,List.length_replicate]; omega)

noncomputable def registerRead_polytime :
    TM2ComputableInPolyTime registerReadInput (fun ys : List α => ys) (fun p => (p.2[p.1]?).getD []) := by
  let F := machineComposition_polytime (registerReadReverse_polytime blank) (wordReverse_polytime blank) blank
  simpa only [Function.comp_def,List.reverse_reverse] using F

end Read

end QMA1D

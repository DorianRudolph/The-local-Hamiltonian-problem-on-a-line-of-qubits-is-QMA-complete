import QMA1D.TuringMachineComposition

/-! A machine can return its input alongside the result of a verified
subroutine. Both words keep their original orientation. -/

namespace QMA1D

open Turing StateTransition

private inductive KeepStack
  | input | pending | saved | temporary | output
  deriving DecidableEq

private inductive KeepLabel
  | copyInput | restoreInput | copyOutput | restoreOutput | emitInput
  deriving DecidableEq

private instance : Fintype KeepStack :=
  ⟨{.input,.pending,.saved,.temporary,.output},by intro k; cases k <;> decide⟩

private instance : Fintype KeepLabel :=
  ⟨{.copyInput,.restoreInput,.copyOutput,.restoreOutput,.emitInput},by intro l; cases l <;> decide⟩

section Keep

variable (M : FinTM2) {α β : Type} [Fintype β]

private abbrev keepAlphabet (M : FinTM2) (α β : Type) : KeepStack → Type
  | .input | .pending | .saved => M.Γ M.k₀
  | .temporary => β
  | .output => α ⊕ β

private abbrev KeepControl := M.Λ ⊕ KeepLabel
private abbrev KeepState (M : FinTM2) (β : Type) := M.σ × (Option (M.Γ M.k₀) × Option β)
private abbrev KeepStmt (M : FinTM2) (α β : Type) :=
  TM2.Stmt (machineStageAlphabet M.Γ (keepAlphabet M α β)) (KeepControl M) (KeepState M β)

variable (readin : M.Γ M.k₀ → α) (readout : M.Γ M.k₁ → β)
variable (blankIn : M.Γ M.k₀) (blankOut : β)

private def keepGoto (l : KeepControl M) : KeepStmt M α β :=
  .load (fun s => (s.1,none,none)) (.goto (fun _ => l))

private def keepReadInput (k : KeepStack) (read : keepAlphabet M α β k → M.Γ M.k₀)
    (action : (KeepState M β → M.Γ M.k₀) → KeepStmt M α β) (done : KeepStmt M α β) :
    KeepStmt M α β :=
  .pop (.inr k) (fun s a => (s.1,a.map read,none)) <|
    .branch (fun s => s.2.1.isSome) (action (fun s => s.2.1.getD blankIn)) done

private def keepReadOutput (k : M.K ⊕ KeepStack)
    (read : machineStageAlphabet M.Γ (keepAlphabet M α β) k → β)
    (action : (KeepState M β → β) → KeepStmt M α β) (done : KeepStmt M α β) :
    KeepStmt M α β :=
  .pop k (fun s a => (s.1,none,a.map read)) <|
    .branch (fun s => s.2.2.isSome) (action (fun s => s.2.2.getD blankOut)) done

private def keepProgram : KeepLabel → KeepStmt M α β
  | .copyInput =>
    keepReadInput M blankIn .input id
      (fun f => .push (.inr .pending) f <| .push (.inr .saved) f (keepGoto M (.inr .copyInput)))
      (keepGoto M (.inr .restoreInput))
  | .restoreInput =>
    keepReadInput M blankIn .pending id (fun f => .push (.inl M.k₀) f (keepGoto M (.inr .restoreInput)))
      (keepGoto M (.inl M.main))
  | .copyOutput =>
    keepReadOutput M blankOut (.inl M.k₁) readout
      (fun f => .push (.inr .temporary) f (keepGoto M (.inr .copyOutput)))
      (keepGoto M (.inr .restoreOutput))
  | .restoreOutput =>
    keepReadOutput M blankOut (.inr .temporary) id
      (fun f => .push (.inr .output) (fun s => .inr (f s)) (keepGoto M (.inr .restoreOutput)))
      (keepGoto M (.inr .emitInput))
  | .emitInput =>
    keepReadInput M blankIn .saved id
      (fun f => .push (.inr .output) (fun s => .inl (readin (f s))) (keepGoto M (.inr .emitInput)))
      (.load (fun s => (s.1,none,none)) .halt)

private def keepMachine : FinTM2 where
  K := M.K ⊕ KeepStack
  k₀ := .inr .input
  k₁ := .inr .output
  Γ := machineStageAlphabet M.Γ (keepAlphabet M α β)
  Λ := KeepControl M
  main := .inr .copyInput
  σ := KeepState M β
  initialState := (M.initialState,none,none)
  kFin := by letI := M.kFin; infer_instance
  ΛFin := by letI := M.ΛFin; infer_instance
  σFin := by letI := M.σFin; letI := M.Γk₀Fin; infer_instance
  Γk₀Fin := M.Γk₀Fin
  m
    | .inl l => machineStageStatement Sum.inl (.inr .copyOutput) (M.m l)
    | .inr l => keepProgram M readin readout blankIn blankOut l

private structure KeepData (M : FinTM2) (α β : Type) where
  input : List (M.Γ M.k₀) := []
  pending : List (M.Γ M.k₀) := []
  saved : List (M.Γ M.k₀) := []
  temporary : List β := []
  output : List (α ⊕ β) := []

private def keepDataStacks (x : KeepData M α β) : ∀ k, List (keepAlphabet M α β k)
  | .input => x.input
  | .pending => x.pending
  | .saved => x.saved
  | .temporary => x.temporary
  | .output => x.output

private abbrev KC := (keepMachine M readin readout blankIn blankOut).Cfg

private def keepCfg (l : Option (KeepControl M)) (x : KeepData M α β)
    (t : ∀ k, List (M.Γ k) := fun _ => []) : KC M readin readout blankIn blankOut where
  l := l
  var := (M.initialState,none,none)
  stk := machineStageStacks t (keepDataStacks M x)

private def keepAt (l : KeepLabel) (x : KeepData M α β) (t : ∀ k, List (M.Γ k) := fun _ => []) :
    KC M readin readout blankIn blankOut :=
  keepCfg M readin readout blankIn blankOut (some (.inr l)) x t

private def keepOne {a b : KC M readin readout blankIn blankOut}
    (h : (keepMachine M readin readout blankIn blankOut).step a=some b) :
    EvalsToInTime (keepMachine M readin readout blankIn blankOut).step a (some b) 1 :=
  ⟨⟨1,by change (keepMachine M readin readout blankIn blankOut).step a=some b; exact h⟩,le_rfl⟩

private def keepCopyInput (x : KeepData M α β) (xs pending saved : List (M.Γ M.k₀)) :
    EvalsToInTime (keepMachine M readin readout blankIn blankOut).step
      (keepAt M readin readout blankIn blankOut .copyInput {x with input:=xs,pending:=pending,saved:=saved})
      (some (keepAt M readin readout blankIn blankOut .restoreInput
        {x with input:=[],pending:=xs.reverse++pending,saved:=xs.reverse++saved})) (xs.length+1) := by
  induction xs generalizing pending saved with
  | nil =>
    apply keepOne
    refine congrArg (fun S : ∀ k, List (machineStageAlphabet M.Γ (keepAlphabet M α β) k) => some
      ({l:=some (.inr .restoreInput),var:=(M.initialState,none,none),stk:=S} :
        KC M readin readout blankIn blankOut)) ?_
    funext k
    rcases k with k|k
    · rfl
    · cases k <;> rfl
  | cons a xs ih =>
    have h : (keepMachine M readin readout blankIn blankOut).step
        (keepAt M readin readout blankIn blankOut .copyInput {x with input:=a::xs,pending:=pending,saved:=saved}) =
        some (keepAt M readin readout blankIn blankOut .copyInput {x with input:=xs,pending:=a::pending,saved:=a::saved}) := by
      refine congrArg (fun S : ∀ k, List (machineStageAlphabet M.Γ (keepAlphabet M α β) k) => some
        ({l:=some (.inr .copyInput),var:=(M.initialState,none,none),stk:=S} :
          KC M readin readout blankIn blankOut)) ?_
      funext k
      rcases k with k|k
      · rfl
      · cases k <;> rfl
    have he := EvalsToInTime.trans _ _ _ _ _ _ (keepOne M readin readout blankIn blankOut h)
      (ih (a::pending) (a::saved))
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons] using he


private def keepTransfer {P Q : Type} (f : P → Q)
    (start : List P → List Q → KC M readin readout blankIn blankOut)
    (finish : List Q → KC M readin readout blankIn blankOut)
    (cons : ∀ a xs ys, (keepMachine M readin readout blankIn blankOut).step (start (a::xs) ys) =
      some (start xs (f a::ys)))
    (nil : ∀ ys, (keepMachine M readin readout blankIn blankOut).step (start [] ys)=some (finish ys))
    (xs : List P) (ys : List Q) :
    EvalsToInTime (keepMachine M readin readout blankIn blankOut).step
      (start xs ys) (some (finish ((xs.map f).reverse++ys))) (xs.length+1) := by
  induction xs generalizing ys with
  | nil => exact keepOne M readin readout blankIn blankOut (nil ys)
  | cons a xs ih =>
    have h := EvalsToInTime.trans _ _ _ _ _ _
      (keepOne M readin readout blankIn blankOut (cons a xs ys)) (ih (f a::ys))
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons] using h

private def keepRestoreInput (x : KeepData M α β) (xs acc : List (M.Γ M.k₀)) :
    EvalsToInTime (keepMachine M readin readout blankIn blankOut).step
      (keepAt M readin readout blankIn blankOut .restoreInput {x with pending:=xs} (initList M acc).stk)
      (some (machineStageCfg Sum.inl (.inr .copyOutput) (none,none)
        (keepDataStacks M {x with pending:=[]}) (initList M (xs.reverse++acc)))) (xs.length+1) := by
  let start (xs acc : List (M.Γ M.k₀)) :=
    keepAt M readin readout blankIn blankOut .restoreInput {x with pending:=xs} (initList M acc).stk
  let finish (ys : List (M.Γ M.k₀)) : KC M readin readout blankIn blankOut :=
    machineStageCfg Sum.inl (.inr KeepLabel.copyOutput) (none,none)
      (keepDataStacks M {x with pending:=[]}) (initList M ys)
  have hc : ∀ a xs acc, (keepMachine M readin readout blankIn blankOut).step (start (a::xs) acc)=
      some (start xs (a::acc)) := by
    intro a xs acc
    change some (TM2.stepAux (keepProgram M readin readout blankIn blankOut .restoreInput) _ _) = _
    simp only [keepProgram,keepReadInput,TM2.stepAux,start,keepAt,keepCfg,machineStageStacks,
      keepDataStacks,List.head?,List.tail,Option.map_some,Option.isSome,Option.getD,Bool.cond_true,keepGoto,id]
    refine congrArg (fun S : ∀ k, List (machineStageAlphabet M.Γ (keepAlphabet M α β) k) => some
      ({l:=some (.inr .restoreInput),var:=(M.initialState,none,none),stk:=S} :
        KC M readin readout blankIn blankOut)) ?_
    funext k
    rcases k with k|k
    · by_cases hk : k=M.k₀
      · subst k
        rw [Function.update_self,Function.update_of_ne (by intro h; cases h)]
        change a::(initList M acc).stk M.k₀=(initList M (a::acc)).stk M.k₀
        rw [machineInitList_at,machineInitList_at]
      · rw [Function.update_of_ne (fun h => hk (Sum.inl.inj h)),Function.update_of_ne (by intro h; cases h)]
        exact (machineInitList_off acc hk).trans (machineInitList_off (a::acc) hk).symm
    · cases k <;> rfl
  have hn : ∀ acc, (keepMachine M readin readout blankIn blankOut).step (start [] acc)=some (finish acc) := by
    intro acc
    refine congrArg (fun S : ∀ k, List (machineStageAlphabet M.Γ (keepAlphabet M α β) k) => some
      ({l:=some (.inl M.main),var:=(M.initialState,none,none),stk:=S} :
        KC M readin readout blankIn blankOut)) ?_
    funext k
    rcases k with k|k
    · rfl
    · cases k <;> rfl
  simpa only [List.map_id_fun,id] using keepTransfer M readin readout blankIn blankOut id start finish hc hn xs acc

private def keepCopyOutput (x : KeepData M α β) (xs : List (M.Γ M.k₁)) (acc : List β) :
    EvalsToInTime (keepMachine M readin readout blankIn blankOut).step
      (keepAt M readin readout blankIn blankOut .copyOutput {x with temporary:=acc} (haltList M xs).stk)
      (some (keepAt M readin readout blankIn blankOut .restoreOutput
        {x with temporary:=(xs.map readout).reverse++acc})) (xs.length+1) := by
  let start (xs : List (M.Γ M.k₁)) (acc : List β) :=
    keepAt M readin readout blankIn blankOut .copyOutput {x with temporary:=acc} (haltList M xs).stk
  let finish (acc : List β) := keepAt M readin readout blankIn blankOut .restoreOutput {x with temporary:=acc}
  refine keepTransfer M readin readout blankIn blankOut readout start finish ?_ ?_ xs acc
  · intro a xs acc
    change some (TM2.stepAux (keepProgram M readin readout blankIn blankOut .copyOutput) _ _) = _
    simp only [keepProgram,keepReadOutput,TM2.stepAux,start,keepAt,keepCfg,machineStageStacks,
      machineHaltList_at,List.head?,List.tail,Option.map_some,Option.isSome,Option.getD,Bool.cond_true,keepGoto]
    refine congrArg (fun S : ∀ k, List (machineStageAlphabet M.Γ (keepAlphabet M α β) k) => some
      ({l:=some (.inr .copyOutput),var:=(M.initialState,none,none),stk:=S} :
        KC M readin readout blankIn blankOut)) ?_
    funext k
    rcases k with k|k
    · by_cases hk : k=M.k₁
      · subst k
        rw [Function.update_of_ne (by intro h; cases h),Function.update_self]
        exact (machineHaltList_at xs).symm
      · rw [Function.update_of_ne (by intro h; cases h),Function.update_of_ne (fun h => hk (Sum.inl.inj h))]
        exact (machineHaltList_off (a::xs) hk).trans (machineHaltList_off xs hk).symm
    · cases k <;> rfl
  · intro acc
    change some (TM2.stepAux (keepProgram M readin readout blankIn blankOut .copyOutput) _ _) = _
    simp only [keepProgram,keepReadOutput,TM2.stepAux,start,keepAt,keepCfg,machineStageStacks,
      machineHaltList_at,List.head?,List.tail,Option.map_none,Option.isSome,Bool.cond_false,keepGoto]
    refine congrArg (fun S : ∀ k, List (machineStageAlphabet M.Γ (keepAlphabet M α β) k) => some
      ({l:=some (.inr .restoreOutput),var:=(M.initialState,none,none),stk:=S} :
        KC M readin readout blankIn blankOut)) ?_
    funext k
    rcases k with k|k
    · by_cases hk : k=M.k₁
      · subst k
        rw [Function.update_self]
        rfl
      · rw [Function.update_of_ne (fun h => hk (Sum.inl.inj h))]
        exact machineHaltList_off [] hk
    · cases k <;> rfl

private def keepRestoreOutput (x : KeepData M α β) (xs : List β) (acc : List (α ⊕ β)) :
    EvalsToInTime (keepMachine M readin readout blankIn blankOut).step
      (keepAt M readin readout blankIn blankOut .restoreOutput {x with temporary:=xs,output:=acc})
      (some (keepAt M readin readout blankIn blankOut .emitInput
        {x with temporary:=[],output:=(xs.map Sum.inr).reverse++acc})) (xs.length+1) := by
  refine keepTransfer M readin readout blankIn blankOut Sum.inr
    (fun xs acc => keepAt M readin readout blankIn blankOut .restoreOutput {x with temporary:=xs,output:=acc})
    (fun out => keepAt M readin readout blankIn blankOut .emitInput {x with temporary:=[],output:=out})
    ?_ ?_ xs acc
  · intro a xs acc
    refine congrArg (fun S : ∀ k, List (machineStageAlphabet M.Γ (keepAlphabet M α β) k) => some
      ({l:=some (.inr .restoreOutput),var:=(M.initialState,none,none),stk:=S} :
        KC M readin readout blankIn blankOut)) ?_
    funext k
    rcases k with k|k
    · rfl
    · cases k <;> rfl
  · intro acc
    refine congrArg (fun S : ∀ k, List (machineStageAlphabet M.Γ (keepAlphabet M α β) k) => some
      ({l:=some (.inr .emitInput),var:=(M.initialState,none,none),stk:=S} :
        KC M readin readout blankIn blankOut)) ?_
    funext k
    rcases k with k|k
    · rfl
    · cases k <;> rfl

private def keepEmitInput (x : KeepData M α β) (xs : List (M.Γ M.k₀)) (acc : List (α ⊕ β)) :
    EvalsToInTime (keepMachine M readin readout blankIn blankOut).step
      (keepAt M readin readout blankIn blankOut .emitInput {x with saved:=xs,output:=acc})
      (some (keepCfg M readin readout blankIn blankOut none
        {x with saved:=[],output:=(xs.map (fun a => Sum.inl (readin a))).reverse++acc})) (xs.length+1) := by
  refine keepTransfer M readin readout blankIn blankOut (fun a => Sum.inl (readin a))
    (fun xs acc => keepAt M readin readout blankIn blankOut .emitInput {x with saved:=xs,output:=acc})
    (fun out => keepCfg M readin readout blankIn blankOut none {x with saved:=[],output:=out}) ?_ ?_ xs acc
  · intro a xs acc
    refine congrArg (fun S : ∀ k, List (machineStageAlphabet M.Γ (keepAlphabet M α β) k) => some
      ({l:=some (.inr .emitInput),var:=(M.initialState,none,none),stk:=S} :
        KC M readin readout blankIn blankOut)) ?_
    funext k
    rcases k with k|k
    · rfl
    · cases k <;> rfl
  · intro acc
    refine congrArg (fun S : ∀ k, List (machineStageAlphabet M.Γ (keepAlphabet M α β) k) => some
      ({l:=none,var:=(M.initialState,none,none),stk:=S} :
        KC M readin readout blankIn blankOut)) ?_
    funext k
    rcases k with k|k
    · rfl
    · cases k <;> rfl


private def keepRuns (xs : List (M.Γ M.k₀)) (ys : List (M.Γ M.k₁)) (n : ℕ)
    (h : TM2OutputsInTime M xs (some ys) n) :
    TM2OutputsInTime (keepMachine M readin readout blankIn blankOut) xs
      (some (xs.map (fun a => Sum.inl (readin a))++ys.map (fun b => Sum.inr (readout b))))
      (3*(xs.length+1)+2*(ys.length+1)+n) := by
  let K := keepMachine M readin readout blankIn blankOut
  let u : KeepData M α β := {saved:=xs.reverse}
  have h₀ := keepCopyInput M readin readout blankIn blankOut {} xs [] []
  have h₁ := keepRestoreInput M readin readout blankIn blankOut u xs.reverse []
  have h₂ := machineStage_runs Sum.inl (.inr .copyOutput) M.m K.m
    (fun _ => rfl) (none,none) (keepDataStacks M u) (initList M xs) (haltList M ys) n h
  have h₃ := keepCopyOutput M readin readout blankIn blankOut u ys []
  have h₄ := keepRestoreOutput M readin readout blankIn blankOut u (ys.map readout).reverse []
  have h₅ := keepEmitInput M readin readout blankIn blankOut {} xs.reverse ((ys.map readout).map Sum.inr)
  simp only [List.append_nil] at h₀ h₃
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse,machineInitList_empty] at h₁
  simp only [List.map_reverse,List.reverse_reverse,List.append_nil,List.length_reverse,List.length_map] at h₄ h₅
  have hh := EvalsToInTime.trans _ _ _ _ _ _
    (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _
      (EvalsToInTime.trans _ _ _ _ _ _ h₀ h₁) h₂) h₃) h₄) h₅
  have hi : initList K xs=keepAt M readin readout blankIn blankOut .copyInput {input:=xs} := by
    refine congrArg (fun S : ∀ k, List (machineStageAlphabet M.Γ (keepAlphabet M α β) k) =>
      ({l:=some (.inr .copyInput),var:=(M.initialState,none,none),stk:=S} : K.Cfg)) ?_
    funext k
    rcases k with k|k
    · exact machineInitList_off (M := K) xs
        (show (Sum.inl k : M.K ⊕ KeepStack) ≠ .inr .input from by intro e; cases e)
    · cases k <;> rfl
  let output := xs.map (fun a => Sum.inl (readin a))++ys.map (fun b => Sum.inr (readout b))
  have ho : haltList K output=keepCfg M readin readout blankIn blankOut none {output:=output} := by
    refine congrArg (fun S : ∀ k, List (machineStageAlphabet M.Γ (keepAlphabet M α β) k) =>
      ({l:=none,var:=(M.initialState,none,none),stk:=S} : K.Cfg)) ?_
    funext k
    rcases k with k|k
    · exact machineHaltList_off (M := K) output
        (show (Sum.inl k : M.K ⊕ KeepStack) ≠ .inr .output from by intro e; cases e)
    · cases k <;> rfl
  change EvalsToInTime K.step (initList K xs) (some (haltList K output)) _
  rw [hi,ho]
  simp only [List.map_map,Function.comp_def] at hh
  exact ⟨hh.toEvalsTo,hh.steps_le_m.trans (by omega)⟩

end Keep

/-- Run a polynomial-time routine and return the tagged input followed by the
tagged output. The caller can recover either word without recomputing it. -/
noncomputable def machineKeepInput_polytime {X Y α β : Type} [Fintype β]
    {ea : X → List α} {eb : Y → List β} {f : X → Y}
    (F : TM2ComputableInPolyTime ea eb f) (blankIn : α) (blankOut : β) :
    TM2ComputableInPolyTime ea (fun xs : List (α ⊕ β) => xs)
      (fun x => (ea x).map Sum.inl++(eb (f x)).map Sum.inr) := by
  let size := Polynomial.X+Polynomial.C (machinePushBound F.tm)*F.time
  refine {
    tm:=keepMachine F.tm F.inputAlphabet F.outputAlphabet (F.inputAlphabet.symm blankIn) blankOut
    inputAlphabet:=F.inputAlphabet
    outputAlphabet:=Equiv.refl _
    time:=3*(Polynomial.X+1)+2*(size+1)+F.time
    outputsFun:=?_}
  intro x
  have h := keepRuns F.tm F.inputAlphabet F.outputAlphabet (F.inputAlphabet.symm blankIn) blankOut
    _ _ _ (F.outputsFun x)
  simp only [TM2OutputsInTime,List.map_map,Function.comp_def,Equiv.invFun_as_coe,
    Equiv.apply_symm_apply,List.length_map] at h
  change TM2OutputsInTime
    (keepMachine F.tm F.inputAlphabet F.outputAlphabet (F.inputAlphabet.symm blankIn) blankOut)
    ((ea x).map F.inputAlphabet.invFun)
    (some (((ea x).map Sum.inl++(eb (f x)).map Sum.inr).map id))
    ((3*(Polynomial.X+1)+2*(size+1)+F.time).eval (ea x).length)
  simp only [TM2OutputsInTime,Equiv.invFun_as_coe,List.map_id_fun,id,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_one,Polynomial.eval_ofNat]
  refine ⟨h.toEvalsTo,h.steps_le_m.trans ?_⟩
  have he : (eb (f x)).length≤size.eval (ea x).length := machineOutputLength_polytime F x
  omega

end QMA1D

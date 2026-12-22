import QMA1D.TuringMachineComposition

/-! Run a linked subroutine repeatedly on the same word tape. The outer
controller stores a unary step count and resets the subroutine after each call. -/

namespace QMA1D

open Turing StateTransition

private inductive IterStack
  | input | pending | fuel | output
  deriving DecidableEq

private inductive IterLabel
  | parse | choose | feed | collect | emit
  deriving DecidableEq

private instance : Fintype IterStack :=
  ⟨{.input,.pending,.fuel,.output},by intro k; cases k <;> decide⟩

private instance : Fintype IterLabel :=
  ⟨{.parse,.choose,.feed,.collect,.emit},by intro l; cases l <;> decide⟩

section Iterate

variable {α : Type} [Fintype α] (M : FinTM2) (encode : α → M.Γ M.k₀)
  (decode : M.Γ M.k₁ → α) (blank : α)

private abbrev iterAlphabet (α : Type) : IterStack → Type
  | .input => Option α
  | .pending | .output => α
  | .fuel => Unit

private abbrev IterState (α : Type) := Option α × Bool
private abbrev IterControl := M.Λ ⊕ IterLabel
private abbrev IterStmt :=
  TM2.Stmt (machineStageAlphabet M.Γ (iterAlphabet α)) (IterControl M) (M.σ × IterState α)

private def iterGoto (l : IterControl M) : IterStmt (α := α) M :=
  .load (fun _ => (M.initialState,none,false)) (.goto (fun _ => l))

private def iterRead (k : M.K ⊕ IterStack) (read : machineStageAlphabet M.Γ (iterAlphabet α) k → α)
    (action : (M.σ × IterState α → α) → IterStmt (α := α) M) (done : IterStmt (α := α) M) :
    IterStmt (α := α) M :=
  .pop k (fun s a => (s.1,a.map read,false)) <|
    .branch (fun s => s.2.1.isSome) (action (fun s => s.2.1.getD blank)) done

private def iterProgram : IterLabel → IterStmt (α := α) M
  | .parse =>
    .pop (.inr .input) (fun s a => (s.1,a.bind id,a.isSome)) <|
      .branch (fun s => s.2.2)
        (.branch (fun s => s.2.1.isSome)
          (.push (.inr .pending) (fun s => s.2.1.getD blank) (iterGoto (α := α) M (.inr .parse)))
          (.push (.inr .fuel) (fun _ => ()) (iterGoto (α := α) M (.inr .parse))))
        (iterGoto (α := α) M (.inr .choose))
  | .choose =>
    .pop (.inr .fuel) (fun s a => (s.1,none,a.isSome)) <|
      .branch (fun s => s.2.2) (iterGoto (α := α) M (.inr .feed)) (iterGoto (α := α) M (.inr .emit))
  | .feed =>
    iterRead M blank (.inr .pending) id
      (fun p => .push (.inl M.k₀) (fun s => encode (p s)) (iterGoto (α := α) M (.inr .feed)))
      (iterGoto (α := α) M (.inl M.main))
  | .collect =>
    iterRead M blank (.inl M.k₁) decode
      (fun p => .push (.inr .pending) p (iterGoto (α := α) M (.inr .collect)))
      (iterGoto (α := α) M (.inr .choose))
  | .emit =>
    iterRead M blank (.inr .pending) id (fun p => .push (.inr .output) p (iterGoto (α := α) M (.inr .emit)))
      (.load (fun _ => (M.initialState,none,false)) .halt)

private def iterMachine : FinTM2 where
  K := M.K ⊕ IterStack
  k₀ := .inr .input
  k₁ := .inr .output
  Γ := machineStageAlphabet M.Γ (iterAlphabet α)
  Λ := IterControl M
  main := .inr .parse
  σ := M.σ × IterState α
  initialState := (M.initialState,none,false)
  kFin := by letI := M.kFin; infer_instance
  ΛFin := by letI := M.ΛFin; infer_instance
  σFin := by letI := M.σFin; infer_instance
  Γk₀Fin := inferInstanceAs (Fintype (Option α))
  m
    | .inl l => machineStageStatement Sum.inl (.inr .collect) (M.m l)
    | .inr l => iterProgram M encode decode blank l

private structure IterData (α : Type) where
  input : List (Option α) := []
  pending : List α := []
  fuel : List Unit := []
  output : List α := []

private def iterBank (x : IterData α) : ∀ k, List (iterAlphabet α k)
  | .input => x.input
  | .pending => x.pending
  | .fuel => x.fuel
  | .output => x.output

private abbrev IC := (iterMachine M encode decode blank).Cfg

private def iterCfg (l : Option (IterControl M)) (x : IterData α)
    (a : ∀ k, List (M.Γ k) := fun _ => []) : IC M encode decode blank where
  l := l
  var := (M.initialState,none,false)
  stk := machineStageStacks a (iterBank x)

private def iterAt (l : IterLabel) (x : IterData α) (a : ∀ k, List (M.Γ k) := fun _ => []) :
    IC M encode decode blank :=
  iterCfg M encode decode blank (some (.inr l)) x a

private def iterOne {a b : IC M encode decode blank}
    (h : (iterMachine M encode decode blank).step a=some b) :
    EvalsToInTime (iterMachine M encode decode blank).step a (some b) 1 :=
  ⟨⟨1,by change (iterMachine M encode decode blank).step a=some b; exact h⟩,le_rfl⟩

private def iterTransfer {P Q : Type} (f : P → Q)
    (start : List P → List Q → IC M encode decode blank)
    (finish : List Q → IC M encode decode blank)
    (cons : ∀ a xs ys, (iterMachine M encode decode blank).step (start (a::xs) ys) =
      some (start xs (f a::ys)))
    (nil : ∀ ys, (iterMachine M encode decode blank).step (start [] ys)=some (finish ys))
    (xs : List P) (ys : List Q) :
    EvalsToInTime (iterMachine M encode decode blank).step
      (start xs ys) (some (finish ((xs.map f).reverse++ys))) (xs.length+1) := by
  induction xs generalizing ys with
  | nil => exact iterOne M encode decode blank (nil ys)
  | cons a xs ih =>
    have h := EvalsToInTime.trans _ _ _ _ _ _
      (iterOne M encode decode blank (cons a xs ys)) (ih (f a::ys))
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons] using h

private def iterParseWord (xs : List α) (pending : List α) (fuel : List Unit) :
    EvalsToInTime (iterMachine M encode decode blank).step
      (iterAt M encode decode blank .parse {input:=xs.map some,pending:=pending,fuel:=fuel})
      (some (iterAt M encode decode blank .choose {pending:=xs.reverse++pending,fuel:=fuel})) (xs.length+1) := by
  induction xs generalizing pending with
  | nil =>
    apply iterOne
    refine congrArg (fun S : ∀ k, List (machineStageAlphabet M.Γ (iterAlphabet α) k) => some
      ({l:=some (.inr .choose),var:=(M.initialState,none,false),stk:=S} : IC M encode decode blank)) ?_
    funext k
    rcases k with k|k
    · rfl
    · cases k <;> rfl
  | cons a xs ih =>
    have h : (iterMachine M encode decode blank).step
        (iterAt M encode decode blank .parse {input:=(a::xs).map some,pending:=pending,fuel:=fuel}) =
        some (iterAt M encode decode blank .parse {input:=xs.map some,pending:=a::pending,fuel:=fuel}) := by
      refine congrArg (fun S : ∀ k, List (machineStageAlphabet M.Γ (iterAlphabet α) k) => some
        ({l:=some (.inr .parse),var:=(M.initialState,none,false),stk:=S} : IC M encode decode blank)) ?_
      funext k
      rcases k with k|k
      · rfl
      · cases k <;> rfl
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons] using
      EvalsToInTime.trans _ _ _ _ _ _ (iterOne M encode decode blank h) (ih (a::pending))

private def iterParseFuel (n : ℕ) (xs : List α) (fuel : List Unit) :
    EvalsToInTime (iterMachine M encode decode blank).step
      (iterAt M encode decode blank .parse {input:=List.replicate n none++xs.map some,fuel:=fuel})
      (some (iterAt M encode decode blank .choose {pending:=xs.reverse,fuel:=List.replicate n ()++fuel}))
      (xs.length+1+n) := by
  induction n generalizing fuel with
  | zero => simpa only [List.replicate_zero,List.nil_append,List.append_nil,Nat.add_zero] using
      iterParseWord M encode decode blank xs [] fuel
  | succ n ih =>
    have h : (iterMachine M encode decode blank).step
        (iterAt M encode decode blank .parse {input:=none::(List.replicate n none++xs.map some),fuel:=fuel}) =
        some (iterAt M encode decode blank .parse {input:=List.replicate n none++xs.map some,fuel:=()::fuel}) := by
      refine congrArg (fun S : ∀ k, List (machineStageAlphabet M.Γ (iterAlphabet α) k) => some
        ({l:=some (.inr .parse),var:=(M.initialState,none,false),stk:=S} : IC M encode decode blank)) ?_
      funext k
      rcases k with k|k
      · rfl
      · cases k <;> rfl
    have he := EvalsToInTime.trans _ _ _ _ _ _ (iterOne M encode decode blank h) (ih (()::fuel))
    have hf : List.replicate n ()++()::fuel=List.replicate (n+1) ()++fuel := by
      rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    rw [hf] at he
    simpa only [List.replicate_succ,List.cons_append,Nat.add_assoc] using he


private theorem iterChoose_cons (xs : List α) (fuel : List Unit) :
    (iterMachine M encode decode blank).step (iterAt M encode decode blank .choose {pending:=xs,fuel:=()::fuel}) =
      some (iterAt M encode decode blank .feed {pending:=xs,fuel:=fuel}) := by
  refine congrArg (fun S : ∀ k, List (machineStageAlphabet M.Γ (iterAlphabet α) k) => some
    ({l:=some (.inr .feed),var:=(M.initialState,none,false),stk:=S} : IC M encode decode blank)) ?_
  funext k
  rcases k with k|k
  · rfl
  · cases k <;> rfl

private theorem iterChoose_nil (xs : List α) :
    (iterMachine M encode decode blank).step (iterAt M encode decode blank .choose {pending:=xs}) =
      some (iterAt M encode decode blank .emit {pending:=xs}) := by
  refine congrArg (fun S : ∀ k, List (machineStageAlphabet M.Γ (iterAlphabet α) k) => some
    ({l:=some (.inr .emit),var:=(M.initialState,none,false),stk:=S} : IC M encode decode blank)) ?_
  funext k
  rcases k with k|k
  · rfl
  · cases k <;> rfl

private def iterFeed (xs : List α) (acc : List (M.Γ M.k₀)) (fuel : List Unit) :
    EvalsToInTime (iterMachine M encode decode blank).step
      (iterAt M encode decode blank .feed {pending:=xs,fuel:=fuel} (initList M acc).stk)
      (some (machineStageCfg Sum.inl (.inr .collect) (none,false)
        (iterBank (α := α) {fuel:=fuel}) (initList M ((xs.map encode).reverse++acc)))) (xs.length+1) := by
  let start (xs : List α) (acc : List (M.Γ M.k₀)) :=
    iterAt M encode decode blank .feed {pending:=xs,fuel:=fuel} (initList M acc).stk
  let finish (ys : List (M.Γ M.k₀)) : IC M encode decode blank :=
    machineStageCfg Sum.inl (.inr IterLabel.collect) (none,false)
      (iterBank (α := α) {fuel:=fuel}) (initList M ys)
  refine iterTransfer M encode decode blank encode start finish ?_ ?_ xs acc
  · intro a xs acc
    change some (TM2.stepAux (iterProgram M encode decode blank .feed) _ _) = _
    simp only [iterProgram,iterRead,TM2.stepAux,start,iterAt,iterCfg,machineStageStacks,iterBank,
      List.head?,List.tail,Option.map_some,Option.isSome,Option.getD,Bool.cond_true,iterGoto,id]
    refine congrArg (fun S : ∀ k, List (machineStageAlphabet M.Γ (iterAlphabet α) k) => some
      ({l:=some (.inr .feed),var:=(M.initialState,none,false),stk:=S} : IC M encode decode blank)) ?_
    funext k
    rcases k with k|k
    · by_cases hk : k=M.k₀
      · subst k
        rw [Function.update_self,Function.update_of_ne (by intro h; cases h)]
        change encode a::(initList M acc).stk M.k₀=(initList M (encode a::acc)).stk M.k₀
        rw [machineInitList_at,machineInitList_at]
      · rw [Function.update_of_ne (fun h => hk (Sum.inl.inj h)),Function.update_of_ne (by intro h; cases h)]
        exact (machineInitList_off acc hk).trans (machineInitList_off (encode a::acc) hk).symm
    · cases k <;> rfl
  · intro acc
    refine congrArg (fun S : ∀ k, List (machineStageAlphabet M.Γ (iterAlphabet α) k) => some
      ({l:=some (.inl M.main),var:=(M.initialState,none,false),stk:=S} : IC M encode decode blank)) ?_
    funext k
    rcases k with k|k
    · rfl
    · cases k <;> rfl

private def iterCollect (xs : List (M.Γ M.k₁)) (acc : List α) (fuel : List Unit) :
    EvalsToInTime (iterMachine M encode decode blank).step
      (iterAt M encode decode blank .collect {pending:=acc,fuel:=fuel} (haltList M xs).stk)
      (some (iterAt M encode decode blank .choose {pending:=(xs.map decode).reverse++acc,fuel:=fuel}))
      (xs.length+1) := by
  let start (xs : List (M.Γ M.k₁)) (acc : List α) :=
    iterAt M encode decode blank .collect {pending:=acc,fuel:=fuel} (haltList M xs).stk
  let finish (ys : List α) := iterAt M encode decode blank .choose {pending:=ys,fuel:=fuel}
  refine iterTransfer M encode decode blank decode start finish ?_ ?_ xs acc
  · intro a xs acc
    change some (TM2.stepAux (iterProgram M encode decode blank .collect) _ _) = _
    simp only [iterProgram,iterRead,TM2.stepAux,start,iterAt,iterCfg,machineStageStacks,
      machineHaltList_at,List.head?,List.tail,Option.map_some,Option.isSome,Option.getD,Bool.cond_true,iterGoto]
    refine congrArg (fun S : ∀ k, List (machineStageAlphabet M.Γ (iterAlphabet α) k) => some
      ({l:=some (.inr .collect),var:=(M.initialState,none,false),stk:=S} : IC M encode decode blank)) ?_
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
    change some (TM2.stepAux (iterProgram M encode decode blank .collect) _ _) = _
    simp only [iterProgram,iterRead,TM2.stepAux,machineStageStacks,machineHaltList_at,List.head?,List.tail,
      Option.map_none,Option.isSome,Bool.cond_false,iterGoto]
    refine congrArg (fun S : ∀ k, List (machineStageAlphabet M.Γ (iterAlphabet α) k) => some
      ({l:=some (.inr .choose),var:=(M.initialState,none,false),stk:=S} : IC M encode decode blank)) ?_
    funext k
    rcases k with k|k
    · by_cases hk : k=M.k₁
      · subst k
        rw [Function.update_self]
        rfl
      · rw [Function.update_of_ne (fun h => hk (Sum.inl.inj h))]
        exact machineHaltList_off [] hk
    · cases k <;> rfl

private def iterEmit (rev acc : List α) :
    EvalsToInTime (iterMachine M encode decode blank).step (iterAt M encode decode blank .emit {pending:=rev,output:=acc})
      (some (iterCfg M encode decode blank none {output:=rev.reverse++acc})) (rev.length+1) := by
  have h := iterTransfer M encode decode blank id
    (fun rev acc => iterAt M encode decode blank .emit {pending:=rev,output:=acc})
    (fun out => iterCfg M encode decode blank none {output:=out})
    (by
      intro a xs ys
      refine congrArg (fun S : ∀ k, List (machineStageAlphabet M.Γ (iterAlphabet α) k) => some
        ({l:=some (.inr .emit),var:=(M.initialState,none,false),stk:=S} : IC M encode decode blank)) ?_
      funext k
      rcases k with k|k
      · rfl
      · cases k <;> rfl)
    (by
      intro ys
      refine congrArg (fun S : ∀ k, List (machineStageAlphabet M.Γ (iterAlphabet α) k) => some
        ({l:=none,var:=(M.initialState,none,false),stk:=S} : IC M encode decode blank)) ?_
      funext k
      rcases k with k|k
      · rfl
      · cases k <;> rfl)
    rev acc
  simpa only [List.map_id_fun,id] using h

end Iterate

private noncomputable def iterRuns {S α : Type} [Fintype α] {word : S → List α} {f : S → S}
    (F : TM2ComputableInPolyTime word word f) (blank : α)
    (n : ℕ) (x : S) (W : ℕ) (hW : ∀ j≤n, (word ((f^[j]) x)).length≤W) :
    let M := F.tm
    let encode := F.inputAlphabet.invFun
    let decode := F.outputAlphabet.toFun
    EvalsToInTime (iterMachine M encode decode blank).step
      (iterAt M encode decode blank .choose {pending:=(word x).reverse,fuel:=List.replicate n ()})
      (some (iterCfg M encode decode blank none {output:=word ((f^[n]) x)}))
      (n*(F.time.eval W+2*(W+1)+1)+(W+2)) := by
  intro M encode decode
  induction n generalizing x with
  | zero =>
    let xs := word x
    have h₀ := iterOne M encode decode blank (iterChoose_nil M encode decode blank xs.reverse)
    have h₁ := iterEmit M encode decode blank xs.reverse []
    simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at h₁
    have h := EvalsToInTime.trans _ _ _ _ _ _ h₀ h₁
    have hlen : xs.length≤W := hW 0 le_rfl
    refine ⟨h.toEvalsTo,h.steps_le_m.trans ?_⟩
    simp only [zero_mul,zero_add]
    omega
  | succ n ih =>
    let xs := word x
    let fuel := List.replicate n ()
    let K := iterMachine M encode decode blank
    let data : IterData α := {fuel:=fuel}
    let y := word (f x)
    let v := y.map F.outputAlphabet.invFun
    have h₀ := iterOne M encode decode blank (iterChoose_cons M encode decode blank xs.reverse fuel)
    have h₁ := iterFeed M encode decode blank xs.reverse [] fuel
    have h₂ := machineStage_runs Sum.inl (.inr .collect) M.m K.m (fun _ => rfl)
      (none,false) (iterBank data) (initList M (xs.map encode)) (haltList M v) (F.time.eval xs.length) (F.outputsFun x)
    have h₃ := iterCollect M encode decode blank v [] fuel
    have h₄ := ih (f x) (by
      intro j hj
      exact hW (j+1) (Nat.succ_le_succ hj))
    have hm : v.map decode=y := by
      change (y.map F.outputAlphabet.invFun).map F.outputAlphabet.toFun=y
      simp only [List.map_map,Function.comp_def,Equiv.invFun_as_coe,Equiv.toFun_as_coe,Equiv.apply_symm_apply]
      simp
    simp only [List.map_reverse,List.reverse_reverse,List.append_nil,List.length_reverse,machineInitList_empty] at h₁
    rw [hm,List.append_nil] at h₃
    have h := EvalsToInTime.trans _ _ _ _ _ _
      (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _
        (EvalsToInTime.trans _ _ _ _ _ _ h₀ h₁) h₂) h₃) h₄
    have hx : xs.length≤W := hW 0 (Nat.zero_le _)
    have hy : y.length≤W := hW 1 (Nat.succ_le_succ (Nat.zero_le _))
    have ht : F.time.eval xs.length≤F.time.eval W := polynomialNat_eval_mono F.time hx
    refine ⟨h.toEvalsTo,h.steps_le_m.trans ?_⟩
    change _≤(n+1)*(F.time.eval W+2*(W+1)+1)+(W+2)
    rw [Nat.add_mul]
    simp only [one_mul,v,List.length_map]
    omega

/-- Iterate a routine on an encoded state using a unary count. Width bounds for
the intermediate states are part of the proof for a particular loop. -/
noncomputable def machineEncodedIteration_polytime {X S α : Type} [Fintype α]
    {word : S → List α} {f : S → S} (F : TM2ComputableInPolyTime word word f) (blank : α)
    (n : X → ℕ) (state : X → S) (width : Polynomial ℕ)
    (hwidth : ∀ x j, j≤n x → (word ((f^[j]) (state x))).length≤width.eval (n x+(word (state x)).length)) :
    TM2ComputableInPolyTime (fun x => List.replicate (n x) none++(word (state x)).map some)
      word (fun x => (f^[n x]) (state x)) := by
  let M := F.tm
  let encode := F.inputAlphabet.invFun
  let decode := F.outputAlphabet.toFun
  let K := iterMachine M encode decode blank
  refine {
    tm:=K
    inputAlphabet:=Equiv.refl _
    outputAlphabet:=Equiv.refl _
    time:=(Polynomial.X+1)+Polynomial.X*(F.time.comp width+2*(width+1)+1)+(width+2)
    outputsFun:=?_}
  intro x
  let w := word (state x)
  let r := n x
  let W := width.eval (r+w.length)
  let en := List.replicate r none++w.map some
  let out := word ((f^[r]) (state x))
  have h₀ := iterParseFuel M encode decode blank r w []
  have h₁ := iterRuns F blank r (state x) W (hwidth x)
  simp only [List.append_nil] at h₀
  have h := EvalsToInTime.trans _ _ _ _ _ _ h₀ h₁
  have hi : initList K en=iterAt M encode decode blank .parse {input:=en} := by
    refine congrArg (fun S : ∀ k, List (machineStageAlphabet M.Γ (iterAlphabet α) k) =>
      ({l:=some (.inr .parse),var:=(M.initialState,none,false),stk:=S} : K.Cfg)) ?_
    funext k
    rcases k with k|k
    · exact machineInitList_off (M := K) en
        (show (Sum.inl k : M.K ⊕ IterStack) ≠ .inr .input from by intro e; cases e)
    · cases k <;> rfl
  have ho : haltList K out=iterCfg M encode decode blank none {output:=out} := by
    refine congrArg (fun S : ∀ k, List (machineStageAlphabet M.Γ (iterAlphabet α) k) =>
      ({l:=none,var:=(M.initialState,none,false),stk:=S} : K.Cfg)) ?_
    funext k
    rcases k with k|k
    · exact machineHaltList_off (M := K) out
        (show (Sum.inl k : M.K ⊕ IterStack) ≠ .inr .output from by intro e; cases e)
    · cases k <;> rfl
  change TM2OutputsInTime K (en.map id) (some (out.map id))
    (((Polynomial.X+1)+Polynomial.X*(F.time.comp width+2*(width+1)+1)+(width+2)).eval en.length)
  simp only [List.map_id_fun,id,TM2OutputsInTime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_one,Polynomial.eval_ofNat,Polynomial.eval_comp,hi]
  change EvalsToInTime K.step _ (some (haltList K out)) _
  rw [ho]
  refine ⟨h.toEvalsTo,h.steps_le_m.trans ?_⟩
  have hlen : en.length=r+w.length := by simp only [en,List.length_append,List.length_replicate,List.length_map]
  rw [hlen]
  let B := F.time.eval W+2*(W+1)+1
  change r*B+(W+2)+(w.length+1+r)≤(r+w.length+1)+(r+w.length)*B+(W+2)
  have he : r*B≤(r+w.length)*B := Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  omega

/-- Iterate a list routine using a unary count. -/
noncomputable def machineIteration_polytime {X α : Type} [Fintype α] {f : List α → List α}
    (F : TM2ComputableInPolyTime (fun xs => xs) (fun ys => ys) f) (blank : α)
    (n : X → ℕ) (word : X → List α) (width : Polynomial ℕ)
    (hwidth : ∀ x j, j≤n x → ((f^[j]) (word x)).length≤width.eval (n x+(word x).length)) :
    TM2ComputableInPolyTime (fun x => List.replicate (n x) none++(word x).map some)
      (fun ys : List α => ys) (fun x => (f^[n x]) (word x)) :=
  machineEncodedIteration_polytime F blank n word width hwidth

end QMA1D

import QMA1D.TuringMachineComposition

/-! Apply one verified routine to each record of a delimited input tape. The
number of records is dynamic, and the same finite subroutine is reused. -/

namespace QMA1D

open Turing StateTransition

def encodedRows {X A : Type} (word : X → List A) (xs : List X) : List (Option A) :=
  xs.flatMap (fun x => (word x).map some++[none])

/-- Each row uses its payload and one delimiter. -/
theorem encodedRows_length_le {X A : Type} (word : X → List A) (rows : List X) (w : ℕ)
    (h : ∀ x∈rows, (word x).length ≤ w) :
    (encodedRows word rows).length≤rows.length*(w+1) := by
  induction rows with
  | nil => simp [encodedRows]
  | cons a rows ih =>
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [encodedRows,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,List.length_nil,
      Nat.succ_mul] at ht ⊢
    omega

private inductive RowStack
  | input | pending | collected | output
  deriving DecidableEq

private inductive RowLabel
  | start | read | feed | collect | emit
  deriving DecidableEq

private instance : Fintype RowStack :=
  ⟨{.input,.pending,.collected,.output},by intro k; cases k <;> decide⟩

private instance : Fintype RowLabel :=
  ⟨{.start,.read,.feed,.collect,.emit},by intro l; cases l <;> decide⟩

section Rows

variable {A B : Type} [Fintype A] [Fintype B] (M : FinTM2)
  (encode : A → M.Γ M.k₀) (decode : M.Γ M.k₁ → B) (blank : A)

private abbrev rowAlphabet (A B : Type) : RowStack → Type
  | .input => Option A
  | .pending => A
  | .collected | .output => Option B

private abbrev RowMemory (A B : Type) := Option (Option A) × Option (Option B)
private abbrev RowControl := M.Λ ⊕ RowLabel
private abbrev RowStmt :=
  TM2.Stmt (machineStageAlphabet M.Γ (rowAlphabet A B)) (RowControl M) (M.σ × RowMemory A B)

private def rowGoto (l : RowControl M) : RowStmt (A := A) (B := B) M :=
  .load (fun _ => (M.initialState,none,none)) (.goto (fun _ => l))

private def rowProgram : RowLabel → RowStmt (A := A) (B := B) M
  | .start =>
    .peek (.inr .input) (fun s a => (s.1,a,none)) <|
      .branch (fun s => s.2.1.isSome) (rowGoto M (.inr .read)) (rowGoto M (.inr .emit))
  | .read =>
    .pop (.inr .input) (fun s a => (s.1,a,none)) <|
      .branch (fun s => (s.2.1.bind id).isSome)
        (.push (.inr .pending) (fun s => (s.2.1.bind id).getD blank) (rowGoto M (.inr .read)))
        (rowGoto M (.inr .feed))
  | .feed =>
    .pop (.inr .pending) (fun s a => (s.1,a.map some,none)) <|
      .branch (fun s => s.2.1.isSome)
        (.push (.inl M.k₀) (fun s => encode ((s.2.1.bind id).getD blank)) (rowGoto M (.inr .feed)))
        (rowGoto M (.inl M.main))
  | .collect =>
    .pop (.inl M.k₁) (fun s a => (s.1,none,a.map (some ∘ decode))) <|
      .branch (fun s => s.2.2.isSome)
        (.push (.inr .collected) (fun s => s.2.2.getD none) (rowGoto M (.inr .collect)))
        (.push (.inr .collected) (fun _ => none) (rowGoto M (.inr .start)))
  | .emit =>
    .pop (.inr .collected) (fun s a => (s.1,none,a)) <|
      .branch (fun s => s.2.2.isSome)
        (.push (.inr .output) (fun s => s.2.2.getD none) (rowGoto M (.inr .emit)))
        (.load (fun _ => (M.initialState,none,none)) .halt)

private def rowMachine : FinTM2 where
  K := M.K ⊕ RowStack
  k₀ := .inr .input
  k₁ := .inr .output
  Γ := machineStageAlphabet M.Γ (rowAlphabet A B)
  Λ := RowControl M
  main := .inr .start
  σ := M.σ × RowMemory A B
  initialState := (M.initialState,none,none)
  kFin := by letI := M.kFin; infer_instance
  ΛFin := by letI := M.ΛFin; infer_instance
  σFin := by letI := M.σFin; infer_instance
  Γk₀Fin := inferInstanceAs (Fintype (Option A))
  m
    | .inl l => machineStageStatement Sum.inl (.inr .collect) (M.m l)
    | .inr l => rowProgram M encode decode blank l

private structure RowData (A B : Type) where
  input : List (Option A) := []
  pending : List A := []
  collected : List (Option B) := []
  output : List (Option B) := []

private def rowBank (x : RowData A B) : ∀ k, List (rowAlphabet A B k)
  | .input => x.input
  | .pending => x.pending
  | .collected => x.collected
  | .output => x.output

private abbrev RC := (rowMachine M encode decode blank).Cfg

private def rowCfg (l : Option (RowControl M)) (x : RowData A B)
    (bank : ∀ k, List (M.Γ k) := fun _ => []) : RC M encode decode blank where
  l := l
  var := (M.initialState,none,none)
  stk := machineStageStacks bank (rowBank x)

private def rowAt (l : RowLabel) (x : RowData A B) (bank : ∀ k, List (M.Γ k) := fun _ => []) :
    RC M encode decode blank :=
  rowCfg M encode decode blank (some (.inr l)) x bank

private def rowOne {a b : RC M encode decode blank}
    (h : (rowMachine M encode decode blank).step a=some b) :
    EvalsToInTime (rowMachine M encode decode blank).step a (some b) 1 :=
  ⟨⟨1,by change (rowMachine M encode decode blank).step a=some b; exact h⟩,le_rfl⟩

private def rowTransfer {P Q : Type} (f : P → Q)
    (start : List P → List Q → RC M encode decode blank)
    (finish : List Q → RC M encode decode blank)
    (cons : ∀ a xs ys, (rowMachine M encode decode blank).step (start (a::xs) ys) =
      some (start xs (f a::ys)))
    (nil : ∀ ys, (rowMachine M encode decode blank).step (start [] ys)=some (finish ys))
    (xs : List P) (ys : List Q) :
    EvalsToInTime (rowMachine M encode decode blank).step
      (start xs ys) (some (finish ((xs.map f).reverse++ys))) (xs.length+1) := by
  induction xs generalizing ys with
  | nil => exact rowOne M encode decode blank (nil ys)
  | cons a xs ih =>
    have h := EvalsToInTime.trans _ _ _ _ _ _
      (rowOne M encode decode blank (cons a xs ys)) (ih (f a::ys))
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons] using h

private theorem rowStart (x : RowData A B) :
    (rowMachine M encode decode blank).step (rowAt M encode decode blank .start x) =
      some (rowAt M encode decode blank (if x.input.isEmpty then .emit else .read) x) := by
  cases h : x.input
  all_goals
    simp only [FinTM2.step,rowMachine,rowAt,rowCfg,TM2.step,rowProgram,TM2.stepAux,machineStageStacks,
      rowBank,h,List.head?,List.isEmpty_nil,List.isEmpty_cons,Option.isSome,Bool.cond_true,Bool.cond_false,
      Bool.false_eq_true,ite_true,ite_false,rowGoto] <;> rfl

private def rowRead (x : RowData A B) (xs : List A) (pending : List A) :
    EvalsToInTime (rowMachine M encode decode blank).step
      (rowAt M encode decode blank .read {x with input:=xs.map some++none::x.input,pending:=pending})
      (some (rowAt M encode decode blank .feed {x with pending:=xs.reverse++pending})) (xs.length+1) := by
  let start (xs pending : List A) :=
    rowAt M encode decode blank .read {x with input:=xs.map some++none::x.input,pending:=pending}
  let finish (ys : List A) := rowAt M encode decode blank .feed {x with pending:=ys}
  simpa only [List.map_id_fun,id] using rowTransfer M encode decode blank id start finish
    (by
      intro a xs ys
      refine congrArg (fun S : ∀ k, List (machineStageAlphabet M.Γ (rowAlphabet A B) k) => some
        ({l:=some (.inr .read),var:=(M.initialState,none,none),stk:=S} : RC M encode decode blank)) ?_
      funext k
      rcases k with k|k
      · rfl
      · cases k <;> rfl)
    (by
      intro ys
      refine congrArg (fun S : ∀ k, List (machineStageAlphabet M.Γ (rowAlphabet A B) k) => some
        ({l:=some (.inr .feed),var:=(M.initialState,none,none),stk:=S} : RC M encode decode blank)) ?_
      funext k
      rcases k with k|k
      · rfl
      · cases k <;> rfl)
    xs pending

private def rowFeed (x : RowData A B) (xs : List A) (acc : List (M.Γ M.k₀)) :
    EvalsToInTime (rowMachine M encode decode blank).step
      (rowAt M encode decode blank .feed {x with pending:=xs} (initList M acc).stk)
      (some (machineStageCfg Sum.inl (.inr .collect) (none,none)
        (rowBank {x with pending:=[]}) (initList M ((xs.map encode).reverse++acc)))) (xs.length+1) := by
  let start (xs : List A) (acc : List (M.Γ M.k₀)) :=
    rowAt M encode decode blank .feed {x with pending:=xs} (initList M acc).stk
  let finish (ys : List (M.Γ M.k₀)) : RC M encode decode blank :=
    machineStageCfg Sum.inl (.inr RowLabel.collect) (none,none) (rowBank {x with pending:=[]}) (initList M ys)
  refine rowTransfer M encode decode blank encode start finish ?_ ?_ xs acc
  · intro a xs acc
    change some (TM2.stepAux (rowProgram M encode decode blank .feed) _ _) = _
    simp only [rowProgram,TM2.stepAux,start,rowAt,rowCfg,machineStageStacks,rowBank,
      List.head?,List.tail,Option.map_some,Option.isSome,Option.getD,Option.bind,Bool.cond_true,rowGoto,id]
    refine congrArg (fun S : ∀ k, List (machineStageAlphabet M.Γ (rowAlphabet A B) k) => some
      ({l:=some (.inr .feed),var:=(M.initialState,none,none),stk:=S} : RC M encode decode blank)) ?_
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
    refine congrArg (fun S : ∀ k, List (machineStageAlphabet M.Γ (rowAlphabet A B) k) => some
      ({l:=some (.inl M.main),var:=(M.initialState,none,none),stk:=S} : RC M encode decode blank)) ?_
    funext k
    rcases k with k|k
    · rfl
    · cases k <;> rfl

private def rowCollect (x : RowData A B) (xs : List (M.Γ M.k₁)) (acc : List (Option B)) :
    EvalsToInTime (rowMachine M encode decode blank).step
      (rowAt M encode decode blank .collect {x with collected:=acc} (haltList M xs).stk)
      (some (rowAt M encode decode blank .start {x with collected:=none::((xs.map (some ∘ decode)).reverse++acc)}))
      (xs.length+1) := by
  let start (xs : List (M.Γ M.k₁)) (acc : List (Option B)) :=
    rowAt M encode decode blank .collect {x with collected:=acc} (haltList M xs).stk
  let finish (acc : List (Option B)) := rowAt M encode decode blank .start {x with collected:=none::acc}
  refine rowTransfer M encode decode blank (some ∘ decode) start finish ?_ ?_ xs acc
  · intro a xs acc
    change some (TM2.stepAux (rowProgram M encode decode blank .collect) _ _) = _
    simp only [rowProgram,TM2.stepAux,start,rowAt,rowCfg,machineStageStacks,
      machineHaltList_at,List.head?,List.tail,Option.map_some,Option.isSome,Option.getD,Bool.cond_true,rowGoto]
    refine congrArg (fun S : ∀ k, List (machineStageAlphabet M.Γ (rowAlphabet A B) k) => some
      ({l:=some (.inr .collect),var:=(M.initialState,none,none),stk:=S} : RC M encode decode blank)) ?_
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
    change some (TM2.stepAux (rowProgram M encode decode blank .collect) _ _) = _
    simp only [rowProgram,TM2.stepAux,machineStageStacks,machineHaltList_at,
      List.head?,List.tail,Option.map_none,Option.isSome,Bool.cond_false,rowGoto]
    refine congrArg (fun S : ∀ k, List (machineStageAlphabet M.Γ (rowAlphabet A B) k) => some
      ({l:=some (.inr .start),var:=(M.initialState,none,none),stk:=S} : RC M encode decode blank)) ?_
    funext k
    rcases k with k|k
    · by_cases hk : k=M.k₁
      · subst k
        rw [Function.update_of_ne (by intro h; cases h),Function.update_self]
        rfl
      · rw [Function.update_of_ne (by intro h; cases h),Function.update_of_ne (fun h => hk (Sum.inl.inj h))]
        exact machineHaltList_off [] hk
    · cases k <;> rfl

private def rowEmit (rev acc : List (Option B)) :
    EvalsToInTime (rowMachine M encode decode blank).step
      (rowAt M encode decode blank .emit {collected:=rev,output:=acc})
      (some (rowCfg M encode decode blank none {output:=rev.reverse++acc})) (rev.length+1) := by
  simpa only [List.map_id_fun,id] using rowTransfer M encode decode blank id
    (fun rev acc => rowAt M encode decode blank .emit {collected:=rev,output:=acc})
    (fun out => rowCfg M encode decode blank none {output:=out})
    (by
      intro a xs ys
      refine congrArg (fun S : ∀ k, List (machineStageAlphabet M.Γ (rowAlphabet A B) k) => some
        ({l:=some (.inr .emit),var:=(M.initialState,none,none),stk:=S} : RC M encode decode blank)) ?_
      funext k
      rcases k with k|k
      · rfl
      · cases k <;> rfl)
    (by
      intro ys
      refine congrArg (fun S : ∀ k, List (machineStageAlphabet M.Γ (rowAlphabet A B) k) => some
        ({l:=none,var:=(M.initialState,none,none),stk:=S} : RC M encode decode blank)) ?_
      funext k
      rcases k with k|k
      · rfl
      · cases k <;> rfl)
    rev acc

end Rows


private def rowAll {X Y A B : Type} [Fintype A] [Fintype B]
    {ea : X → List A} {eb : Y → List B} {f : X → Y}
    (F : TM2ComputableInPolyTime ea eb f) (blank : A) (xs : List X) (acc : List (Option B))
    (L W : ℕ) (hin : ∀ a∈xs, (ea a).length≤L) (hout : ∀ a∈xs, (eb (f a)).length≤W) :
    let M := F.tm
    let enc := F.inputAlphabet.invFun
    let dec := F.outputAlphabet.toFun
    EvalsToInTime (rowMachine M enc dec blank).step
      (rowAt M enc dec blank .start {input:=encodedRows ea xs,collected:=acc})
      (some (rowCfg M enc dec blank none {output:=acc.reverse++encodedRows eb (xs.map f)}))
      (xs.length*(F.time.eval L+2*L+2*W+10)+acc.length+3) := by
  intro M enc dec
  induction xs generalizing acc with
  | nil =>
    have h₀ := rowOne M enc dec blank (rowStart M enc dec blank {collected:=acc})
    have h₁ := rowEmit M enc dec blank acc []
    simp only [List.append_nil] at h₁
    have hh := EvalsToInTime.trans _ _ _ _ _ _ h₀ h₁
    simp only [encodedRows,List.map_nil,List.flatMap_nil,List.append_nil,List.length_nil,zero_mul,zero_add]
    exact ⟨hh.toEvalsTo,hh.steps_le_m.trans (by omega)⟩
  | cons a xs ih =>
    let K := rowMachine M enc dec blank
    let tail := encodedRows ea xs
    let x : RowData A B := {input:=tail,collected:=acc}
    let inWord := ea a
    let outWord := eb (f a)
    let outEnc := outWord.map F.outputAlphabet.invFun
    let acc' := none::((outWord.map some).reverse++acc)
    have h₀ := rowOne M enc dec blank (rowStart M enc dec blank {x with input:=inWord.map some++none::tail})
    have z : ((inWord.map some)++none::tail).isEmpty=false := by cases inWord <;> rfl
    simp only [z,Bool.false_eq_true,ite_false] at h₀
    have h₁ := rowRead M enc dec blank x inWord []
    have h₂ := rowFeed M enc dec blank x inWord.reverse []
    have h₃ := machineStage_runs Sum.inl (.inr .collect) M.m K.m (fun _ => rfl)
      (none,none) (rowBank x) (initList M (inWord.map enc)) (haltList M outEnc)
      (F.time.eval inWord.length) (F.outputsFun a)
    have h₄ := rowCollect M enc dec blank x outEnc acc
    have hmap : outEnc.map (some ∘ dec)=outWord.map some := by
      simp only [outEnc,List.map_map,Function.comp_def,dec,Equiv.invFun_as_coe,Equiv.toFun_as_coe,Equiv.apply_symm_apply]
    have h₅ := ih acc' (fun a ha => hin a (List.mem_cons_of_mem _ ha)) (fun a ha => hout a (List.mem_cons_of_mem _ ha))
    simp only [List.append_nil] at h₁
    simp only [List.map_reverse,List.reverse_reverse,List.append_nil,List.length_reverse,machineInitList_empty] at h₂
    rw [hmap] at h₄
    have h := EvalsToInTime.trans _ _ _ _ _ _
      (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _
        (EvalsToInTime.trans _ _ _ _ _ _ h₀ h₁) h₂) h₃) h₄) h₅
    have hr : acc'.reverse++encodedRows eb (xs.map f)=acc.reverse++encodedRows eb ((a::xs).map f) := by
      simp only [acc',encodedRows,List.reverse_cons,List.reverse_append,List.reverse_reverse,List.map_cons,
        List.flatMap_cons,List.append_assoc,outWord]
    rw [hr] at h
    have he : encodedRows ea (a::xs)=inWord.map some++none::tail := by
      simp only [encodedRows,List.flatMap_cons,inWord,tail,List.append_assoc,List.singleton_append]
    rw [he]
    refine ⟨h.toEvalsTo,h.steps_le_m.trans ?_⟩
    have ha : inWord.length≤L := hin a (List.mem_cons_self ..)
    have hb : outWord.length≤W := hout a (List.mem_cons_self ..)
    have ht : F.time.eval inWord.length≤F.time.eval L := polynomialNat_eval_mono F.time ha
    simp only [acc',outEnc,List.length_cons,List.length_append,List.length_reverse,List.length_map,Nat.add_mul,one_mul]
    omega

private theorem encodedRows_count {X A : Type} (ea : X → List A) (xs : List X) :
    xs.length≤(encodedRows ea xs).length := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    simp only [encodedRows,List.flatMap_cons,List.length_append,List.length_map,List.length_cons] at ih ⊢
    omega

private theorem encodedRows_part_length {X A : Type} (ea : X → List A) (xs : List X) (a : X)
    (h : a∈xs) : (ea a).length≤(encodedRows ea xs).length := by
  induction xs with
  | nil => simp at h
  | cons b xs ih =>
    simp only [encodedRows,List.flatMap_cons,List.length_append,List.length_map,List.length_cons]
    rcases List.mem_cons.mp h with rfl|hs
    · omega
    · have h₁ := ih hs
      exact h₁.trans (Nat.le_add_left _ _)

/-- Apply a polynomial-time routine to each input record. The time bound charges
every call and both directions of the record transfer. -/
noncomputable def machineMapRows_polytime {X Y A B : Type} [Fintype A] [Fintype B]
    {ea : X → List A} {eb : Y → List B} {f : X → Y}
    (F : TM2ComputableInPolyTime ea eb f) (blank : A) :
    TM2ComputableInPolyTime (encodedRows ea) (encodedRows eb) (List.map f) := by
  let M := F.tm
  let enc := F.inputAlphabet.invFun
  let dec := F.outputAlphabet.toFun
  let K := rowMachine M enc dec blank
  let size := Polynomial.X+Polynomial.C (machinePushBound M)*F.time
  let time := Polynomial.X*(F.time+2*Polynomial.X+2*size+10)+3
  refine {tm:=K,inputAlphabet:=Equiv.refl _,outputAlphabet:=Equiv.refl _,time:=time,outputsFun:=?_}
  intro xs
  let inp := encodedRows ea xs
  let out := encodedRows eb (xs.map f)
  let L := inp.length
  let W := size.eval L
  have ha (a : X) (hm : a∈xs) : (ea a).length≤L := encodedRows_part_length ea xs a hm
  have hb (a : X) (hm : a∈xs) : (eb (f a)).length≤W :=
    (machineOutputLength_polytime F a).trans (polynomialNat_eval_mono size (ha a hm))
  have h := rowAll F blank xs [] L W ha hb
  have hi : initList K inp=rowAt M enc dec blank .start {input:=inp} := by
    refine congrArg (fun S : ∀ k, List (machineStageAlphabet M.Γ (rowAlphabet A B) k) =>
      ({l:=some (.inr .start),var:=(M.initialState,none,none),stk:=S} : K.Cfg)) ?_
    funext k
    rcases k with k|k
    · exact machineInitList_off (M := K) inp
        (show (Sum.inl k : M.K ⊕ RowStack) ≠ .inr .input from by intro e; cases e)
    · cases k <;> rfl
  have ho : haltList K out=rowCfg M enc dec blank none {output:=out} := by
    refine congrArg (fun S : ∀ k, List (machineStageAlphabet M.Γ (rowAlphabet A B) k) =>
      ({l:=none,var:=(M.initialState,none,none),stk:=S} : K.Cfg)) ?_
    funext k
    rcases k with k|k
    · exact machineHaltList_off (M := K) out
        (show (Sum.inl k : M.K ⊕ RowStack) ≠ .inr .output from by intro e; cases e)
    · cases k <;> rfl
  change TM2OutputsInTime K (inp.map id) (some (out.map id)) (time.eval L)
  simp only [List.map_id_fun,id,TM2OutputsInTime,time,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_ofNat,hi]
  change EvalsToInTime K.step _ (some (haltList K out)) _
  rw [ho]
  refine ⟨h.toEvalsTo,h.steps_le_m.trans ?_⟩
  let per := F.time.eval L+2*L+2*W+10
  change xs.length*per+0+3≤L*per+3
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (encodedRows_count ea xs)) _

end QMA1D

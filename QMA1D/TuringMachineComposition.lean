import QMA1D.TuringMachineStage
import QMA1D.TuringMachineBounds
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Composition of finite-control Turing machines with a verified stack handoff. -/

namespace QMA1D

open Turing StateTransition

section Sequence

variable (A B : FinTM2)

private abbrev SequenceBanks := A.K ⊕ (B.K ⊕ Unit)
private abbrev SequenceLabels := A.Λ ⊕ (B.Λ ⊕ Bool)
private abbrev SequenceState := A.σ × (B.σ × Option (B.Γ B.k₀))

private abbrev sequenceMiddle (k : B.K ⊕ Unit) : Type :=
  match k with
  | .inl k => B.Γ k
  | .inr _ => B.Γ B.k₀

private abbrev sequenceAlphabet :=
  machineStageAlphabet A.Γ (sequenceMiddle B)

private abbrev SequenceStmt := TM2.Stmt (sequenceAlphabet A B) (SequenceLabels A B) (SequenceState A B)

private def sequenceJump (l : B.Λ) : SequenceLabels A B := .inr (.inl l)
private def sequenceTransfer (outward : Bool) : SequenceLabels A B := .inr (.inr outward)

private def sequenceRight : B.Stmt → SequenceStmt A B
  | .push k f q => .push (.inr (.inl k)) (fun s => f s.2.1) (sequenceRight q)
  | .peek k f q => .peek (.inr (.inl k)) (fun s v => (s.1,(f s.2.1 v,s.2.2))) (sequenceRight q)
  | .pop k f q => .pop (.inr (.inl k)) (fun s v => (s.1,(f s.2.1 v,s.2.2))) (sequenceRight q)
  | .load f q => .load (fun s => (s.1,(f s.2.1,s.2.2))) (sequenceRight q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (sequenceRight q₁) (sequenceRight q₂)
  | .goto f => .goto (fun s => sequenceJump A B (f s.2.1))
  | .halt => .halt

private def sequenceStacks (x : ∀ k, List (A.Γ k)) (y : ∀ k, List (B.Γ k))
    (mid : List (B.Γ B.k₀)) : ∀ k, List (sequenceAlphabet A B k) :=
  machineStageStacks x (fun k => match k with
    | .inl j => y j
    | .inr _ => mid)

private def sequenceRightCfg (x : ∀ k, List (A.Γ k)) (s : A.σ)
    (mid : List (B.Γ B.k₀)) (token : Option (B.Γ B.k₀)) (c : B.Cfg) :
    TM2.Cfg (sequenceAlphabet A B) (SequenceLabels A B) (SequenceState A B) where
  l := c.l.map (sequenceJump A B)
  var := (s,c.var,token)
  stk := sequenceStacks A B x c.stk mid

private theorem update_sequenceStacks_right (x : ∀ k, List (A.Γ k)) (y : ∀ k, List (B.Γ k))
    (mid : List (B.Γ B.k₀)) (k : B.K) (xs : List (B.Γ k)) :
    Function.update (sequenceStacks A B x y mid) (.inr (.inl k)) xs =
      sequenceStacks A B x (Function.update y k xs) mid := by
  funext i
  rcases i with i|i
  · exact Function.update_of_ne (show (Sum.inl i : SequenceBanks A B) ≠ .inr (.inl k) from by intro e; cases e) xs _
  · rcases i with i|i
    · by_cases h : i=k
      · subst i; simp only [Function.update_self,sequenceStacks,machineStageStacks]
      · rw [Function.update_of_ne (fun he => h (Sum.inl.inj (Sum.inr.inj he)))]
        exact (Function.update_of_ne h xs y).symm
    · exact Function.update_of_ne
        (show (Sum.inr (.inr i) : SequenceBanks A B) ≠ .inr (.inl k) from by intro e; cases e) xs _

private theorem sequenceRight_stepAux (q : B.Stmt) (t : B.σ) (s : A.σ)
    (x : ∀ k, List (A.Γ k)) (y : ∀ k, List (B.Γ k)) (mid : List (B.Γ B.k₀))
    (token : Option (B.Γ B.k₀)) :
    TM2.stepAux (sequenceRight A B q) (s,t,token) (sequenceStacks A B x y mid) =
      sequenceRightCfg A B x s mid token (TM2.stepAux q t y) := by
  induction q generalizing t y with
  | push k f q ih =>
    simp only [sequenceRight,TM2.stepAux]
    rw [update_sequenceStacks_right]
    exact ih _ _
  | pop k f q ih =>
    simp only [sequenceRight,TM2.stepAux]
    rw [update_sequenceStacks_right]
    exact ih _ _
  | peek k f q ih => exact ih _ _
  | load f q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    cases h : f t
    · simpa only [sequenceRight,Prod.fst,Prod.snd,TM2.stepAux,h,Bool.cond_false] using ih₂ t y
    · simpa only [sequenceRight,Prod.fst,Prod.snd,TM2.stepAux,h,Bool.cond_true] using ih₁ t y
  | goto f => rfl
  | halt => rfl

variable (bridge : A.Γ A.k₁ → B.Γ B.k₀)

private def sequenceMove (blank : B.Γ B.k₀) (outward : Bool) : SequenceStmt A B :=
  let finish (label : SequenceLabels A B) : SequenceStmt A B :=
    .load (fun s => (s.1,s.2.1,none)) (.goto (fun _ => label))
  match outward with
  | false =>
    .pop (.inl A.k₁) (fun s a => (s.1,s.2.1,a.map bridge)) <|
      .branch (fun s => s.2.2.isSome)
        (.push (.inr (.inr ())) (fun s => s.2.2.getD blank)
          (finish (sequenceTransfer A B false))) (finish (sequenceTransfer A B true))
  | true =>
    .pop (.inr (.inr ())) (fun s a => (s.1,s.2.1,a)) <|
      .branch (fun s => s.2.2.isSome)
        (.push (.inr (.inl B.k₀)) (fun s => s.2.2.getD blank)
          (finish (sequenceTransfer A B true))) (finish (sequenceJump A B B.main))


private def sequenceMachine (blank : B.Γ B.k₀) : FinTM2 where
  K := SequenceBanks A B
  k₀ := .inl A.k₀
  k₁ := .inr (.inl B.k₁)
  Γ := sequenceAlphabet A B
  Λ := SequenceLabels A B
  main := .inl A.main
  σ := SequenceState A B
  initialState := (A.initialState,B.initialState,none)
  kFin := by letI := A.kFin; letI := B.kFin; infer_instance
  ΛFin := by letI := A.ΛFin; letI := B.ΛFin; infer_instance
  σFin := by letI := A.σFin; letI := B.σFin; letI := B.Γk₀Fin; infer_instance
  Γk₀Fin := A.Γk₀Fin
  m
    | .inl l => machineStageStatement Sum.inl (sequenceTransfer A B false) (A.m l)
    | .inr (.inl l) => sequenceRight A B (B.m l)
    | .inr (.inr outward) => sequenceMove A B bridge blank outward

variable (blank : B.Γ B.k₀)

private abbrev SequenceCfg := (sequenceMachine A B bridge blank).Cfg

private def sequenceBetween (outward : Bool) (x : List (A.Γ A.k₁)) (y mid : List (B.Γ B.k₀)) :
    SequenceCfg A B bridge blank where
  l := some (sequenceTransfer A B outward)
  var := (sequenceMachine A B bridge blank).initialState
  stk := sequenceStacks A B (haltList A x).stk (initList B y).stk mid

private theorem sequenceRight_step (a b : B.Cfg) (h : B.step a=some b) :
    (sequenceMachine A B bridge blank).step (sequenceRightCfg A B (fun _ => []) A.initialState [] none a) =
      some (sequenceRightCfg A B (fun _ => []) A.initialState [] none b) := by
  obtain ⟨l,s,T⟩ := a
  cases l with
  | none => cases h
  | some l =>
    change some (TM2.stepAux (B.m l) s T)=some b at h
    cases h
    change some (TM2.stepAux (sequenceRight A B (B.m l)) (A.initialState,s,none)
      (sequenceStacks A B (fun _ => []) T []))=_
    exact congrArg some (sequenceRight_stepAux A B (B.m l) s A.initialState (fun _ => []) T [] none)

theorem machineHaltList_at {M : FinTM2} (xs : List (M.Γ M.k₁)) :
    (haltList M xs).stk M.k₁=xs := by
  unfold haltList
  dsimp only
  split
  · rfl
  · rename_i h
    exact (h rfl).elim

theorem machineHaltList_off {M : FinTM2} (xs : List (M.Γ M.k₁)) {k : M.K} (h : k≠M.k₁) :
    (haltList M xs).stk k=[] := by
  unfold haltList
  dsimp only
  split
  · contradiction
  · rfl

theorem machineInitList_at {M : FinTM2} (xs : List (M.Γ M.k₀)) :
    (initList M xs).stk M.k₀=xs := by
  unfold initList
  dsimp only
  split
  · rfl
  · rename_i h
    exact (h rfl).elim

theorem machineInitList_off {M : FinTM2} (xs : List (M.Γ M.k₀)) {k : M.K} (h : k≠M.k₀) :
    (initList M xs).stk k=[] := by
  unfold initList
  dsimp only
  split
  · contradiction
  · rfl

theorem machineHaltList_empty {M : FinTM2} : (haltList M []).stk=(fun _ => []) := by
  funext k
  by_cases h : k=M.k₁
  · subst k
    exact machineHaltList_at []
  · exact machineHaltList_off [] h

theorem machineInitList_empty {M : FinTM2} : (initList M []).stk=(fun _ => []) := by
  funext k
  by_cases h : k=M.k₀
  · subst k
    exact machineInitList_at []
  · exact machineInitList_off [] h

private theorem sequenceMoveForward_cons (a : A.Γ A.k₁) (xs : List (A.Γ A.k₁)) (mid : List (B.Γ B.k₀)) :
    (sequenceMachine A B bridge blank).step (sequenceBetween A B bridge blank false (a::xs) [] mid) =
      some (sequenceBetween A B bridge blank false xs [] (bridge a::mid)) := by
  change some (TM2.stepAux (sequenceMove A B bridge blank false) _ _) = _
  unfold sequenceMove
  simp only [sequenceBetween,TM2.stepAux,sequenceStacks,machineStageStacks,machineHaltList_at,
    List.head?,Option.map_some,Option.isSome,Bool.cond_true,Option.getD,List.tail]
  refine congrArg (fun S : ∀ k, List (sequenceAlphabet A B k) => some
    ({l:=some (sequenceTransfer A B false),var:=(sequenceMachine A B bridge blank).initialState,
      stk:=S} : SequenceCfg A B bridge blank)) ?_
  funext k
  rcases k with k|k
  · by_cases hk : k=A.k₁
    · subst k
      rw [Function.update_of_ne (by intro h; cases h),Function.update_self]
      exact (machineHaltList_at (M := A) xs).symm
    · rw [Function.update_of_ne (by intro h; cases h),Function.update_of_ne (fun h => hk (Sum.inl.inj h))]
      simp only [machineStageStacks,machineHaltList_off _ hk]
  · rcases k with k|k
    · rw [Function.update_of_ne (by intro h; cases h),Function.update_of_ne (by intro h; cases h)]
      rfl
    · cases k
      rw [Function.update_self,Function.update_of_ne (by intro h; cases h)]
      rfl

private theorem sequenceMoveForward_nil (mid : List (B.Γ B.k₀)) :
    (sequenceMachine A B bridge blank).step (sequenceBetween A B bridge blank false [] [] mid) =
      some (sequenceBetween A B bridge blank true [] [] mid) := by
  change some (TM2.stepAux (sequenceMove A B bridge blank false) _ _) = _
  unfold sequenceMove
  simp only [sequenceBetween,TM2.stepAux,sequenceStacks,machineStageStacks,machineHaltList_at,
    List.head?,Option.map_none,Option.isSome,Bool.cond_false,List.tail]
  refine congrArg (fun S : ∀ k, List (sequenceAlphabet A B k) => some
    ({l:=some (sequenceTransfer A B true),var:=(sequenceMachine A B bridge blank).initialState,
      stk:=S} : SequenceCfg A B bridge blank)) ?_
  funext k
  rcases k with k|k
  · by_cases hk : k=A.k₁
    · subst k
      rw [Function.update_self]
      exact (machineHaltList_at (M := A) []).symm
    · rw [Function.update_of_ne (fun h => hk (Sum.inl.inj h))]
  · rw [Function.update_of_ne (by intro h; cases h)]

private theorem sequenceMoveBackward_cons (a : B.Γ B.k₀) (xs ys : List (B.Γ B.k₀)) :
    (sequenceMachine A B bridge blank).step (sequenceBetween A B bridge blank true [] ys (a::xs)) =
      some (sequenceBetween A B bridge blank true [] (a::ys) xs) := by
  change some (TM2.stepAux (sequenceMove A B bridge blank true) _ _) = _
  unfold sequenceMove
  simp only [sequenceBetween,TM2.stepAux,sequenceStacks,machineStageStacks,
    List.head?,Option.isSome,Bool.cond_true,Option.getD,List.tail,machineInitList_at]
  refine congrArg (fun S : ∀ k, List (sequenceAlphabet A B k) => some
    ({l:=some (sequenceTransfer A B true),var:=(sequenceMachine A B bridge blank).initialState,
      stk:=S} : SequenceCfg A B bridge blank)) ?_
  funext k
  rcases k with k|k
  · rw [Function.update_of_ne (by intro h; cases h),Function.update_of_ne (by intro h; cases h)]
    rfl
  · rcases k with k|k
    · by_cases hk : k=B.k₀
      · subst k
        rw [Function.update_self,Function.update_of_ne (by intro h; cases h)]
        change a::(initList B ys).stk B.k₀=(initList B (a::ys)).stk B.k₀
        rw [machineInitList_at,machineInitList_at]
      · rw [Function.update_of_ne (fun h => hk (Sum.inl.inj (Sum.inr.inj h))),
            Function.update_of_ne (by intro h; cases h)]
        simp only [machineStageStacks,machineInitList_off _ hk]
    · cases k
      rw [Function.update_of_ne (by intro h; cases h),Function.update_self]
      rfl

private theorem sequenceMoveBackward_nil (ys : List (B.Γ B.k₀)) :
    (sequenceMachine A B bridge blank).step (sequenceBetween A B bridge blank true [] ys []) =
      some (sequenceRightCfg A B (fun _ => []) A.initialState [] none (initList B ys)) := by
  change some (TM2.stepAux (sequenceMove A B bridge blank true) _ _) = _
  unfold sequenceMove
  simp only [sequenceBetween,TM2.stepAux,sequenceStacks,machineStageStacks,
    List.head?,Option.isSome,Bool.cond_false,List.tail]
  refine congrArg (fun S : ∀ k, List (sequenceAlphabet A B k) => some
    ({l:=some (sequenceJump A B B.main),var:=(sequenceMachine A B bridge blank).initialState,
      stk:=S} : SequenceCfg A B bridge blank)) ?_
  funext k
  rcases k with k|k
  · rw [Function.update_of_ne (by intro h; cases h)]
    exact congrFun (machineHaltList_empty (M := A)) k
  · rcases k with k|k
    · rw [Function.update_of_ne (by intro h; cases h)]
      rfl
    · cases k
      rw [Function.update_self]
      rfl

private def sequenceOne {a b : SequenceCfg A B bridge blank}
    (h : (sequenceMachine A B bridge blank).step a=some b) :
    EvalsToInTime (sequenceMachine A B bridge blank).step a (some b) 1 :=
  ⟨⟨1,by change (sequenceMachine A B bridge blank).step a=some b; exact h⟩,le_rfl⟩

private def sequenceForward (xs : List (A.Γ A.k₁)) (mid : List (B.Γ B.k₀)) :
    EvalsToInTime (sequenceMachine A B bridge blank).step (sequenceBetween A B bridge blank false xs [] mid)
      (some (sequenceBetween A B bridge blank true [] [] ((xs.map bridge).reverse++mid))) (xs.length+1) := by
  induction xs generalizing mid with
  | nil => exact sequenceOne A B bridge blank (sequenceMoveForward_nil A B bridge blank mid)
  | cons a xs ih =>
    have h := EvalsToInTime.trans _ _ _ _ _ _
      (sequenceOne A B bridge blank (sequenceMoveForward_cons A B bridge blank a xs mid)) (ih (bridge a::mid))
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons] using h

private def sequenceBackward (xs ys : List (B.Γ B.k₀)) :
    EvalsToInTime (sequenceMachine A B bridge blank).step (sequenceBetween A B bridge blank true [] ys xs)
      (some (sequenceRightCfg A B (fun _ => []) A.initialState [] none (initList B (xs.reverse++ys)))) (xs.length+1) := by
  induction xs generalizing ys with
  | nil => exact sequenceOne A B bridge blank (sequenceMoveBackward_nil A B bridge blank ys)
  | cons a xs ih =>
    have h := EvalsToInTime.trans _ _ _ _ _ _
      (sequenceOne A B bridge blank (sequenceMoveBackward_cons A B bridge blank a xs ys)) (ih (a::ys))
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons] using h


private theorem sequenceInit_eq (xs : List (A.Γ A.k₀)) :
    initList (sequenceMachine A B bridge blank) xs =
      machineStageCfg Sum.inl (sequenceTransfer A B false) (B.initialState,none)
        (fun _ => []) (initList A xs) := by
  refine congrArg (fun S : ∀ k, List (sequenceAlphabet A B k) =>
    ({l:=some (.inl A.main),var:=(sequenceMachine A B bridge blank).initialState,stk:=S} :
      SequenceCfg A B bridge blank)) ?_
  funext k
  rcases k with k|k
  · by_cases hk : k=A.k₀
    · subst k
      exact (machineInitList_at (M := sequenceMachine A B bridge blank) xs).trans (machineInitList_at (M := A) xs).symm
    · exact (machineInitList_off (M := sequenceMachine A B bridge blank) xs (fun h => hk (Sum.inl.inj h))).trans
        (machineInitList_off (M := A) xs hk).symm
  · exact machineInitList_off (M := sequenceMachine A B bridge blank) xs
      (show (Sum.inr k : SequenceBanks A B) ≠ .inl A.k₀ from by intro h; cases h)

private theorem sequenceHalt_eq (ys : List (B.Γ B.k₁)) :
    haltList (sequenceMachine A B bridge blank) ys =
      sequenceRightCfg A B (fun _ => []) A.initialState [] none (haltList B ys) := by
  refine congrArg (fun S : ∀ k, List (sequenceAlphabet A B k) =>
    ({l:=none,var:=(sequenceMachine A B bridge blank).initialState,stk:=S} :
      SequenceCfg A B bridge blank)) ?_
  funext k
  rcases k with k|k
  · exact machineHaltList_off (M := sequenceMachine A B bridge blank) ys
      (show (Sum.inl k : SequenceBanks A B) ≠ .inr (.inl B.k₁) from by intro h; cases h)
  · rcases k with k|k
    · by_cases hk : k=B.k₁
      · subst k
        exact (machineHaltList_at (M := sequenceMachine A B bridge blank) ys).trans (machineHaltList_at (M := B) ys).symm
      · exact (machineHaltList_off (M := sequenceMachine A B bridge blank) ys (fun h => hk (Sum.inl.inj (Sum.inr.inj h)))).trans
          (machineHaltList_off (M := B) ys hk).symm
    · exact machineHaltList_off (M := sequenceMachine A B bridge blank) ys
        (show (Sum.inr (.inr k) : SequenceBanks A B) ≠ .inr (.inl B.k₁) from by intro h; cases h)

private def sequence_runs (x : List (A.Γ A.k₀)) (mid : List (A.Γ A.k₁)) (y : List (B.Γ B.k₁))
    (p q : ℕ) (u : TM2OutputsInTime A x (some mid) p)
    (v : TM2OutputsInTime B (mid.map bridge) (some y) q) :
    TM2OutputsInTime (sequenceMachine A B bridge blank) x (some y) (q+(mid.length+1+(mid.length+1+p))) := by
  let M := sequenceMachine A B bridge blank
  have h₁ := machineStage_runs Sum.inl (sequenceTransfer A B false) A.m M.m
    (fun _ => rfl) (B.initialState,none) (fun _ => []) (initList A x) (haltList A mid) p u
  have hm : machineStageCfg Sum.inl (sequenceTransfer A B false) (B.initialState,none)
      (fun _ => []) (haltList A mid)=sequenceBetween A B bridge blank false mid [] [] := by
    refine congrArg (fun S : ∀ k, List (sequenceAlphabet A B k) =>
      ({l:=some (sequenceTransfer A B false),var:=M.initialState,stk:=S} : M.Cfg)) ?_
    funext k
    rcases k with k|k
    · rfl
    · rcases k with k|k
      · exact (congrFun (machineInitList_empty (M := B)) k).symm
      · rfl
  rw [← sequenceInit_eq A B bridge blank x,hm] at h₁
  have h₂ := sequenceForward A B bridge blank mid []
  have h₃ := sequenceBackward A B bridge blank (mid.map bridge).reverse []
  simp only [List.append_nil] at h₂
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse,List.length_map] at h₃
  have h₄ := machineTrace_runs B.step M.step
    (sequenceRightCfg A B (fun _ => []) A.initialState [] none)
    (sequenceRight_step A B bridge blank) (initList B (mid.map bridge)) (haltList B y) q v
  rw [← sequenceHalt_eq A B bridge blank y] at h₄
  exact EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _
    (EvalsToInTime.trans _ _ _ _ _ _ h₁ h₂) h₃) h₄

end Sequence

theorem polynomialNat_eval_mono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y hxy
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using Nat.add_le_add hp hq
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hxy _)

/-- Sequential composition of polynomial-time machines, including the cost of
transferring and translating the intermediate word. The default letter is used
only in statement branches where it is never written to a stack. -/
noncomputable def machineComposition_polytime {α β γ A B C : Type}
    {ea : α → List A} {eb : β → List B} {ec : γ → List C} {f : α → β} {g : β → γ}
    (F : TM2ComputableInPolyTime ea eb f) (G : TM2ComputableInPolyTime eb ec g) (blank : B) :
    TM2ComputableInPolyTime ea ec (g ∘ f) := by
  let bridge (a : F.tm.Γ F.tm.k₁) := G.inputAlphabet.symm (F.outputAlphabet a)
  let d := G.inputAlphabet.symm blank
  let size := Polynomial.X+Polynomial.C (machinePushBound F.tm)*F.time
  refine {
    tm:=sequenceMachine F.tm G.tm bridge d
    inputAlphabet:=F.inputAlphabet
    outputAlphabet:=G.outputAlphabet
    time:=G.time.comp size+2*(size+1)+F.time
    outputsFun:=?_}
  intro a
  let xm := (eb (f a)).map F.outputAlphabet.invFun
  have hmid : xm.map bridge=(eb (f a)).map G.inputAlphabet.invFun := by
    simp only [xm,List.map_map,Function.comp_def,bridge,Equiv.invFun_as_coe,Equiv.apply_symm_apply]
  have hv := G.outputsFun (f a)
  rw [← hmid] at hv
  have hs := sequence_runs F.tm G.tm bridge d _ xm _ _ _ (F.outputsFun a) hv
  refine ⟨hs.toEvalsTo,hs.steps_le_m.trans ?_⟩
  have hl : xm.length≤size.eval (ea a).length := by
    simpa only [xm,List.length_map] using machineOutputLength_polytime F a
  have hg : G.time.eval (eb (f a)).length≤G.time.eval (size.eval (ea a).length) :=
    polynomialNat_eval_mono G.time (by simpa only [xm,List.length_map] using hl)
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_comp,Polynomial.eval_ofNat,Polynomial.eval_one]
  omega

end QMA1D

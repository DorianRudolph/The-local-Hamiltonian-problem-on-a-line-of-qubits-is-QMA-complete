import Mathlib.Computability.TuringMachine.Computable

/-! A finite-control subroutine keeps its caller's stacks and state intact.
The local halt instruction transfers control to a caller-supplied label. -/

namespace QMA1D

open Turing StateTransition

section Stage

variable {K J L M S T : Type} [DecidableEq K] [DecidableEq J]
variable {Γ : K → Type} {Δ : J → Type}

abbrev machineStageAlphabet (Γ : K → Type) (Δ : J → Type) : K ⊕ J → Type
  | .inl k => Γ k
  | .inr j => Δ j

variable (jump : L → M) (exit : M)

/-- Relocate a statement into the left stack bank. The right state and bank are
preserved on every step, including the step that returns to the caller. -/
def machineStageStatement :
    TM2.Stmt Γ L S → TM2.Stmt (machineStageAlphabet Γ Δ) M (S × T)
  | .push k f q => .push (.inl k) (fun s => f s.1) (machineStageStatement q)
  | .peek k f q => .peek (.inl k) (fun s a => (f s.1 a,s.2)) (machineStageStatement q)
  | .pop k f q => .pop (.inl k) (fun s a => (f s.1 a,s.2)) (machineStageStatement q)
  | .load f q => .load (fun s => (f s.1,s.2)) (machineStageStatement q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (machineStageStatement q₁) (machineStageStatement q₂)
  | .goto f => .goto (fun s => jump (f s.1))
  | .halt => .goto (fun _ => exit)

def machineStageStacks (localStack : ∀ k, List (Γ k)) (callerStack : ∀ j, List (Δ j)) :
    ∀ k, List (machineStageAlphabet Γ Δ k)
  | .inl k => localStack k
  | .inr j => callerStack j

def machineStageCfg (callerState : T) (callerStack : ∀ j, List (Δ j)) (c : TM2.Cfg Γ L S) :
    TM2.Cfg (machineStageAlphabet Γ Δ) M (S × T) where
  l := some ((c.l.map jump).getD exit)
  var := (c.var,callerState)
  stk := machineStageStacks c.stk callerStack

private theorem update_machineStageStacks (A : ∀ k, List (Γ k)) (B : ∀ j, List (Δ j))
    (k : K) (xs : List (Γ k)) :
    Function.update (machineStageStacks A B) (.inl k) xs =
      machineStageStacks (Function.update A k xs) B := by
  funext i
  cases i with
  | inl i =>
    by_cases h : i=k
    · subst i; simp only [Function.update_self,machineStageStacks]
    · rw [Function.update_of_ne (fun he => h (Sum.inl.inj he))]
      exact (Function.update_of_ne h xs A).symm
  | inr i =>
    exact Function.update_of_ne (show (Sum.inr i : K ⊕ J) ≠ Sum.inl k from by intro h; cases h) xs _

theorem machineStageStatement_step (q : TM2.Stmt Γ L S) (s : S) (t : T)
    (A : ∀ k, List (Γ k)) (B : ∀ j, List (Δ j)) :
    TM2.stepAux (machineStageStatement jump exit q) (s,t) (machineStageStacks A B) =
      machineStageCfg jump exit t B (TM2.stepAux q s A) := by
  induction q generalizing s A with
  | push k f q ih =>
    simp only [machineStageStatement,TM2.stepAux]
    rw [update_machineStageStacks]
    exact ih _ _
  | peek k f q ih =>
    simp only [machineStageStatement,TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [machineStageStatement,TM2.stepAux]
    rw [update_machineStageStacks]
    exact ih _ _
  | load f q ih =>
    simp only [machineStageStatement,TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    cases h : f s
    · simpa only [machineStageStatement,Prod.fst,TM2.stepAux,h,Bool.cond_false] using ih₂ s A
    · simpa only [machineStageStatement,Prod.fst,TM2.stepAux,h,Bool.cond_true] using ih₁ s A
  | goto f => rfl
  | halt => rfl

theorem machineStage_step (program : L → TM2.Stmt Γ L S)
    (linked : M → TM2.Stmt (machineStageAlphabet Γ Δ) M (S × T))
    (link : ∀ l, linked (jump l) = machineStageStatement jump exit (program l))
    (t : T) (B : ∀ j, List (Δ j)) (a b : TM2.Cfg Γ L S)
    (h : TM2.step program a = some b) :
    TM2.step linked (machineStageCfg jump exit t B a) =
      some (machineStageCfg jump exit t B b) := by
  obtain ⟨l,s,A⟩ := a
  cases l with
  | none => cases h
  | some l =>
    simp only [TM2.step,Option.some.injEq] at h
    subst b
    change some (TM2.stepAux (linked (jump l)) (s,t) (machineStageStacks A B)) = _
    rw [link,machineStageStatement_step]

end Stage

/-- A map preserving each successful transition transports whole timed traces. -/
def machineTrace_runs {A B : Type} (f : A → Option A) (g : B → Option B) (embed : A → B)
    (step : ∀ a b, f a=some b → g (embed a)=some (embed b))
    (a b : A) (n : ℕ) (h : EvalsToInTime f a (some b) n) :
    EvalsToInTime g (embed a) (some (embed b)) n :=
  ⟨⟨h.steps, by
    have trace : ∀ (i : ℕ) (u v : A),
        (flip bind f)^[i] (some u)=some v →
        (flip bind g)^[i] (some (embed u))=some (embed v) := by
      intro i
      induction i with
      | zero =>
        intro u v huv
        simp only [Function.iterate_zero,id,Option.some.injEq] at huv
        subst u
        rfl
      | succ i ih =>
        intro u v huv
        rw [Function.iterate_succ_apply] at huv ⊢
        change (flip bind f)^[i] (f u)=some v at huv
        change (flip bind g)^[i] (g (embed u))=_
        cases he : f u with
        | none =>
          simp only [he] at huv
          have hn : (flip bind f)^[i] none=none :=
            Function.iterate_fixed (f := flip bind f) (x := none) rfl i
          rw [hn] at huv
          cases huv
        | some z =>
          rw [step u z he]
          exact ih z v (he ▸ huv)
    exact trace h.steps a b h.evals_in_steps⟩,h.steps_le_m⟩

section Stage

variable {K J L M S T : Type} [DecidableEq K] [DecidableEq J]
variable {Γ : K → Type} {Δ : J → Type}
variable (jump : L → M) (exit : M)

/-- Every successful local trace runs for the same number of steps after linking.
The return label is reached with the subroutine's output and the original caller
state. -/
def machineStage_runs (program : L → TM2.Stmt Γ L S)
    (linked : M → TM2.Stmt (machineStageAlphabet Γ Δ) M (S × T))
    (link : ∀ l, linked (jump l) = machineStageStatement jump exit (program l))
    (t : T) (B : ∀ j, List (Δ j)) (a b : TM2.Cfg Γ L S) (n : ℕ)
    (h : EvalsToInTime (TM2.step program) a (some b) n) :
    EvalsToInTime (TM2.step linked) (machineStageCfg jump exit t B a)
      (some (machineStageCfg jump exit t B b)) n :=
  machineTrace_runs _ _ _ (machineStage_step jump exit program linked link t B) a b n h

end Stage

end QMA1D

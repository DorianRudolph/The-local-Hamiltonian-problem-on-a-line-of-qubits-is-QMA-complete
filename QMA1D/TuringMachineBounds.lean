import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A finite-control program can add only a bounded number of symbols in one step.
This bounds the size of intermediate words when linking polynomial-time routines. -/

namespace QMA1D

open Turing StateTransition

private def statementPushBound {K L S : Type} {Γ : K → Type} : TM2.Stmt Γ L S → ℕ
  | .push _ _ q => statementPushBound q+1
  | .peek _ _ q => statementPushBound q
  | .pop _ _ q => statementPushBound q
  | .load _ q => statementPushBound q
  | .branch _ q₁ q₂ => max (statementPushBound q₁) (statementPushBound q₂)
  | .goto _ | .halt => 0

private theorem statement_stack_length {K L S : Type} [DecidableEq K] {Γ : K → Type}
    (q : TM2.Stmt Γ L S) (s : S) (A : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q s A).stk k).length ≤ (A k).length+statementPushBound q := by
  induction q generalizing s A with
  | push j f q ih =>
    simp only [TM2.stepAux,statementPushBound]
    refine (ih _ _).trans ?_
    have h : (Function.update A j (f s::A j) k).length≤(A k).length+1 := by
      by_cases he : k=j
      · subst j; simp only [Function.update_self,List.length_cons,le_refl]
      · rw [Function.update_of_ne he]
        exact Nat.le_succ _
    omega
  | peek j f q ih =>
    exact ih _ _
  | pop j f q ih =>
    simp only [TM2.stepAux,statementPushBound]
    refine (ih _ _).trans ?_
    have h : (Function.update A j (A j).tail k).length≤(A k).length := by
      by_cases he : k=j
      · subst j; rw [Function.update_self,List.length_tail]; exact Nat.sub_le ..
      · rw [Function.update_of_ne he]
    exact Nat.add_le_add_right h _
  | load f q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    cases h : f s
    · simpa only [TM2.stepAux,h,Bool.cond_false,statementPushBound] using
        (ih₂ s A).trans (Nat.add_le_add_left (le_max_right (statementPushBound q₁) _) _)
    · simpa only [TM2.stepAux,h,Bool.cond_true,statementPushBound] using
        (ih₁ s A).trans (Nat.add_le_add_left (le_max_left _ (statementPushBound q₂)) _)
  | goto f => exact le_rfl
  | halt => exact le_rfl

/-- A fixed machine's program gives a uniform bound on the number of symbols that
one transition can add to any stack. -/
def machinePushBound (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  ∑ l : tm.Λ, statementPushBound (tm.m l)

theorem machineStep_stack_length (tm : FinTM2) (a b : tm.Cfg) (h : tm.step a=some b) (k : tm.K) :
    (b.stk k).length≤(a.stk k).length+machinePushBound tm := by
  letI := tm.ΛFin
  obtain ⟨l,s,A⟩ := a
  cases l with
  | none => cases h
  | some l =>
    change some (TM2.stepAux (tm.m l) s A)=some b at h
    cases h
    apply (statement_stack_length (tm.m l) s A k).trans
    apply Nat.add_le_add_left
    exact Finset.single_le_sum (f := fun l => statementPushBound (tm.m l))
      (fun x _ => Nat.zero_le _) (Finset.mem_univ l)

theorem machineRuns_stack_length (tm : FinTM2) (a b : tm.Cfg) (n : ℕ)
    (h : EvalsToInTime tm.step a (some b) n) (k : tm.K) :
    (b.stk k).length≤(a.stk k).length+machinePushBound tm*n := by
  have trace : ∀ (i : ℕ) (u v : tm.Cfg),
      (flip bind tm.step)^[i] (some u)=some v →
      (v.stk k).length≤(u.stk k).length+machinePushBound tm*i := by
    intro i
    induction i with
    | zero =>
      intro u v huv
      simp only [Function.iterate_zero,id,Option.some.injEq] at huv
      subst v
      simp
    | succ i ih =>
      intro u v huv
      rw [Function.iterate_succ_apply] at huv
      change (flip bind tm.step)^[i] (tm.step u)=some v at huv
      cases he : tm.step u with
      | none =>
        have hn : (flip bind tm.step)^[i] none = none :=
          Function.iterate_fixed (f := flip bind tm.step) (x := none) rfl i
        rw [he,hn] at huv
        cases huv
      | some z =>
        rw [he] at huv
        have h₀ := machineStep_stack_length tm u z he k
        have h₁ := ih z v huv
        rw [Nat.mul_succ]
        omega
  exact (trace h.steps a b h.evals_in_steps).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ h.steps_le_m) _)

/-- The encoded output length of a polynomial-time routine is bounded by an
explicit polynomial determined by that routine and its time bound. -/
theorem machineOutputLength_polytime {α β A B : Type} {ea : α → List A} {eb : β → List B}
    {f : α → β} (F : TM2ComputableInPolyTime ea eb f) (x : α) :
    (eb (f x)).length≤
      (Polynomial.X+Polynomial.C (machinePushBound F.tm)*F.time).eval (ea x).length := by
  have h := machineRuns_stack_length F.tm _ _ _ (F.outputsFun x) F.tm.k₁
  have hs : ((initList F.tm ((ea x).map F.inputAlphabet.invFun)).stk F.tm.k₁).length≤(ea x).length := by
    generalize F.tm.k₁ = k
    unfold initList
    dsimp only
    split
    · rename_i he
      subst k
      exact (List.length_map _).le
    · simp
  have ht : ((haltList F.tm ((eb (f x)).map F.outputAlphabet.invFun)).stk F.tm.k₁).length=(eb (f x)).length := by
    unfold haltList
    dsimp only
    split
    · exact List.length_map _
    · rename_i hne
      exact (hne rfl).elim
  change ((haltList F.tm ((eb (f x)).map F.outputAlphabet.invFun)).stk F.tm.k₁).length≤_ at h
  rw [ht] at h
  simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C] using
    h.trans (Nat.add_le_add_right hs _)

end QMA1D

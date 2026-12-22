import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Set.Finite.Lattice

/-! A TM2 program can use only its input symbols and the finitely many
symbols written by its finite collection of push instructions. -/

namespace Turing

open StateTransition

namespace TM2

variable {K Λ σ : Type} {Γ : K → Type}

/-- Symbols that a statement can push, including those in either branch. -/
private abbrev writes : Stmt Γ Λ σ → (k : K) → Set (Γ k)
  | .push j f q, k => {a | ∃ (h : j = k) (s : σ), h ▸ f s = a} ∪ writes q k
  | .peek _ _ q, k | .pop _ _ q, k | .load _ q, k => writes q k
  | .branch _ p q, k => writes p k ∪ writes q k
  | .goto _, _ | .halt, _ => ∅

private theorem finite_writes [Finite σ] (q : Stmt Γ Λ σ) (k : K) : (writes q k).Finite := by
  induction q with
  | push j f q ih =>
    refine Set.Finite.union ?_ ih
    by_cases h : j = k
    · subst j
      apply (Set.finite_range f).subset
      rintro a ⟨_,s,hs⟩
      exact ⟨s,hs⟩
    · apply (Set.finite_empty (α := Γ k)).subset
      rintro a ⟨he,_,_⟩
      exact (h he).elim
  | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih
  | branch _ _ _ hp hq => exact hp.union hq
  | goto _ | halt => exact Set.finite_empty

private def restrictStmt (S : ∀ k, Set (Γ k)) (q : Stmt Γ Λ σ)
    (hq : ∀ k, writes q k ⊆ S k) : Stmt (fun k => S k) Λ σ :=
  match q with
  | .push k f q =>
    .push k (fun s => ⟨f s,hq k (Or.inl ⟨rfl,s,rfl⟩)⟩)
      (restrictStmt S q (fun k _ h => hq k (Or.inr h)))
  | .peek k f q => .peek k (fun s a => f s (a.map Subtype.val)) (restrictStmt S q hq)
  | .pop k f q => .pop k (fun s a => f s (a.map Subtype.val)) (restrictStmt S q hq)
  | .load f q => .load f (restrictStmt S q hq)
  | .branch f p q => .branch f (restrictStmt S p (fun k _ h => hq k (Or.inl h)))
      (restrictStmt S q (fun k _ h => hq k (Or.inr h)))
  | .goto f => .goto f
  | .halt => .halt

private def liftStacks {S : ∀ k, Set (Γ k)} (s : ∀ k, List (S k)) (k : K) : List (Γ k) :=
  (s k).map Subtype.val

private def liftCfg {S : ∀ k, Set (Γ k)} (c : Cfg (fun k => S k) Λ σ) : Cfg Γ Λ σ :=
  ⟨c.l,c.var,liftStacks c.stk⟩

private theorem liftCfg_inj {S : ∀ k, Set (Γ k)} : Function.Injective (liftCfg (S := S) (Λ := Λ) (σ := σ)) := by
  rintro ⟨l,v,x⟩ ⟨m,w,y⟩ h
  injection h with hl hv hs
  have he : x=y := funext fun k =>
    (List.map_inj_right Subtype.val_injective).mp (congrFun hs k)
  change l=m at hl
  change v=w at hv
  subst m
  subst w
  subst y
  rfl

private theorem liftStacks_update [DecidableEq K] {S : ∀ k, Set (Γ k)} (s : ∀ k, List (S k))
    (k : K) (l : List (S k)) :
    liftStacks (Function.update s k l) = Function.update (liftStacks s) k (l.map Subtype.val) := by
  funext j
  by_cases h : j = k
  · subst j
    simp [liftStacks]
  · simp [liftStacks,Function.update_of_ne h]

private theorem lift_stepAux [DecidableEq K] (S : ∀ k, Set (Γ k)) (q : Stmt Γ Λ σ)
    (hq : ∀ k, writes q k ⊆ S k) (v : σ) (s : ∀ k, List (S k)) :
    liftCfg (stepAux (restrictStmt S q hq) v s) = stepAux q v (liftStacks s) := by
  induction q generalizing v s with
  | push k f q ih =>
    rw (config := { transparency := .default }) [restrictStmt,stepAux,stepAux,ih,liftStacks_update]
    rfl
  | peek k f q ih =>
    rw [restrictStmt,stepAux,stepAux,ih]
    simp only [liftStacks,List.head?_map]
  | pop k f q ih =>
    rw [restrictStmt,stepAux,stepAux,ih,liftStacks_update]
    simp only [liftStacks,List.head?_map,← List.map_tail]
  | load f q ih =>
    rw [restrictStmt,stepAux,stepAux,ih]
  | branch f p q hp hq' =>
    cases h : f v
    · simp only [restrictStmt,stepAux,h,Bool.cond_false]
      exact hq' _ _ _
    · simp only [restrictStmt,stepAux,h,Bool.cond_true]
      exact hp _ _ _
  | goto _ | halt => rfl

private theorem lift_step [DecidableEq K] (S : ∀ k, Set (Γ k)) (M : Λ → Stmt Γ Λ σ)
    (hM : ∀ l k, writes (M l) k ⊆ S k) (c : Cfg (fun k => S k) Λ σ) :
    (step (fun l => restrictStmt S (M l) (hM l)) c).map liftCfg = step M (liftCfg c) := by
  obtain ⟨_|l,v,s⟩ := c
  · rfl
  · exact congrArg some (lift_stepAux S (M l) (hM l) v s)

end TM2

namespace TM2ComputableInPolyTime

open TM2

variable {α β I O : Type} {ea : α → List I} {eb : β → List O} {f : α → β} [Finite O]

attribute [local instance] FinTM2.kDecidableEq FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

variable (M : TM2ComputableInPolyTime ea eb f)

private def alphabet (k : M.tm.K) : Set (M.tm.Γ k) :=
  {a | k = M.tm.k₀ ∨ k = M.tm.k₁ ∨ ∃ l, a ∈ writes (M.tm.m l) k}

omit [Finite O] in
private theorem writes_subset (l : M.tm.Λ) (k : M.tm.K) : writes (M.tm.m l) k ⊆ alphabet M k :=
  fun _ h => Or.inr (Or.inr ⟨l,h⟩)

private theorem alphabet_finite (k : M.tm.K) : (alphabet M k).Finite := by
  let _ : Finite (M.tm.Γ M.tm.k₁) := Finite.of_injective M.outputAlphabet M.outputAlphabet.injective
  by_cases hi : k = M.tm.k₀
  · subst k
    exact Set.toFinite _
  by_cases ho : k = M.tm.k₁
  · subst k
    exact Set.toFinite _
  have he : alphabet M k = ⋃ l, writes (M.tm.m l) k := by
    ext a
    simp [alphabet,hi,ho]
  rw [he]
  exact Set.finite_iUnion fun l => finite_writes (M.tm.m l) k

private noncomputable def endpointEquiv (k : M.tm.K)
    (h : k = M.tm.k₀ ∨ k = M.tm.k₁) : alphabet M k ≃ M.tm.Γ k where
  toFun := Subtype.val
  invFun := fun a => ⟨a,h.imp_right Or.inl⟩
  left_inv := fun _ => Subtype.ext rfl
  right_inv := fun _ => rfl

private noncomputable abbrev finiteMachine : FinTM2 where
  K := M.tm.K
  k₀ := M.tm.k₀
  k₁ := M.tm.k₁
  Γ := fun k => alphabet M k
  Λ := M.tm.Λ
  main := M.tm.main
  σ := M.tm.σ
  initialState := M.tm.initialState
  Γk₀Fin := @Fintype.ofFinite _ (alphabet_finite M M.tm.k₀).to_subtype
  m := fun l => restrictStmt (alphabet M) (M.tm.m l) (writes_subset M l)

private theorem lift_init (xs : List (alphabet M M.tm.k₀)) :
    liftCfg (initList (finiteMachine M) xs) = initList M.tm (xs.map Subtype.val) := by
  simp only [liftCfg,initList,TM2.Cfg.mk.injEq,true_and]
  funext k
  by_cases h : k = M.tm.k₀
  · subst k
    simp [liftStacks]
  · simp [liftStacks,h]

private theorem lift_halt (xs : List (alphabet M M.tm.k₁)) :
    liftCfg (haltList (finiteMachine M) xs) = haltList M.tm (xs.map Subtype.val) := by
  simp only [liftCfg,haltList,TM2.Cfg.mk.injEq,true_and]
  funext k
  by_cases h : k = M.tm.k₁
  · subst k
    simp [liftStacks]
  · simp [liftStacks,h]

private theorem lift_iterate (c : Option (finiteMachine M).Cfg) (n : ℕ) :
    (((fun x : Option (finiteMachine M).Cfg => x.bind (finiteMachine M).step)^[n]) c).map liftCfg =
      ((fun x : Option M.tm.Cfg => x.bind M.tm.step)^[n]) (c.map liftCfg) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,ih]
    cases c with
    | none => rfl
    | some c => exact congrArg _ (lift_step (alphabet M) M.tm.m (writes_subset M) c)

/-- Replace all unused stack symbols and retain the original input, output,
and runtime certificate. -/
noncomputable def restrictAlphabet : TM2ComputableInPolyTime ea eb f := by
  let E := (endpointEquiv M M.tm.k₀ (Or.inl rfl)).trans M.inputAlphabet
  let F := (endpointEquiv M M.tm.k₁ (Or.inr rfl)).trans M.outputAlphabet
  refine ⟨⟨finiteMachine M,E,F⟩,M.time,?_⟩
  intro a
  let i := initList (finiteMachine M) ((ea a).map E.symm)
  let o := haltList (finiteMachine M) ((eb (f a)).map F.symm)
  have hi : liftCfg i = initList M.tm ((ea a).map M.inputAlphabet.symm) := by
    exact (lift_init M _).trans (by rw [List.map_map]; rfl)
  have ho : liftCfg o = haltList M.tm ((eb (f a)).map M.outputAlphabet.symm) := by
    exact (lift_halt M _).trans (by rw [List.map_map]; rfl)
  let h := M.outputsFun a
  refine ⟨⟨h.steps,?_⟩,h.steps_le_m⟩
  apply (Option.map_injective liftCfg_inj)
  change (((fun x : Option (finiteMachine M).Cfg => x.bind (finiteMachine M).step)^[h.steps]) (some i)).map liftCfg =
    (some o).map liftCfg
  exact (lift_iterate M (some i) h.steps).trans <|
    (congrArg _ (congrArg some hi)).trans <|
      h.evals_in_steps.trans (congrArg some ho.symm)

theorem restrictAlphabet_finite (k : (restrictAlphabet M).tm.K) :
    Finite ((restrictAlphabet M).tm.Γ k) := by
  change M.tm.K at k
  change Finite (alphabet M k)
  exact (alphabet_finite M k).to_subtype

end TM2ComputableInPolyTime

end Turing

import QMA1D.BinaryCanonicalMachine
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-! Pair the two words in a tagged stream. Parsing and pairing each use at
most one transition per input letter, up to fixed additive constants. -/

namespace QMA1D

open Turing StateTransition

def taggedLeft {α β : Type} : List (α ⊕ β) → List α :=
  List.filterMap (Sum.elim some (fun _ => none))

def taggedRight {α β : Type} : List (α ⊕ β) → List β :=
  List.filterMap (Sum.elim (fun _ => none) some)

def taggedZip {α β : Type} (xs : List (α ⊕ β)) : List (α × β) :=
  ((taggedLeft xs).reverse.zip (taggedRight xs).reverse).reverse

def zipWithDefaults {α β : Type} (a₀ : α) (b₀ : β) : List α → List β → List (α × β)
  | [], bs => bs.map (fun b => (a₀,b))
  | as, [] => as.map (fun a => (a,b₀))
  | a::as, b::bs => (a,b)::zipWithDefaults a₀ b₀ as bs

private theorem zipWithDefaults_nil_right {α β : Type} (a₀ : α) (b₀ : β) (xs : List α) :
    zipWithDefaults a₀ b₀ xs []=xs.map (fun x => (x,b₀)) := by cases xs <;> rfl

private def zipWords {α β : Type} (a₀ : α) (b₀ : β) (pad : Bool) (as : List α) (bs : List β) :
    List (α × β) :=
  if pad then zipWithDefaults a₀ b₀ as bs else as.zip bs

private def taggedZipMode {α β : Type} (a₀ : α) (b₀ : β) (pad : Bool) (xs : List (α ⊕ β)) :
    List (α × β) :=
  (zipWords a₀ b₀ pad (taggedLeft xs).reverse (taggedRight xs).reverse).reverse

private inductive ZipStack
  | input | left | right | output
  deriving DecidableEq

private instance : Fintype ZipStack :=
  ⟨{.input,.left,.right,.output},by intro k; cases k <;> decide⟩

private abbrev zipAlphabet (α β : Type) : ZipStack → Type
  | .input => α ⊕ β
  | .left => α
  | .right => β
  | .output => α × β

private abbrev ZipState (α β : Type) := Option (α ⊕ β) × (Option α × Option β)
private abbrev ZipStmt (α β : Type) := TM2.Stmt (zipAlphabet α β) Bool (ZipState α β)

section Zip

variable {α β : Type} [Fintype α] [Fintype β] (a₀ : α) (b₀ : β) (pad : Bool)

private def zipGoto (l : Bool) : ZipStmt α β :=
  .load (fun _ => (none,none,none)) (.goto (fun _ => l))

private def zipDataProgram : Bool → ZipStmt α β
  | false =>
    .pop .input (fun _ a => (a,none,none)) <|
      .branch (fun s => s.1.isSome)
        (.branch (fun s => (s.1.bind (Sum.elim some (fun _ => none))).isSome)
          (.push .left (fun s => (s.1.bind (Sum.elim some (fun _ => none))).getD a₀) (zipGoto false))
          (.push .right (fun s => (s.1.bind (Sum.elim (fun _ => none) some)).getD b₀) (zipGoto false)))
        (zipGoto true)
  | true =>
    .pop .left (fun _ a => (none,a,none)) <|
      .pop .right (fun s b => (none,s.2.1,b)) <|
        .branch (fun s => if pad then s.2.1.isSome || s.2.2.isSome else s.2.1.isSome && s.2.2.isSome)
          (.push .output (fun s => (s.2.1.getD a₀,s.2.2.getD b₀)) (zipGoto true))
          (.branch (fun s => s.2.1.isSome || s.2.2.isSome)
            (zipGoto true) (.load (fun _ => (none,none,none)) .halt))

private def zipMachine : FinTM2 where
  K := ZipStack
  k₀ := .input
  k₁ := .output
  Γ := zipAlphabet α β
  Λ := Bool
  main := false
  σ := ZipState α β
  initialState := (none,none,none)
  Γk₀Fin := inferInstanceAs (Fintype (α ⊕ β))
  m := zipDataProgram a₀ b₀ pad

private def zipCfg (l : Option Bool) (xs : List (α ⊕ β)) (as : List α) (bs : List β) (out : List (α × β)) :
    (zipMachine a₀ b₀ pad).Cfg where
  l := l
  var := (none,none,none)
  stk
    | .input => xs
    | .left => as
    | .right => bs
    | .output => out

private def zipOne {a b : (zipMachine a₀ b₀ pad).Cfg} (h : (zipMachine a₀ b₀ pad).step a=some b) :
    EvalsToInTime (zipMachine a₀ b₀ pad).step a (some b) 1 :=
  ⟨⟨1,by change (zipMachine a₀ b₀ pad).step a=some b; exact h⟩,le_rfl⟩

private def zipParse_runs (xs : List (α ⊕ β)) (as : List α) (bs : List β) :
    EvalsToInTime (zipMachine a₀ b₀ pad).step (zipCfg a₀ b₀ pad (some false) xs as bs [])
      (some (zipCfg a₀ b₀ pad (some true) [] ((taggedLeft xs).reverse++as) ((taggedRight xs).reverse++bs) []))
      (xs.length+1) := by
  induction xs generalizing as bs with
  | nil =>
    apply zipOne
    refine congrArg (fun S : ∀ k, List (zipAlphabet α β k) => some
      ({l:=some true,var:=(none,none,none),stk:=S} : TM2.Cfg (zipAlphabet α β) Bool (ZipState α β))) ?_
    funext k
    cases k <;> rfl
  | cons p xs ih =>
    cases p with
    | inl a =>
      have h : (zipMachine a₀ b₀ pad).step (zipCfg a₀ b₀ pad (some false) (.inl a::xs) as bs []) =
          some (zipCfg a₀ b₀ pad (some false) xs (a::as) bs []) := by
        refine congrArg (fun S : ∀ k, List (zipAlphabet α β k) => some
          ({l:=some false,var:=(none,none,none),stk:=S} : (zipMachine a₀ b₀ pad).Cfg)) ?_
        funext k
        cases k <;> rfl
      have he := EvalsToInTime.trans _ _ _ _ _ _ (zipOne a₀ b₀ pad h) (ih (a::as) bs)
      simpa only [taggedLeft,taggedRight,List.filterMap_cons,Sum.elim_inl,Option.toList,Option.elim,
        List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons] using he
    | inr b =>
      have h : (zipMachine a₀ b₀ pad).step (zipCfg a₀ b₀ pad (some false) (.inr b::xs) as bs []) =
          some (zipCfg a₀ b₀ pad (some false) xs as (b::bs) []) := by
        refine congrArg (fun S : ∀ k, List (zipAlphabet α β k) => some
          ({l:=some false,var:=(none,none,none),stk:=S} : (zipMachine a₀ b₀ pad).Cfg)) ?_
        funext k
        cases k <;> rfl
      have he := EvalsToInTime.trans _ _ _ _ _ _ (zipOne a₀ b₀ pad h) (ih as (b::bs))
      simpa only [taggedLeft,taggedRight,List.filterMap_cons,Sum.elim_inr,Option.toList,Option.elim,
        List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons] using he

private theorem zipStep_more (as : List α) (bs : List β) (out : List (α × β))
    (h : (as.isEmpty && bs.isEmpty) = false) :
    (zipMachine a₀ b₀ pad).step (zipCfg a₀ b₀ pad (some true) [] as bs out) =
      some (zipCfg a₀ b₀ pad (some true) [] as.tail bs.tail ((zipWords a₀ b₀ pad as bs).head?.toList++out)) := by
  cases as <;> cases bs <;> cases pad <;> try contradiction
  all_goals
    refine congrArg (fun S : ∀ k, List (zipAlphabet α β k) => some
      ({l:=some true,var:=(none,none,none),stk:=S} : TM2.Cfg (zipAlphabet α β) Bool (ZipState α β))) ?_
    funext k
    cases k <;> rfl

private noncomputable def zipPairs_runs (N : ℕ) :
    ∀ (as : List α) (bs : List β) (out : List (α × β)), as.length+bs.length≤N →
    EvalsToInTime (zipMachine a₀ b₀ pad).step (zipCfg a₀ b₀ pad (some true) [] as bs out)
      (some (zipCfg a₀ b₀ pad none [] [] [] ((zipWords a₀ b₀ pad as bs).reverse++out))) (N+1) := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro as bs out hN
    by_cases h : (as.isEmpty && bs.isEmpty) = false
    · let n := as.tail.length+bs.tail.length
      have hn : n<N := by
        cases as <;> cases bs <;> simp only [List.isEmpty_nil,List.isEmpty_cons,Bool.and_true,Bool.true_and,
          Bool.false_and,Bool.true_eq_false,List.tail_nil,List.tail_cons,List.length_nil,List.length_cons,n] at h hN ⊢ <;> omega
      have h₁ := zipOne a₀ b₀ pad (zipStep_more a₀ b₀ pad as bs out h)
      have h₂ := ih n hn as.tail bs.tail ((zipWords a₀ b₀ pad as bs).head?.toList++out) le_rfl
      have he := EvalsToInTime.trans _ _ _ _ _ _ h₁ h₂
      have hout : (zipWords a₀ b₀ pad as.tail bs.tail).reverse++((zipWords a₀ b₀ pad as bs).head?.toList++out)=(zipWords a₀ b₀ pad as bs).reverse++out := by
        cases as <;> cases bs <;> cases pad <;>
          simp [zipWords,zipWithDefaults_nil_right,zipWithDefaults,List.reverse_cons,List.append_assoc]
      rw [hout] at he
      exact ⟨he.toEvalsTo,he.steps_le_m.trans (by omega)⟩
    · have hnil : as=[] ∧ bs=[] := by
        cases as <;> cases bs <;> simp_all
      obtain ⟨rfl,rfl⟩ := hnil
      have he := zipOne a₀ b₀ pad (a := zipCfg a₀ b₀ pad (some true) [] [] [] out)
        (b := zipCfg a₀ b₀ pad none [] [] [] out) (by
          cases pad <;>
          refine congrArg (fun S : ∀ k, List (zipAlphabet α β k) => some
            ({l:=none,var:=(none,none,none),stk:=S} : TM2.Cfg (zipAlphabet α β) Bool (ZipState α β))) ?_
          all_goals funext k; cases k <;> rfl)
      rw [show (zipWords a₀ b₀ pad [] []).reverse++out=out by cases pad <;> rfl]
      exact ⟨he.toEvalsTo,he.steps_le_m.trans (Nat.succ_le_succ (Nat.zero_le _))⟩

/-- Pair both components of the tagged input in verified linear time. -/
private noncomputable def taggedZipMode_polytime :
    TM2ComputableInPolyTime (fun xs : List (α ⊕ β) => xs) (fun ys : List (α × β) => ys) (taggedZipMode a₀ b₀ pad) where
  tm := zipMachine a₀ b₀ pad
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 3*(Polynomial.X+1)
  outputsFun := fun xs => by
    let tm := zipMachine a₀ b₀ pad
    let as := (taggedLeft xs).reverse
    let bs := (taggedRight xs).reverse
    have h₀ := zipParse_runs a₀ b₀ pad xs [] []
    have h₁ := zipPairs_runs a₀ b₀ pad (as.length+bs.length) as bs [] le_rfl
    simp only [List.append_nil] at h₀ h₁
    have h := EvalsToInTime.trans _ _ _ _ _ _ h₀ h₁
    have hi : initList tm xs=zipCfg a₀ b₀ pad (some false) xs [] [] [] := by
      refine congrArg (fun S : ∀ k, List (zipAlphabet α β k) =>
        ({l:=some false,var:=(none,none,none),stk:=S} : tm.Cfg)) ?_
      funext k
      cases k <;> rfl
    have ho : haltList tm (taggedZipMode a₀ b₀ pad xs)=zipCfg a₀ b₀ pad none [] [] [] (taggedZipMode a₀ b₀ pad xs) := by
      refine congrArg (fun S : ∀ k, List (zipAlphabet α β k) =>
        ({l:=none,var:=(none,none,none),stk:=S} : tm.Cfg)) ?_
      funext k
      cases k <;> rfl
    change TM2OutputsInTime tm (xs.map id) (some ((taggedZipMode a₀ b₀ pad xs).map id))
      ((3*(Polynomial.X+1) : Polynomial ℕ).eval xs.length)
    simp only [List.map_id_fun,id,TM2OutputsInTime,Polynomial.eval_mul,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,hi]
    change EvalsToInTime tm.step _ (some (haltList tm (taggedZipMode a₀ b₀ pad xs))) _
    rw [ho]
    have ha : as.length≤xs.length := by simpa only [as,taggedLeft,List.length_reverse] using List.length_filterMap_le _ xs
    have hb : bs.length≤xs.length := by simpa only [bs,taggedRight,List.length_reverse] using List.length_filterMap_le _ xs
    exact ⟨h.toEvalsTo,h.steps_le_m.trans (by omega)⟩


/-- Pair both components of the tagged input in verified linear time. -/
noncomputable def taggedZip_polytime :
    TM2ComputableInPolyTime (fun xs : List (α ⊕ β) => xs) (fun ys : List (α × β) => ys) taggedZip :=
  taggedZipMode_polytime a₀ b₀ false

def taggedPadZip (xs : List (α ⊕ β)) : List (α × β) :=
  zipWithDefaults a₀ b₀ (taggedLeft xs) (taggedRight xs)

/-- Pair both components from their first letters, adding the chosen defaults
when either component is exhausted. -/
noncomputable def taggedPadZip_polytime :
    TM2ComputableInPolyTime (fun xs : List (α ⊕ β) => xs) (fun ys : List (α × β) => ys)
      (taggedPadZip a₀ b₀) := by
  let F := wordReverse_polytime (Sum.inl a₀ : α ⊕ β)
  let G := taggedZipMode_polytime a₀ b₀ true
  let H := wordReverse_polytime (a₀,b₀)
  let R := machineComposition_polytime F G (Sum.inl a₀ : α ⊕ β)
  let S := machineComposition_polytime R H (a₀,b₀)
  have he : List.reverse ∘ (taggedZipMode a₀ b₀ true ∘ List.reverse)=taggedPadZip a₀ b₀ := by
    funext xs
    simp only [Function.comp_apply,taggedZipMode,taggedPadZip,taggedLeft,taggedRight,zipWords,
      ite_true,List.filterMap_reverse,List.reverse_reverse]
  exact he ▸ S

end Zip

end QMA1D

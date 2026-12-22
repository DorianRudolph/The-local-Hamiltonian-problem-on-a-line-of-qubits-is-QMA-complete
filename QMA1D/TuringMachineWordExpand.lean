import QMA1D.TuringMachineComposition
import QMA1D.BinaryCanonicalMachine

/-! A linear tape transducer that replaces each input symbol by at most
two output symbols. -/

namespace QMA1D

open Turing StateTransition

section Expand

variable {A B : Type} [Fintype A] [Fintype B]
variable (expand : A → Option B × Option B) (blank : B)

private def expandAlphabet (A B : Type) : Bool → Type
  | false => A
  | true => B

private def wordExpandMachine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := expandAlphabet A B
  Λ := Unit
  main := ()
  σ := Option A
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype A)
  m _ :=
    let next : TM2.Stmt (expandAlphabet A B) Unit (Option A) :=
      .load (fun _ => none) (.goto (fun _ => ()))
    let second : TM2.Stmt (expandAlphabet A B) Unit (Option A) :=
      .branch (fun a => (a.bind (fun x => (expand x).2)).isSome)
        (.push true (fun a => (a.bind (fun x => (expand x).2)).getD blank) next) next
    .pop false (fun _ a => a) <| .branch Option.isSome
      (.branch (fun a => (a.bind (fun x => (expand x).1)).isSome)
        (.push true (fun a => (a.bind (fun x => (expand x).1)).getD blank) second) second)
      .halt

private def wordExpandCfg (l : Option Unit) (input : List A) (output : List B) :
    (wordExpandMachine expand blank).Cfg where
  l := l
  var := none
  stk
    | false => input
    | true => output

private def expandWord (xs : List A) : List B :=
  xs.flatMap (fun x => (expand x).1.toList++(expand x).2.toList)

private theorem wordExpand_cons (a : A) (xs : List A) (out : List B) :
    (wordExpandMachine expand blank).step (wordExpandCfg expand blank (some ()) (a::xs) out)=
      some (wordExpandCfg expand blank (some ()) xs ((expandWord expand [a]).reverse++out)) := by
  cases h₁ : (expand a).1 <;> cases h₂ : (expand a).2
  all_goals
    simp only [FinTM2.step,wordExpandMachine,wordExpandCfg,TM2.step,TM2.stepAux,List.head?,List.tail,
      Option.isSome,Option.bind,h₁,h₂,Bool.cond_true,Bool.cond_false,Option.getD,expandWord,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,Option.toList,List.nil_append,List.reverse_cons,List.reverse_nil,
      List.singleton_append,List.cons_append]
    refine congrArg (fun S : ∀ k, List (expandAlphabet A B k) => some
      ({l:=some (),var:=none,stk:=S} : (wordExpandMachine expand blank).Cfg)) ?_
    funext k
    cases k <;> rfl

private def wordExpand_trace (xs : List A) (out : List B) :
    EvalsToInTime (wordExpandMachine expand blank).step (wordExpandCfg expand blank (some ()) xs out)
      (some (wordExpandCfg expand blank none [] ((expandWord expand xs).reverse++out))) (xs.length+1) := by
  induction xs generalizing out with
  | nil =>
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change (wordExpandMachine expand blank).step (wordExpandCfg expand blank (some ()) [] out)=_
    refine congrArg (fun S : ∀ k, List (expandAlphabet A B k) => some
      ({l:=none,var:=none,stk:=S} : (wordExpandMachine expand blank).Cfg)) ?_
    funext k
    cases k <;> rfl
  | cons a xs ih =>
    let T := wordExpandMachine expand blank
    let x := wordExpandCfg expand blank (some ()) (a::xs) out
    let y := wordExpandCfg expand blank (some ()) xs ((expandWord expand [a]).reverse++out)
    have h : EvalsToInTime T.step x (some y) 1 :=
      ⟨⟨1,wordExpand_cons expand blank a xs out⟩,le_rfl⟩
    simpa only [expandWord,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.reverse_append,
      List.append_assoc,List.length_cons,Nat.add_comm 1] using EvalsToInTime.trans _ _ _ _ _ _ h
        (ih ((expandWord expand [a]).reverse++out))

private noncomputable def wordExpandReverse_polytime :
    TM2ComputableInPolyTime (fun xs : List A => xs) (fun ys : List B => ys)
      (fun xs => (expandWord expand xs).reverse) where
  tm := wordExpandMachine expand blank
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X+1
  outputsFun := fun xs => by
    let T := wordExpandMachine expand blank
    let ys := (expandWord expand xs).reverse
    have hi : initList T xs=wordExpandCfg expand blank (some ()) xs [] := by
      refine congrArg (fun S : ∀ k, List (expandAlphabet A B k) =>
        ({l:=some (),var:=none,stk:=S} : T.Cfg)) ?_
      funext k
      cases k <;> rfl
    have ho : haltList T ys=wordExpandCfg expand blank none [] ys := by
      refine congrArg (fun S : ∀ k, List (expandAlphabet A B k) =>
        ({l:=none,var:=none,stk:=S} : T.Cfg)) ?_
      funext k
      cases k <;> rfl
    change TM2OutputsInTime T (xs.map id) (some (ys.map id)) ((Polynomial.X+1 : Polynomial ℕ).eval xs.length)
    simp only [TM2OutputsInTime,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,List.map_id_fun,id,hi]
    change EvalsToInTime T.step _ (some (haltList T ys)) _
    rw [ho]
    simpa only [List.append_nil,ys] using wordExpand_trace expand blank xs []

/-- Replace a symbol by up to two symbols, retaining their left-to-right order. -/
noncomputable def wordExpandTwo_polytime :
    TM2ComputableInPolyTime (fun xs : List A => xs) (fun ys : List B => ys)
      (fun xs => xs.flatMap (fun x => (expand x).1.toList++(expand x).2.toList)) := by
  let F := machineComposition_polytime (wordExpandReverse_polytime expand blank) (wordReverse_polytime blank) blank
  simpa only [Function.comp_def,expandWord,List.reverse_reverse] using F

end Expand

end QMA1D

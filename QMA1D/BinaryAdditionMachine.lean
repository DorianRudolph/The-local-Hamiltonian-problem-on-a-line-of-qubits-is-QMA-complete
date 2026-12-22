import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Tactic

/-! A bit-level implementation of addition in Mathlib's Turing-machine model. -/

namespace QMA1D

open Turing StateTransition

private abbrev BitPair := Bool × Bool

private def sumBit (c : Bool) (x : BitPair) : Bool := xor c (xor x.1 x.2)

private def carryBit (c : Bool) (x : BitPair) : Bool := (x.1 && x.2) || (c && (x.1 || x.2))

private theorem fullAdder_correct (c : Bool) (x : BitPair) :
    (sumBit c x).toNat + 2*(carryBit c x).toNat = c.toNat + x.1.toNat + x.2.toNat := by
  rcases x with ⟨a, b⟩
  cases a <;> cases b <;> cases c <;> decide

def binaryValueLE : List Bool → ℕ
  | [] => 0
  | x :: xs => x.toNat + 2*binaryValueLE xs

def binaryAddLE (carry : Bool) : List BitPair → List Bool
  | [] => [carry]
  | x :: xs => sumBit carry x :: binaryAddLE (carryBit carry x) xs

theorem binaryAddLE_value (carry : Bool) (xs : List BitPair) :
    binaryValueLE (binaryAddLE carry xs) =
      carry.toNat + binaryValueLE (xs.map Prod.fst) + binaryValueLE (xs.map Prod.snd) := by
  induction xs generalizing carry with
  | nil => simp [binaryAddLE, binaryValueLE]
  | cons x xs ih =>
    simp only [binaryAddLE, binaryValueLE, List.map_cons, ih]
    have h := fullAdder_correct carry x
    omega

/-- The machine reads the least-significant columns first and writes the sum most-significant first. -/
def binaryAddColumns (xs : List BitPair) : List Bool := (binaryAddLE false xs).reverse

private abbrev AddState := Option BitPair × Bool

private def addAlphabet : Bool → Type
  | false => BitPair
  | true => Bool

private def binaryAdditionMachine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := addAlphabet
  Λ := Unit
  main := ()
  σ := AddState
  initialState := (none, false)
  Γk₀Fin := inferInstanceAs (Fintype BitPair)
  m _ := TM2.Stmt.pop false (fun s q => (q, s.2)) <|
    TM2.Stmt.branch (fun s => s.1.isSome)
      (TM2.Stmt.push true (fun s => sumBit s.2 (s.1.getD (false, false))) <|
        TM2.Stmt.load (fun s => (none, carryBit s.2 (s.1.getD (false, false)))) <|
          TM2.Stmt.goto (fun _ => ()))
      (TM2.Stmt.push true Prod.snd <| TM2.Stmt.load (fun _ => (none, false)) TM2.Stmt.halt)

private def addConfig (stage : Option Unit) (carry : Bool) (xs : List BitPair) (ys : List Bool) :
    binaryAdditionMachine.Cfg where
  l := stage
  var := (none, carry)
  stk k := match k with
    | false => xs
    | true => ys

private theorem binaryAdditionMachine_step_cons (c : Bool) (x : BitPair) (xs : List BitPair) (ys : List Bool) :
    binaryAdditionMachine.step (addConfig (some ()) c (x :: xs) ys) =
      some (addConfig (some ()) (carryBit c x) xs (sumBit c x :: ys)) := by
  refine congrArg (fun S : ∀ k, List (addAlphabet k) => some
    ({ l := some (), var := (none, carryBit c x), stk := S } : binaryAdditionMachine.Cfg)) ?_
  funext k
  cases k <;> rfl

private theorem binaryAdditionMachine_step_nil (c : Bool) (ys : List Bool) :
    binaryAdditionMachine.step (addConfig (some ()) c [] ys) = some (addConfig none false [] (c :: ys)) := by
  refine congrArg (fun S : ∀ k, List (addAlphabet k) => some
    ({ l := none, var := (none, false), stk := S } : binaryAdditionMachine.Cfg)) ?_
  funext k
  cases k <;> rfl

private def binaryAdditionMachine_runs (c : Bool) (xs : List BitPair) (ys : List Bool) :
    EvalsToInTime binaryAdditionMachine.step (addConfig (some ()) c xs ys)
      (some (addConfig none false [] ((binaryAddLE c xs).reverse ++ ys))) (xs.length+1) := by
  induction xs generalizing c ys with
  | nil =>
    have h := binaryAdditionMachine_step_nil c ys
    exact ⟨⟨1, by simpa [binaryAddLE, flip, Option.bind] using h⟩, by simp⟩
  | cons x xs ih =>
    have h : EvalsToInTime binaryAdditionMachine.step (addConfig (some ()) c (x::xs) ys)
        (some (addConfig (some ()) (carryBit c x) xs (sumBit c x :: ys))) 1 :=
      ⟨⟨1, by simpa [flip, Option.bind] using binaryAdditionMachine_step_cons c x xs ys⟩, le_rfl⟩
    have h' := (EvalsToInTime.trans _ 1 (xs.length+1) _ _ _ h (ih (carryBit c x) (sumBit c x :: ys)))
    simpa only [binaryAddLE, List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using h'

/-- Bit-column addition has a verified linear-time Turing machine. -/
noncomputable def binaryAddColumns_polytime :
    TM2ComputableInPolyTime (fun xs : List BitPair => xs) (fun ys : List Bool => ys) binaryAddColumns where
  tm := binaryAdditionMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X + 1
  outputsFun := fun xs => by
    have hIn : initList binaryAdditionMachine xs = addConfig (some ()) false xs [] := by
      refine congrArg (fun S : ∀ k, List (addAlphabet k) =>
        ({ l := some (), var := (none, false), stk := S } : binaryAdditionMachine.Cfg)) ?_
      funext k
      cases k <;> rfl
    have hOut : haltList binaryAdditionMachine (binaryAddColumns xs) =
        addConfig none false [] (binaryAddColumns xs) := by
      refine congrArg (fun S : ∀ k, List (addAlphabet k) =>
        ({ l := none, var := (none, false), stk := S } : binaryAdditionMachine.Cfg)) ?_
      funext k
      cases k <;> rfl
    change TM2OutputsInTime binaryAdditionMachine (xs.map id) (some ((binaryAddColumns xs).map id))
      ((Polynomial.X + 1 : Polynomial ℕ).eval xs.length)
    simp only [List.map_id_fun, id, TM2OutputsInTime,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, hIn]
    change EvalsToInTime binaryAdditionMachine.step (addConfig (some ()) false xs [])
      (some (haltList binaryAdditionMachine (binaryAddColumns xs))) (xs.length + 1)
    rw [hOut]
    simpa only [binaryAddColumns, List.append_nil] using binaryAdditionMachine_runs false xs []

end QMA1D

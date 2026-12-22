import QMA1D.BinaryDivision

/-! A reusable finite-control stack machine for a scan of binary columns. -/

namespace QMA1D

open Turing StateTransition

section Scan

variable {α β σ : Type} [Fintype α] [Fintype β] [Fintype σ]

def columnScan (step : σ → α → σ × Option β) (finish : σ → List β) :
    σ → List α → List β
  | s, [] => finish s
  | s, a::as =>
    let r := step s a
    r.2.toList ++ columnScan step finish r.1 as

private def scanAlphabet (α β : Type) : Bool → Type
  | false => α
  | true => β

private def columnScanMachine (start : σ) (step : σ → α → σ × Option β) (finish : σ → Option β) (blank : β) :
    FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := scanAlphabet α β
  Λ := Unit
  main := ()
  σ := Option α × σ
  initialState := (none,start)
  Γk₀Fin := inferInstanceAs (Fintype α)
  m _ := TM2.Stmt.pop false (fun s a => (a,s.2)) <|
    TM2.Stmt.branch (fun s => s.1.isSome)
      (TM2.Stmt.branch (fun s => s.1.any (fun a => (step s.2 a).2.isSome))
        (TM2.Stmt.push true (fun s => (s.1.bind (fun a => (step s.2 a).2)).getD blank) <|
          TM2.Stmt.load (fun s => (none,(s.1.map (fun a => (step s.2 a).1)).getD s.2)) <|
          TM2.Stmt.goto (fun _ => ()))
        (TM2.Stmt.load (fun s => (none,(s.1.map (fun a => (step s.2 a).1)).getD s.2)) <|
          TM2.Stmt.goto (fun _ => ())))
      (let halt := TM2.Stmt.load (fun _ => (none,start)) TM2.Stmt.halt
       TM2.Stmt.branch (fun s => (finish s.2).isSome)
         (TM2.Stmt.push true (fun s => (finish s.2).getD blank) halt) halt)

private def scanConfig (start : σ) (step : σ → α → σ × Option β) (finish : σ → Option β) (blank : β)
    (label : Option Unit) (state : σ) (input : List α) (output : List β) :
    (columnScanMachine start step finish blank).Cfg where
  l := label
  var := (none,state)
  stk k := match k with
    | false => input
    | true => output

private theorem columnScanMachine_step_cons (start : σ) (step : σ → α → σ × Option β)
    (finish : σ → Option β) (blank : β) (s : σ) (a : α) (as : List α) (out : List β) :
    (columnScanMachine start step finish blank).step (scanConfig start step finish blank (some ()) s (a::as) out) =
      some (scanConfig start step finish blank (some ()) (step s a).1 as ((step s a).2.toList++out)) := by
  cases h : (step s a).2
  all_goals
    simp only [FinTM2.step, columnScanMachine, scanConfig, TM2.step, TM2.stepAux]
    simp only [List.head?,List.tail,Option.isSome,Option.any,Option.bind,Option.map,Option.getD,
      h,cond_true,cond_false,Option.toList,List.nil_append,List.singleton_append]
    refine congrArg (fun S : ∀ k, List (scanAlphabet α β k) => some
      ({l:=some (),var:=(none,(step s a).1),stk:=S} : (columnScanMachine start step finish blank).Cfg)) ?_
    funext k
    cases k <;> rfl

private theorem columnScanMachine_step_nil (start : σ) (step : σ → α → σ × Option β)
    (finish : σ → Option β) (blank : β) (s : σ) (out : List β) :
    (columnScanMachine start step finish blank).step (scanConfig start step finish blank (some ()) s [] out) =
      some (scanConfig start step finish blank none start [] ((finish s).toList++out)) := by
  cases h : finish s
  all_goals
    simp only [FinTM2.step,columnScanMachine,scanConfig,TM2.step,TM2.stepAux,List.head?,List.tail,
      Option.isSome,Bool.cond_false,Bool.cond_true,h,Option.getD,Option.toList,List.nil_append,List.singleton_append]
    refine congrArg (fun S : ∀ k, List (scanAlphabet α β k) => some
      ({l:=none,var:=(none,start),stk:=S} : (columnScanMachine start step finish blank).Cfg)) ?_
    funext k
    cases k <;> rfl

private def columnScanMachine_runs (start : σ) (step : σ → α → σ × Option β)
    (finish : σ → Option β) (blank : β) (s : σ) (input : List α) (out : List β) :
    EvalsToInTime (columnScanMachine start step finish blank).step
      (scanConfig start step finish blank (some ()) s input out)
      (some (scanConfig start step finish blank none start [] ((columnScan step (fun t => (finish t).toList) s input).reverse++out)))
      (input.length+1) := by
  induction input generalizing s out with
  | nil =>
    have hRev : (finish s).toList.reverse=(finish s).toList := by cases finish s <;> rfl
    exact ⟨⟨1,by simpa [columnScan,flip,Option.bind,hRev] using columnScanMachine_step_nil start step finish blank s out⟩,by simp⟩
  | cons a as ih =>
    let r := step s a
    have h : EvalsToInTime (columnScanMachine start step finish blank).step
        (scanConfig start step finish blank (some ()) s (a::as) out)
        (some (scanConfig start step finish blank (some ()) r.1 as (r.2.toList++out))) 1 :=
      ⟨⟨1,by simpa [flip,Option.bind,r] using columnScanMachine_step_cons start step finish blank s a as out⟩,le_rfl⟩
    have hRev : r.2.toList.reverse=r.2.toList := by cases r.2 <;> rfl
    have he := EvalsToInTime.trans _ 1 (as.length+1) _ _ _ h (ih r.1 (r.2.toList++out))
    simpa only [columnScan,List.reverse_append,← List.append_assoc,hRev,List.length_cons,r,Nat.add_comm 1] using he

/-- Finite column scans, with optional output on each step and at the end, have
verified linear running time on the same TM2 model as the paper's addition routine. -/
noncomputable def columnScanOptional_polytime (start : σ) (step : σ → α → σ × Option β) (finish : σ → Option β) (blank : β) :
    TM2ComputableInPolyTime (fun xs : List α => xs) (fun ys : List β => ys)
      (fun xs => (columnScan step (fun s => (finish s).toList) start xs).reverse) where
  tm := columnScanMachine start step finish blank
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X+1
  outputsFun := fun xs => by
    let tm := columnScanMachine start step finish blank
    let ys := (columnScan step (fun s => (finish s).toList) start xs).reverse
    have hin : initList tm xs=scanConfig start step finish blank (some ()) start xs [] := by
      refine congrArg (fun S : ∀ k, List (scanAlphabet α β k) => ({l:=some (),var:=(none,start),stk:=S} : tm.Cfg)) ?_
      funext k
      cases k <;> rfl
    have hout : haltList tm ys=scanConfig start step finish blank none start [] ys := by
      refine congrArg (fun S : ∀ k, List (scanAlphabet α β k) => ({l:=none,var:=(none,start),stk:=S} : tm.Cfg)) ?_
      funext k
      cases k <;> rfl
    change TM2OutputsInTime tm (xs.map id) (some (ys.map id)) ((Polynomial.X+1 : Polynomial ℕ).eval xs.length)
    simp only [List.map_id_fun,id,TM2OutputsInTime,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,hin,Option.map_some]
    change EvalsToInTime tm.step _ (some (haltList tm ys)) _
    rw [hout]
    simpa only [List.append_nil,ys] using columnScanMachine_runs start step finish blank start xs []

/-- The scan variant with a final symbol on every input. -/
noncomputable def columnScan_polytime (start : σ) (step : σ → α → σ × Option β) (finish : σ → β) :
    TM2ComputableInPolyTime (fun xs : List α => xs) (fun ys : List β => ys)
      (fun xs => (columnScan step (fun s => [finish s]) start xs).reverse) :=
  columnScanOptional_polytime start step (fun s => some (finish s)) (finish start)

end Scan
private def subtractionColumn (carry : Bool) (x : Bool × Bool) : Bool × Option Bool :=
  let step := binarySubtractColumns carry [x]
  (step.2,step.1.head?)

private def comparisonColumn (carry : Bool) (x : Bool × Bool) : Bool × Option Bool :=
  ((subtractionColumn carry x).1,none)

private theorem subtractionScan_exact (xs : List (Bool × Bool)) (b : Bool) :
    columnScan subtractionColumn (fun b => [b]) b xs =
      (binarySubtractColumns b xs).1++[(binarySubtractColumns b xs).2] := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,c⟩ := x
    simp only [columnScan, subC_eq, Option.toList, List.singleton_append, ih, binarySubtractColumns]
    rfl
  where
    subC_eq (a b c : Bool) :
        subtractionColumn c (a,b) =
          (decide (a.toNat < b.toNat+c.toNat),some ((a ^^ b) ^^ c)) := rfl

private theorem comparisonScan_exact (xs : List (Bool × Bool)) (b : Bool) :
    columnScan comparisonColumn (fun b => [b]) b xs = [(binarySubtractColumns b xs).2] := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,c⟩ := x
    simp only [columnScan,comparisonColumn,subtractionColumn,binarySubtractColumns,
      Option.toList,List.nil_append,ih]

def binarySubtractionColumnsWord (xs : List (Bool × Bool)) : List Bool :=
  ((binarySubtractColumns false xs).1++[(binarySubtractColumns false xs).2]).reverse

def binaryComparisonColumnsWord (xs : List (Bool × Bool)) : List Bool :=
  [(binarySubtractColumns false xs).2]

/-- Subtraction and its final borrow are computed in linear time on paired input columns. -/
noncomputable def binarySubtractionColumns_polytime :
    TM2ComputableInPolyTime (fun xs : List (Bool × Bool) => xs) (fun ys : List Bool => ys)
      binarySubtractionColumnsWord := by
  rw [show binarySubtractionColumnsWord =
    fun xs => (columnScan subtractionColumn (fun s => [s]) false xs).reverse from
      funext (fun xs => congrArg List.reverse (subtractionScan_exact xs false).symm)]
  exact columnScan_polytime false subtractionColumn id

/-- The comparison machine writes only the final borrow. -/
noncomputable def binaryComparisonColumns_polytime :
    TM2ComputableInPolyTime (fun xs : List (Bool × Bool) => xs) (fun ys : List Bool => ys)
      binaryComparisonColumnsWord := by
  rw [show binaryComparisonColumnsWord =
    fun xs => (columnScan comparisonColumn (fun s => [s]) false xs).reverse from
      funext (fun xs => by simp only [comparisonScan_exact,List.reverse_singleton,binaryComparisonColumnsWord])]
  exact columnScan_polytime false comparisonColumn id

theorem binaryComparisonColumnsWord_exact (xs ys : List Bool) :
    binaryComparisonColumnsWord (binaryPadColumns xs ys) = [decide (binaryValueLE xs < binaryValueLE ys)] := by
  unfold binaryComparisonColumnsWord
  congr 1
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using binarySubtractColumns_underflow xs ys

end QMA1D

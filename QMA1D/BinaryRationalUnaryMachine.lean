import QMA1D.BinaryRationalAddMachine
import QMA1D.BinaryRationalFloor

/-! The sign, zero test and reciprocal primitives in the binary register
language use finite scans of the encoded rational word. -/

namespace QMA1D

open Turing

private def flipRationalSign : RationalWordLetter → Option RationalWordLetter
  | .inr s => some (.inr (!s))
  | .inl p => some (.inl p)

noncomputable def binaryRationalNegate_polytime :
    TM2ComputableInPolyTime binaryRationalWord binaryRationalWord BinaryRational.negate := by
  let F := wordFilterMap_polytime flipRationalSign (Sum.inr false)
  refine {tm:=F.tm,inputAlphabet:=F.inputAlphabet,outputAlphabet:=F.outputAlphabet,time:=F.time,outputsFun:=?_}
  intro x
  have he : (binaryRationalWord x).filterMap flipRationalSign=binaryRationalWord x.negate := by
    simp only [binaryRationalWord,BinaryRational.negate,List.filterMap_cons,List.filterMap_append,List.filterMap_map,
      Function.comp_def,flipRationalSign,List.filterMap_eq_map']
  have h := F.outputsFun (binaryRationalWord x)
  rw [he] at h
  exact h

private def negativeScan (s : Bool × Bool) (x : RationalWordLetter) : (Bool × Bool) × Option Bool :=
  match x with
  | .inr sign => ((sign,s.2),none)
  | .inl (.inl b) => ((s.1,s.2 || b),none)
  | .inl (.inr _) => (s,none)

private def negativeEnd (s : Bool × Bool) : Bool := s.1 && s.2

private theorem negativeScan_denom (xs : List Bool) (s : Bool × Bool) :
    columnScan negativeScan (fun t => [negativeEnd t]) s (xs.map (fun b => .inl (.inr b)))=[negativeEnd s] := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,columnScan,negativeScan,Option.toList,List.nil_append,ih]

private theorem negativeScan_num (xs ys : List Bool) (sign seen : Bool) :
    columnScan negativeScan (fun t => [negativeEnd t]) (sign,seen)
      (xs.map (fun b => .inl (.inl b))++ys.map (fun b => .inl (.inr b)))=
      [sign && (seen || !binaryZero xs)] := by
  induction xs generalizing seen with
  | nil => simpa only [List.map_nil,List.nil_append,binaryZero,List.all_nil,Bool.not_true,Bool.or_false,negativeEnd] using
      negativeScan_denom ys (sign,seen)
  | cons a xs ih =>
    simp only [List.map_cons,List.cons_append,columnScan,negativeScan,Option.toList,List.nil_append,ih,
      binaryZero,List.all_cons,Bool.not_and,Bool.not_not,Bool.or_assoc]

noncomputable def binaryRationalIsNegative_polytime :
    TM2ComputableInPolyTime binaryRationalWord (fun b => [b]) BinaryRational.isNegative := by
  let F := columnScan_polytime (false,false) negativeScan negativeEnd
  refine {tm:=F.tm,inputAlphabet:=F.inputAlphabet,outputAlphabet:=F.outputAlphabet,time:=F.time,outputsFun:=?_}
  intro x
  have he : columnScan negativeScan (fun s => [negativeEnd s]) (false,false) (binaryRationalWord x) =
      [x.isNegative] := by
    simp only [binaryRationalWord,columnScan,negativeScan,Option.toList,List.nil_append,Function.comp_def,
      negativeScan_num,Bool.false_or,BinaryRational.isNegative]
  have h := F.outputsFun (binaryRationalWord x)
  change TM2OutputsInTime F.tm _ (some (((columnScan negativeScan (fun s => [negativeEnd s]) (false,false)
    (binaryRationalWord x)).reverse).map _)) _ at h
  rw [he] at h
  exact h

def binaryRationalReciprocalInput (x : BinaryRational) : List RationalWordLetter :=
  binaryRationalWord ⟨⟨x.numerator.negative,x.denominator⟩,x.numerator.magnitude⟩

private abbrev ReciprocalTraceLetter := RationalWordLetter ⊕ Bool

private def reciprocalCopy (seen : Bool) (a : RationalWordLetter) : Bool × Option ReciprocalTraceLetter :=
  match a with
  | .inl (.inr b) => (seen || b,some (.inl a))
  | _ => (seen,some (.inl a))

private def reciprocalCopyEnd (seen : Bool) : ReciprocalTraceLetter := .inr seen

private def reciprocalSelect (valid : Bool) (a : ReciprocalTraceLetter) : Bool × Option RationalWordLetter :=
  match a with
  | .inr active => (active,none)
  | .inl x =>
    if valid then (valid,some x)
    else match x with
      | .inr _ => (false,some (.inl (.inr true)))
      | .inl _ => (false,none)

private def reciprocalSelectEnd (valid : Bool) : Option RationalWordLetter :=
  if valid then none else some (.inr false)

private def reciprocalResult (xs : List RationalWordLetter) : List RationalWordLetter :=
  (columnScan reciprocalSelect (fun s => (reciprocalSelectEnd s).toList) false
    ((columnScan reciprocalCopy (fun s => [reciprocalCopyEnd s]) false xs).reverse)).reverse

private noncomputable def reciprocalResult_polytime :
    TM2ComputableInPolyTime (fun xs : List RationalWordLetter => xs) (fun ys : List RationalWordLetter => ys)
      reciprocalResult := by
  let A := columnScan_polytime false reciprocalCopy reciprocalCopyEnd
  let B := columnScanOptional_polytime false reciprocalSelect reciprocalSelectEnd (.inr false)
  let C := machineComposition_polytime A B (Sum.inr false : ReciprocalTraceLetter)
  exact C

private def denominatorHasBit (xs : List RationalWordLetter) : Bool :=
  xs.any (fun a => match a with | .inl (.inr b) => b | _ => false)

private theorem reciprocalCopy_exact (xs : List RationalWordLetter) (seen : Bool) :
    columnScan reciprocalCopy (fun s => [reciprocalCopyEnd s]) seen xs=
      xs.map Sum.inl++[Sum.inr (seen || denominatorHasBit xs)] := by
  induction xs generalizing seen with
  | nil => cases seen <;> rfl
  | cons a xs ih =>
    rcases a with (a|a)|a <;>
      simp only [denominatorHasBit,List.any_cons,columnScan,reciprocalCopy,Option.toList,List.nil_append,
        ih,List.map_cons,List.cons_append,Bool.false_or,Bool.or_false,Bool.or_assoc]

private theorem denominatorHasBit_exact (x : BinaryRational) :
    denominatorHasBit (binaryRationalWord x)= !binaryZero x.denominator := by
  simp only [denominatorHasBit,binaryRationalWord,List.any_cons,Function.comp_def,Bool.false_or,List.any_append,List.any_map]
  have h₀ (xs : List Bool) : xs.any (fun _ => false)=false := by
    induction xs <;> simp_all only [List.any_nil,List.any_cons,Bool.false_or]
  have h₁ (xs : List Bool) : xs.any id= !binaryZero xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih => cases a <;> simp [List.any_cons,id,binaryZero,ih]
  rw [h₀,Bool.false_or]
  exact h₁ _

private theorem reciprocalSelect_valid (xs : List RationalWordLetter) :
    columnScan reciprocalSelect (fun s => (reciprocalSelectEnd s).toList) true (xs.map Sum.inl)=xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons]
    change [a]++columnScan reciprocalSelect (fun s => (reciprocalSelectEnd s).toList) true (xs.map Sum.inl)=a::xs
    rw [ih]
    rfl

private theorem reciprocalSelect_zero (xs : List (Bool ⊕ Bool)) (sign : Bool) :
    columnScan reciprocalSelect (fun s => (reciprocalSelectEnd s).toList) false
      (xs.map (fun a => .inl (.inl a))++[.inl (.inr sign)])=[.inl (.inr true),.inr false] := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,List.cons_append,columnScan,reciprocalSelect,if_neg Bool.false_ne_true]
    exact ih

private theorem reciprocalResult_exact (x : BinaryRational) :
    reciprocalResult (binaryRationalReciprocalInput x)=binaryRationalWord x.reciprocal.1 := by
  let y : BinaryRational := ⟨⟨x.numerator.negative,x.denominator⟩,x.numerator.magnitude⟩
  have hIn : binaryRationalReciprocalInput x=binaryRationalWord y := rfl
  unfold reciprocalResult
  rw [hIn,reciprocalCopy_exact,denominatorHasBit_exact]
  simp only [Bool.false_or,List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.singleton_append,columnScan,reciprocalSelect]
  rw [← List.map_reverse]
  rw [show (none : Option RationalWordLetter).toList.reverse=[] by rfl,List.append_nil]
  change (columnScan reciprocalSelect (fun s => (reciprocalSelectEnd s).toList)
    (!binaryZero y.denominator) ((binaryRationalWord y).reverse.map Sum.inl)).reverse=_
  cases hz : binaryZero x.numerator.magnitude
  · rw [Bool.not_false,reciprocalSelect_valid,List.reverse_reverse]
    simp only [BinaryRational.reciprocal,hz,Bool.false_eq_true,ite_false,y]
  · rw [Bool.not_true]
    let w := y.numerator.magnitude.map Sum.inl++y.denominator.map Sum.inr
    have hw : binaryRationalWord y=Sum.inr y.numerator.negative::w.map Sum.inl := by
      simp only [binaryRationalWord,w,List.map_append,List.map_map]
    rw [hw,List.reverse_cons,List.map_append,← List.map_reverse,List.map_map]
    simp only [List.map_cons,List.map_nil,Function.comp_def]
    rw [reciprocalSelect_zero]
    simp only [BinaryRational.reciprocal,hz,ite_true,binaryRationalWord]
    rfl

noncomputable def binaryRationalReciprocal_polytime :
    TM2ComputableInPolyTime binaryRationalReciprocalInput binaryRationalWord (fun x => x.reciprocal.1) := by
  let F := reciprocalResult_polytime
  refine {tm:=F.tm,inputAlphabet:=F.inputAlphabet,outputAlphabet:=F.outputAlphabet,time:=F.time,outputsFun:=?_}
  intro x
  have h := F.outputsFun (binaryRationalReciprocalInput x)
  simpa only [reciprocalResult_exact] using h


abbrev RationalChoiceLetter := RationalWordLetter ⊕ (RationalWordLetter ⊕ RationalWordLetter)
private abbrev RationalChoiceTrace := Bool ⊕ (RationalWordLetter ⊕ RationalWordLetter)

def binaryRationalChoiceInput (q a b : BinaryRational) : List RationalChoiceLetter :=
  (binaryRationalWord q).map Sum.inl++
    (binaryRationalWord a).map (fun c => .inr (.inl c))++
    (binaryRationalWord b).map (fun c => .inr (.inr c))

private def choiceTestStep (s : Bool × Bool) (a : RationalChoiceLetter) :
    (Bool × Bool) × Option RationalChoiceTrace :=
  match a with
  | .inl w => ((negativeScan s w).1,none)
  | .inr c => (s,some (.inr c))

private def choiceTestEnd (s : Bool × Bool) : RationalChoiceTrace := .inl (negativeEnd s)

private def choiceSelectStep (selected : Bool) (a : RationalChoiceTrace) : Bool × Option RationalWordLetter :=
  match a with
  | .inl b => (b,none)
  | .inr (.inl x) => (selected,if selected then some x else none)
  | .inr (.inr y) => (selected,if selected then none else some y)

private def binaryRationalChoiceWord (xs : List RationalChoiceLetter) : List RationalWordLetter :=
  (columnScan choiceSelectStep (fun _ => []) false
    ((columnScan choiceTestStep (fun s => [choiceTestEnd s]) (false,false) xs).reverse)).reverse

private noncomputable def binaryRationalChoiceWord_polytime :
    TM2ComputableInPolyTime (fun xs : List RationalChoiceLetter => xs) (fun ys : List RationalWordLetter => ys)
      binaryRationalChoiceWord := by
  let F := columnScan_polytime (false,false) choiceTestStep choiceTestEnd
  let G := columnScanOptional_polytime false choiceSelectStep (fun _ => none) (.inr false)
  let H := machineComposition_polytime F G (Sum.inl false : RationalChoiceTrace)
  exact H

private theorem choiceTest_keep (xs : List (RationalWordLetter ⊕ RationalWordLetter)) (s : Bool × Bool) :
    columnScan choiceTestStep (fun t => [choiceTestEnd t]) s (xs.map Sum.inr)=
      xs.map Sum.inr++[choiceTestEnd s] := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,columnScan,choiceTestStep,Option.toList,List.nil_append,ih,
      List.cons_append]

private theorem choiceTest_den (xs : List Bool) (rest : List RationalChoiceLetter) (s : Bool × Bool) :
    columnScan choiceTestStep (fun t => [choiceTestEnd t]) s
      (xs.map (fun b => .inl (.inl (.inr b)))++rest)=columnScan choiceTestStep (fun t => [choiceTestEnd t]) s rest := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,List.cons_append,columnScan,choiceTestStep,negativeScan,Option.toList,
      List.nil_append,ih]

private theorem choiceTest_num (xs : List Bool) (rest : List RationalChoiceLetter) (sign seen : Bool) :
    columnScan choiceTestStep (fun t => [choiceTestEnd t]) (sign,seen)
      (xs.map (fun b => .inl (.inl (.inl b)))++rest)=
      columnScan choiceTestStep (fun t => [choiceTestEnd t]) (sign,seen || !binaryZero xs) rest := by
  induction xs generalizing seen with
  | nil => simp only [List.map_nil,List.nil_append,binaryZero,List.all_nil,Bool.not_true,Bool.or_false]
  | cons a xs ih => simp only [List.map_cons,List.cons_append,columnScan,choiceTestStep,negativeScan,
      Option.toList,List.nil_append,ih,binaryZero,List.all_cons,Bool.not_and,Bool.not_not,Bool.or_assoc]

private theorem choiceSelect_right (ys : List RationalWordLetter) (b : Bool) :
    columnScan choiceSelectStep (fun _ => []) b (ys.map (fun a => .inr (.inr a)))=
      if b then [] else ys := by
  induction ys with
  | nil => cases b <;> rfl
  | cons a ys ih => cases b <;> simp [List.map_cons,columnScan,choiceSelectStep,ih]

private theorem choiceSelect_parts (xs ys : List RationalWordLetter) (b : Bool) :
    columnScan choiceSelectStep (fun _ => []) b
      (ys.map (fun a => .inr (.inr a))++xs.map (fun a => .inr (.inl a)))=
      if b then xs else ys := by
  have hleft : columnScan choiceSelectStep (fun _ => []) b (xs.map (fun a => .inr (.inl a)))=
      if b then xs else [] := by
    induction xs with
    | nil => cases b <;> rfl
    | cons a xs ih => cases b <;> simp [List.map_cons,columnScan,choiceSelectStep,ih]
  induction ys with
  | nil => cases b <;> simpa using hleft
  | cons a ys ih => cases b <;> simp [List.map_cons,List.cons_append,columnScan,choiceSelectStep,ih]

private theorem binaryRationalChoiceWord_exact (q a b : BinaryRational) :
    binaryRationalChoiceWord (binaryRationalChoiceInput q a b)=
      binaryRationalWord (if q.isNegative then a else b) := by
  let ws := (binaryRationalWord a).map Sum.inl++(binaryRationalWord b).map Sum.inr
  have h : binaryRationalChoiceInput q a b=(binaryRationalWord q).map Sum.inl++ws.map Sum.inr := by
    simp only [binaryRationalChoiceInput,ws,List.map_append,List.map_map,Function.comp_def,List.append_assoc]
  have h₀ : columnScan choiceTestStep (fun s => [choiceTestEnd s]) (false,false)
      ((binaryRationalWord q).map Sum.inl++ws.map Sum.inr)=ws.map Sum.inr++[.inl q.isNegative] := by
    simp only [binaryRationalWord,List.map_cons,List.map_append,List.map_map,Function.comp_def,List.cons_append,
      columnScan,choiceTestStep,negativeScan,Option.toList,List.nil_append,List.append_assoc]
    rw [choiceTest_num,choiceTest_den,choiceTest_keep]
    rfl
  unfold binaryRationalChoiceWord
  rw [h,h₀]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,columnScan,
    choiceSelectStep,Option.toList]
  simp only [ws,List.map_append,List.reverse_append,← List.map_reverse,List.map_map,Function.comp_def]
  rw [choiceSelect_parts]
  cases q.isNegative <;> simp

/-- Select one of the two encoded values by testing the signed rational word. -/
noncomputable def binaryRationalSelectNegative_polytime :
    TM2ComputableInPolyTime
      (fun p : BinaryRational × BinaryRational × BinaryRational => binaryRationalChoiceInput p.1 p.2.1 p.2.2)
      binaryRationalWord (fun p => if p.1.isNegative then p.2.1 else p.2.2) := by
  let F := binaryRationalChoiceWord_polytime
  refine {tm:=F.tm,inputAlphabet:=F.inputAlphabet,outputAlphabet:=F.outputAlphabet,time:=F.time,outputsFun:=?_}
  intro p
  have h := F.outputsFun (binaryRationalChoiceInput p.1 p.2.1 p.2.2)
  simpa only [binaryRationalChoiceWord_exact] using h

end QMA1D

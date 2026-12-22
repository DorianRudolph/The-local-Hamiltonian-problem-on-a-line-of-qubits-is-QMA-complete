import QMA1D.BinaryRationalAddMachine

/-! Convert two rational words read from registers to the column encodings
used by the verified addition and multiplication routines. -/

namespace QMA1D

open Turing

private abbrev Column := Bool × Bool
abbrev RationalOperandLetter := RationalWordLetter ⊕ RationalWordLetter

def rationalOperandWords (x y : BinaryRational) : List RationalOperandLetter :=
  (binaryRationalWord x).map Sum.inl++(binaryRationalWord y).map Sum.inr

private def operandField (numerator : Bool) (x : RationalWordLetter) : Option Bool :=
  match x with
  | .inl (.inl b) => if numerator then some b else none
  | .inl (.inr b) => if numerator then none else some b
  | .inr _ => none

private def operandBits (a b : Bool) (x : RationalOperandLetter) : Option (Bool ⊕ Bool) :=
  match x with
  | .inl f => (operandField a f).map Sum.inl
  | .inr f => (operandField b f).map Sum.inr

private def operandColumns (a b : Bool) (xs : List RationalOperandLetter) : List Column :=
  taggedPadZip false false (xs.filterMap (operandBits a b))

private noncomputable def operandColumns_polytime (a b : Bool) :
    TM2ComputableInPolyTime (fun xs : List RationalOperandLetter => xs) (fun ys : List Column => ys)
      (operandColumns a b) :=
  machineComposition_polytime (wordFilterMap_polytime (operandBits a b) (.inl false))
    (taggedPadZip_polytime false false) (.inl false)

private def rationalBits (a : Bool) (x : BinaryRational) : List Bool :=
  if a then x.numerator.magnitude else x.denominator

private theorem operandBits_exact (a b : Bool) (x y : BinaryRational) :
    (rationalOperandWords x y).filterMap (operandBits a b)=
      (rationalBits a x).map Sum.inl++(rationalBits b y).map Sum.inr := by
  cases a <;> cases b <;>
    simp only [rationalOperandWords,binaryRationalWord,List.filterMap_append,List.filterMap_map,Function.comp_def,
      List.filterMap_cons,operandBits,operandField,ite_true,Bool.false_eq_true,ite_false,Option.map_some,
      Option.map_none,List.filterMap_eq_map',List.filterMap_none,List.nil_append,List.append_nil,rationalBits]

private theorem operandColumns_exact (a b : Bool) (x y : BinaryRational) :
    operandColumns a b (rationalOperandWords x y)=binaryPadColumns (rationalBits a x) (rationalBits b y) := by
  rw [operandColumns,operandBits_exact,taggedPadZip,taggedLeft_concat,taggedRight_concat,padZip_binary]

private def headerScan {D : Type} (s : Column) (c : RationalOperandLetter ⊕ D) :
    Column × Option (D ⊕ Column) :=
  match c with
  | .inl (.inl (.inr a)) => ((a,s.2),none)
  | .inl (.inr (.inr b)) => ((s.1,b),none)
  | .inl _ => (s,none)
  | .inr d => (s,some (.inl d))

private def headerEnd {D : Type} (s : Column) : D ⊕ Column := .inr s

private def headerWord {D : Type} (xs : List (RationalOperandLetter ⊕ D)) : List (D ⊕ Column) :=
  (columnScan headerScan (fun s => [headerEnd s]) (false,false) xs.reverse).reverse

private noncomputable def headerWord_polytime {D : Type} [Fintype D] (blank : D) :
    TM2ComputableInPolyTime (fun xs : List (RationalOperandLetter ⊕ D) => xs) (fun ys : List (D ⊕ Column) => ys)
      headerWord := by
  let F := wordReverse_polytime (Sum.inr blank : RationalOperandLetter ⊕ D)
  let G := columnScan_polytime (false,false) (@headerScan D) (@headerEnd D)
  let H := machineComposition_polytime F G (Sum.inr blank : RationalOperandLetter ⊕ D)
  exact H

private theorem headerScan_payload {D : Type} (xs : List D) (rest : List (RationalOperandLetter ⊕ D)) (s : Column) :
    columnScan headerScan (fun t => [headerEnd t]) s (xs.map Sum.inr++rest)=
      xs.map Sum.inl++columnScan headerScan (fun t => [headerEnd t]) s rest := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,List.cons_append,columnScan,headerScan,Option.toList,
      List.nil_append,ih]

private theorem headerScan_skip {D : Type} (xs : List (Bool ⊕ Bool)) (rest : List (RationalOperandLetter ⊕ D))
    (s : Column) (isRight : Bool) :
    columnScan headerScan (fun t => [headerEnd t]) s
      (xs.map (fun b => if isRight then .inl (.inr (.inl b)) else .inl (.inl (.inl b)))++rest)=
    columnScan headerScan (fun t => [headerEnd t]) s rest := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases isRight <;> simpa only [List.map_cons,List.cons_append,Bool.false_eq_true,ite_false,ite_true,
      columnScan,headerScan,Option.toList,List.nil_append] using ih

private theorem headerWord_exact {D : Type} (x y : BinaryRational) (payload : List D) :
    headerWord ((rationalOperandWords x y).map Sum.inl++payload.map Sum.inr)=
      .inr (x.numerator.negative,y.numerator.negative)::payload.map Sum.inl := by
  let a := x.numerator.magnitude.map Sum.inl++x.denominator.map Sum.inr
  let b := y.numerator.magnitude.map Sum.inl++y.denominator.map Sum.inr
  let l (c : Bool ⊕ Bool) : RationalOperandLetter ⊕ D := .inl (.inl (.inl c))
  let r (c : Bool ⊕ Bool) : RationalOperandLetter ⊕ D := .inl (.inr (.inl c))
  let sa : RationalOperandLetter ⊕ D := .inl (.inl (.inr x.numerator.negative))
  let sb : RationalOperandLetter ⊕ D := .inl (.inr (.inr y.numerator.negative))
  have ha : binaryRationalWord x=Sum.inr x.numerator.negative::a.map Sum.inl := by
    simp only [binaryRationalWord,a,List.map_append,List.map_map]
  have hb : binaryRationalWord y=Sum.inr y.numerator.negative::b.map Sum.inl := by
    simp only [binaryRationalWord,b,List.map_append,List.map_map]
  have hlist : ((rationalOperandWords x y).map Sum.inl++payload.map Sum.inr).reverse =
      payload.reverse.map Sum.inr++(b.reverse.map r++sb::(a.reverse.map l++[sa])) := by
    simp only [rationalOperandWords,ha,hb,List.map_append,List.map_cons,List.map_map,Function.comp_def,
      List.reverse_append,List.reverse_cons,List.map_reverse,l,r,sa,sb,List.append_assoc,List.singleton_append]
  rw [headerWord,hlist,headerScan_payload]
  have hB := headerScan_skip (D := D) b.reverse (sb::(a.reverse.map l++[sa])) (false,false) true
  change columnScan headerScan (fun t => [headerEnd t]) (false,false)
      (b.reverse.map r++sb::(a.reverse.map l++[sa])) =
    columnScan headerScan (fun t => [headerEnd t]) (false,false) (sb::(a.reverse.map l++[sa])) at hB
  rw [hB]
  change ((payload.reverse.map Sum.inl)++columnScan headerScan (fun t => [headerEnd t])
    (false,y.numerator.negative) (a.reverse.map l++[sa])).reverse=_
  have hA := headerScan_skip (D := D) a.reverse [sa] (false,y.numerator.negative) false
  change columnScan headerScan (fun t => [headerEnd t]) (false,y.numerator.negative) (a.reverse.map l++[sa]) =
    columnScan headerScan (fun t => [headerEnd t]) (false,y.numerator.negative) [sa] at hA
  rw [hA]
  change (payload.reverse.map Sum.inl++[Sum.inr (x.numerator.negative,y.numerator.negative)]).reverse=_
  simp only [List.reverse_append,List.map_reverse,List.reverse_reverse,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.singleton_append]

private def productData (xs : List RationalOperandLetter) : List (Column ⊕ Column) :=
  (operandColumns true true xs).map Sum.inl++(operandColumns false false xs).map Sum.inr

private def transposeOperandColumn (p : Column) : Column := (p.2,p.1)

private theorem transpose_pad (a b : List Bool) :
    (binaryPadColumns a b).map transposeOperandColumn=binaryPadColumns b a := by
  induction a generalizing b with
  | nil => cases b <;> simp [binaryPadColumns,List.map_map,Function.comp_def,transposeOperandColumn]
  | cons a xs ih => cases b <;> simp [binaryPadColumns,List.map_map,Function.comp_def,transposeOperandColumn,ih]

private def sumData (xs : List RationalOperandLetter) : List ((Column ⊕ Column) ⊕ Column) :=
  ((operandColumns true false xs).map Sum.inl++
    ((operandColumns false true xs).map transposeOperandColumn).map Sum.inr).map Sum.inl++
    (operandColumns false false xs).map Sum.inr

private noncomputable def productFrame_polytime :
    TM2ComputableInPolyTime (fun xs : List RationalOperandLetter => xs) (fun ys : List RationalProductLetter => ys)
      (fun xs => headerWord (xs.map Sum.inl++(productData xs).map Sum.inr)) := by
  let z := (Sum.inl (Sum.inr false) : RationalOperandLetter)
  let A := machineFanout_polytime (operandColumns_polytime true true) (operandColumns_polytime false false)
    z (false,false) (false,false)
  let B := machineKeepInput_polytime A z (.inl (false,false))
  let C := machineComposition_polytime B (headerWord_polytime (Sum.inl (false,false) : Column ⊕ Column))
    (Sum.inl z : RationalOperandLetter ⊕ (Column ⊕ Column))
  exact C

private noncomputable def sumFrame_polytime :
    TM2ComputableInPolyTime (fun xs : List RationalOperandLetter => xs) (fun ys : List RationalSumLetter => ys)
      (fun xs => headerWord (xs.map Sum.inl++(sumData xs).map Sum.inr)) := by
  let z := (Sum.inl (Sum.inr false) : RationalOperandLetter)
  let R := machineComposition_polytime (operandColumns_polytime false true)
    (wordFilterMap_polytime (fun x => some (transposeOperandColumn x)) (false,false)) (false,false)
  let A := machineFanout_polytime (operandColumns_polytime true false) R
    z (false,false) (false,false)
  let B := machineFanout_polytime A (operandColumns_polytime false false) z (.inl (false,false)) (false,false)
  let C := machineKeepInput_polytime B z (.inr (false,false))
  let D := machineComposition_polytime C (headerWord_polytime (Sum.inr (false,false) : (Column ⊕ Column) ⊕ Column))
    (Sum.inl z : RationalOperandLetter ⊕ ((Column ⊕ Column) ⊕ Column))
  simpa only [List.filterMap_eq_map',Function.comp_def,sumData] using D

abbrev PositiveRationalOperands :=
  {p : BinaryRational × BinaryRational // 0<binaryValueLE p.1.denominator ∧ 0<binaryValueLE p.2.denominator}

noncomputable def rationalRegisterMultiply_polytime :
    TM2ComputableInPolyTime
      (fun p : PositiveRationalOperands => rationalOperandWords p.val.1 p.val.2)
      binaryRationalWord (fun p => (p.val.1.multiply p.val.2).1) := by
  let F := productFrame_polytime
  let G : TM2ComputableInPolyTime
      (fun p : PositiveRationalOperands => rationalOperandWords p.val.1 p.val.2)
      (fun p : PositiveRationalOperands => binaryRationalProductInput p.val.1 p.val.2) id := by
    refine {tm:=F.tm,inputAlphabet:=F.inputAlphabet,outputAlphabet:=F.outputAlphabet,time:=F.time,outputsFun:=?_}
    intro p
    have h := F.outputsFun (rationalOperandWords p.val.1 p.val.2)
    have he : headerWord ((rationalOperandWords p.val.1 p.val.2).map Sum.inl++
        (productData (rationalOperandWords p.val.1 p.val.2)).map Sum.inr)=binaryRationalProductInput p.val.1 p.val.2 := by
      rw [headerWord_exact]
      simp only [productData,operandColumns_exact,rationalBits,ite_true,ite_false,Bool.false_eq_true,
        List.map_append,List.map_map,binaryRationalProductInput]
    simpa only [he,id] using h
  let H := machineComposition_polytime G binaryRationalMultiply_polytime (Sum.inr (false,false) : RationalProductLetter)
  exact H

noncomputable def rationalRegisterAdd_polytime :
    TM2ComputableInPolyTime
      (fun p : PositiveRationalOperands => rationalOperandWords p.val.1 p.val.2)
      binaryRationalWord (fun p => (p.val.1.add p.val.2).1) := by
  let F := sumFrame_polytime
  let G : TM2ComputableInPolyTime
      (fun p : PositiveRationalOperands => rationalOperandWords p.val.1 p.val.2)
      (fun p : PositiveRationalOperands => binaryRationalSumInput p.val.1 p.val.2) id := by
    refine {tm:=F.tm,inputAlphabet:=F.inputAlphabet,outputAlphabet:=F.outputAlphabet,time:=F.time,outputsFun:=?_}
    intro p
    have h := F.outputsFun (rationalOperandWords p.val.1 p.val.2)
    have he : headerWord ((rationalOperandWords p.val.1 p.val.2).map Sum.inl++
        (sumData (rationalOperandWords p.val.1 p.val.2)).map Sum.inr)=binaryRationalSumInput p.val.1 p.val.2 := by
      rw [headerWord_exact]
      simp only [sumData,operandColumns_exact,rationalBits,ite_true,ite_false,Bool.false_eq_true,
        transpose_pad,List.map_append,List.map_map,List.append_assoc,binaryRationalSumInput,Function.comp_def]
    simpa only [he,id] using h
  let H := machineComposition_polytime G binaryRationalAdd_polytime (Sum.inr (false,false) : RationalSumLetter)
  exact H

end QMA1D

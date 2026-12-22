import QMA1D.BinaryExpressionHelpers
import QMA1D.RationalOperandUnaryEncoding
import QMA1D.RationalExpressionProgram

/-! Obtain natural ceilings from the signed floor machine. -/

namespace QMA1D

open Turing BinaryRationalExpression

private def naturalCeilScan (active : Bool) : RationalWordLetter → Bool × Option RationalWordLetter
  | .inr s => (s,some (.inr false))
  | .inl (.inl b) => (active,if active then some (.inl (.inl b)) else none)
  | .inl (.inr b) => (active,some (.inl (.inr b)))

private def naturalCeilWord (xs : List RationalWordLetter) : List RationalWordLetter :=
  columnScan naturalCeilScan (fun _ => []) false xs

private theorem naturalCeilScan_den (bs : List Bool) (a : Bool) :
    columnScan naturalCeilScan (fun _ => []) a
      (bs.map (fun b => .inl (.inr b)))=bs.map (fun b => .inl (.inr b)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change Sum.inl (Sum.inr b)::columnScan naturalCeilScan (fun _ => []) a
      (bs.map (fun b => .inl (.inr b)))=_
    rw [ih]
    rfl

private theorem naturalCeilScan_num (bs ds : List Bool) (a : Bool) :
    columnScan naturalCeilScan (fun _ => []) a
      (bs.map (fun b => .inl (.inl b))++ds.map (fun b => .inl (.inr b)))=
    (if a then bs else []).map (fun b => .inl (.inl b))++ds.map (fun b => .inl (.inr b)) := by
  induction bs with
  | nil => cases a <;> first | exact naturalCeilScan_den ds false | exact naturalCeilScan_den ds true
  | cons b bs ih => cases a <;> simp [List.map_cons,List.cons_append,columnScan,naturalCeilScan,ih]

private theorem naturalCeilWord_exact (q : BinaryRational) :
    naturalCeilWord (binaryRationalWord q.negate.floorRational.1)=binaryRationalWord (binaryNatCeilRational q).1 := by
  let s := q.negate.floor.1
  let numerator := s.magnitude.map (fun b => (Sum.inl (.inl b) : RationalWordLetter))
  let denominator : List RationalWordLetter := [.inl (.inr true)]
  have h : binaryRationalWord q.negate.floorRational.1=.inr s.negative::(numerator++denominator) := rfl
  rw [h,naturalCeilWord,columnScan]
  have he := naturalCeilScan_num s.magnitude [true] s.negative
  change _::columnScan naturalCeilScan (fun _ => []) s.negative (numerator++denominator)=_
  rw [show columnScan naturalCeilScan (fun _ => []) s.negative (numerator++denominator)=_ from he]
  cases hN : s.negative <;>
    simp [binaryRationalWord,binaryNatCeilRational,binaryNatCeil,← show s=q.negate.floor.1 from rfl,hN]

private noncomputable def naturalCeilWord_polytime :
    TM2ComputableInPolyTime (fun xs => xs) (fun ys => ys) naturalCeilWord := by
  let F := columnScanOptional_polytime false naturalCeilScan (fun _ => none) (.inr false)
  let G := machineComposition_polytime F (wordReverse_polytime (.inr false : RationalWordLetter)) (.inr false)
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro xs
  simpa only [Function.comp_def,Option.toList,List.reverse_reverse,naturalCeilWord,id] using G.outputsFun xs

abbrev PositiveRationalTape := {q : BinaryRational // 0<binaryValueLE q.denominator}

noncomputable def binaryNatCeilRational_polytime :
    TM2ComputableInPolyTime (fun q : PositiveRationalTape => binaryRationalWord q.val)
      binaryRationalWord (fun q => (binaryNatCeilRational q.val).1) := by
  let F := binaryRationalNegate_polytime
  let N : TM2ComputableInPolyTime (fun q : PositiveRationalTape => binaryRationalWord q.val)
      (fun q : PositiveRationalTape => binaryRationalWord q.val)
      (fun q => ⟨q.val.negate,q.property⟩) := by
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro q
    exact F.outputsFun q.val
  let A := machineComposition_polytime N rationalRegisterFloorWord_polytime (.inr false)
  let B : TM2ComputableInPolyTime binaryRationalWord (fun x : List RationalWordLetter => x)
      (fun q => naturalCeilWord (binaryRationalWord q)) := by
    let H := naturalCeilWord_polytime
    refine {toTM2ComputableAux:=H.toTM2ComputableAux,time:=H.time,outputsFun:=?_}
    intro q
    exact H.outputsFun (binaryRationalWord q)
  let G := machineComposition_polytime A B (.inr false)
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro q
  simpa only [Function.comp_def,id,naturalCeilWord_exact] using G.outputsFun q

/-- Evaluate a lowered expression and round its value up to a natural number,
with zero as the result for a negative ceiling. -/
noncomputable def rationalExpressionRunCeil_polytime (r : ℕ) :
    TM2ComputableInPolyTime (rationalExpressionProgramEncoding (r := r)) binaryRationalWord
      (fun p => p.expression.runCeil.1) := by
  let A := rationalExpressionProgram_polytime r
  let F : TM2ComputableInPolyTime (rationalExpressionProgramEncoding (r := r))
      (fun q : PositiveRationalTape => binaryRationalWord q.val)
      (fun p => ⟨p.expression.run.1,((p.expression.run_exact p.literalWidth p.literalsFit).1).2.2.1⟩) := by
    refine {toTM2ComputableAux:=A.toTM2ComputableAux,time:=A.time,outputsFun:=A.outputsFun}
  let G := machineComposition_polytime F binaryNatCeilRational_polytime (.inr false)
  exact G

end QMA1D

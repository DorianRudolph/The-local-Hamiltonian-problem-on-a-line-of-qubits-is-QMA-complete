import QMA1D.BinaryNaturalCeilingMachine

/-! On tape, compute a ceiling, subtract one, and count the canonical bits. -/

namespace QMA1D

open Turing

private def magnitudeLetter : RationalWordLetter → Option (Bool ⊕ Bool)
  | .inl (.inl b) => some (.inl b)
  | _ => none

private theorem magnitudeLetter_exact (q : BinaryRational) :
    (binaryRationalWord q).filterMap magnitudeLetter=q.numerator.magnitude.map Sum.inl := by
  simp only [binaryRationalWord,List.filterMap_cons,List.filterMap_append,List.filterMap_map,Function.comp_def,
    magnitudeLetter,List.filterMap_none,List.filterMap_eq_map',List.append_nil]

private def exponentColumns (q : BinaryRational) : List (Bool × Bool) :=
  binaryPadColumns q.numerator.magnitude [true]

private noncomputable def exponentColumns_polytime :
    TM2ComputableInPolyTime binaryRationalWord (fun xs : List (Bool × Bool) => xs) exponentColumns := by
  let A := wordFilterMap_polytime magnitudeLetter (.inl false)
  let B := machineComposition_polytime A (wordAppendOne_polytime (Sum.inr true : Bool ⊕ Bool)) (.inl false)
  let G := machineComposition_polytime B (taggedPadZip_polytime false false) (.inl false)
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  have he : taggedPadZip false false (p.numerator.magnitude.map Sum.inl++[Sum.inr true])=exponentColumns p := by
    change taggedPadZip false false (p.numerator.magnitude.map Sum.inl++([true] : List Bool).map Sum.inr)=_
    rw [taggedPadZip,taggedLeft_concat,taggedRight_concat,padZip_binary]
    rfl
  simpa only [Function.comp_def,id,magnitudeLetter_exact,he] using G.outputsFun (binaryRationalWord p)

private def borrowScan (active : Option Bool) (x : Bool) : Option Bool × Option Bool :=
  match active with
  | none => (some (!x),none)
  | some yes => (active,if yes then some x else none)

private theorem borrowScan_exact (xs : List Bool) (active : Bool) :
    columnScan borrowScan (fun _ => []) (some active) xs=if active then xs else [] := by
  induction xs with
  | nil => cases active <;> rfl
  | cons a xs ih => cases active <;> simp [columnScan,borrowScan,ih]

private def readBorrow (xs : List Bool) : List Bool :=
  (columnScan borrowScan (fun _ => []) none xs).reverse

private noncomputable def readBorrow_polytime :
    TM2ComputableInPolyTime (fun xs => xs) (fun ys => ys) readBorrow :=
  columnScanOptional_polytime none borrowScan (fun _ => none) false

private theorem readBorrow_subtraction (xs : List (Bool × Bool)) :
    readBorrow (binarySubtractionColumnsWord xs)=
      if (binarySubtractColumns false xs).2 then [] else (binarySubtractColumns false xs).1 := by
  unfold readBorrow binarySubtractionColumnsWord
  rw [List.reverse_append]
  simp only [List.reverse_singleton,List.singleton_append,columnScan,borrowScan,Option.toList,List.nil_append,
    borrowScan_exact]
  cases (binarySubtractColumns false xs).2 <;> simp

private noncomputable def readBitCount_polytime :
    TM2ComputableInPolyTime (fun xs : List Bool => xs) (fun n => List.replicate n ()) List.length := by
  let G := wordFilterMap_polytime (fun _ : Bool => some ()) ()
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro xs
  have he : xs.filterMap (fun _ => some ())=List.replicate xs.length () := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [List.filterMap_cons,ih,List.length_cons,List.replicate_succ]
  simpa only [he,id] using G.outputsFun xs

/-- Compute the dyadic exponent by the same subtraction and canonicalization
as the binary evaluator, and return a unary exponent. -/
noncomputable def binaryCeilDyadicExponent_polytime :
    TM2ComputableInPolyTime (fun q : PositiveRationalTape => binaryRationalWord q.val)
      (fun n => List.replicate n ()) (fun q => (binaryCeilDyadicExponent q.val).1) := by
  let A := machineComposition_polytime binaryNatCeilRational_polytime exponentColumns_polytime (.inr false)
  let B := machineComposition_polytime A binarySubtractionColumns_polytime (false,false)
  let C := machineComposition_polytime B readBorrow_polytime false
  let D := machineComposition_polytime C binaryCanonicalWord_polytime false
  let G := machineComposition_polytime D readBitCount_polytime false
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  have h := G.outputsFun p
  have he : (binaryCanonicalWord (readBorrow
      (binarySubtractionColumnsWord (exponentColumns (binaryNatCeilRational p.val).1)))).length=
        (binaryCeilDyadicExponent p.val).1 := by
    rw [readBorrow_subtraction]
    let d := binarySubtractColumns false (binaryPadColumns (binaryNatCeil p.val).1 [true])
    change (binaryCanonicalWord (if d.2 then [] else d.1)).length=(if d.2 then 0 else (binaryCanonicalWord d.1).length)
    cases d.2 <;> rfl
  simpa only [Function.comp_def,he] using h

end QMA1D

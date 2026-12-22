import QMA1D.BinaryRationalUnaryMachine
import QMA1D.BinaryRationalFloorMachine

/-! Feed the unary rational primitives directly from the common register
encoding. -/

namespace QMA1D

open Turing

private def operandParts : RationalWordLetter → Option (Bool ⊕ Bool) :=
  Sum.elim some (fun _ => none)

private theorem operandParts_exact (q : BinaryRational) :
    (binaryRationalWord q).filterMap operandParts=
      q.numerator.magnitude.map Sum.inl++q.denominator.map Sum.inr := by
  simp only [binaryRationalWord,List.filterMap_cons,List.filterMap_append,List.filterMap_map,Function.comp_def,
    operandParts,Sum.elim_inr,Sum.elim_inl,List.filterMap_eq_map']

private def floorHeaderLetter : RationalWordLetter ⊕ (Bool × Bool) → Option RationalFloorLetter
  | .inl (.inr s) => some (.inl s)
  | .inl (.inl _) => none
  | .inr p => some (.inr p)

private def floorFrame (xs : List RationalWordLetter) : List RationalFloorLetter :=
  (xs.map Sum.inl++(taggedPadZip false false (xs.filterMap operandParts)).map Sum.inr).filterMap floorHeaderLetter

private noncomputable def floorFrame_polytime :
    TM2ComputableInPolyTime (fun xs : List RationalWordLetter => xs) (fun ys : List RationalFloorLetter => ys)
      floorFrame := by
  let A := machineComposition_polytime (wordFilterMap_polytime operandParts (.inl false))
    (taggedPadZip_polytime false false) (.inl false)
  let B := machineKeepInput_polytime A (.inr false) (false,false)
  let C := machineComposition_polytime B (wordFilterMap_polytime floorHeaderLetter (.inl false)) (.inr (false,false))
  exact C

private theorem floorFrame_exact (q : BinaryRational) :
    floorFrame (binaryRationalWord q)=binaryRationalFloorInput q := by
  rw [floorFrame,operandParts_exact,taggedPadZip,taggedLeft_concat,taggedRight_concat,padZip_binary]
  simp only [binaryRationalWord,List.map_cons,List.map_append,List.map_map,List.filterMap_cons,List.filterMap_append,
    List.filterMap_map,Function.comp_def,floorHeaderLetter,List.filterMap_none,List.nil_append,List.filterMap_eq_map',
    List.singleton_append,binaryRationalFloorInput]

noncomputable def rationalRegisterFloorWord_polytime :
    TM2ComputableInPolyTime (fun q : {q : BinaryRational // 0<binaryValueLE q.denominator} => binaryRationalWord q.val)
      binaryRationalWord (fun q => q.val.floorRational.1) := by
  let F := floorFrame_polytime
  let G : TM2ComputableInPolyTime (fun q : {q : BinaryRational // 0<binaryValueLE q.denominator} => binaryRationalWord q.val)
      (fun q => binaryRationalFloorInput q.val) id := by
    refine {tm:=F.tm,inputAlphabet:=F.inputAlphabet,outputAlphabet:=F.outputAlphabet,time:=F.time,outputsFun:=?_}
    intro q
    simpa only [floorFrame_exact,id] using F.outputsFun (binaryRationalWord q.val)
  let H := machineComposition_polytime G binaryRationalFloor_polytime (Sum.inl false : RationalFloorLetter)
  exact H

private def swapResidual (xs : List RationalWordLetter) : List (Bool ⊕ Bool) :=
  ((xs.filterMap operandParts).map Sum.swap)

private def restoreResidual (xs : List (Bool ⊕ Bool)) : List (Bool ⊕ Bool) :=
  (taggedLeft xs).map Sum.inl++(taggedRight xs).map Sum.inr

private def reciprocalHeaderLetter : RationalWordLetter ⊕ (Bool ⊕ Bool) → Option RationalWordLetter
  | .inl (.inr s) => some (.inr s)
  | .inl (.inl _) => none
  | .inr p => some (.inl p)

private def reciprocalFrame (xs : List RationalWordLetter) : List RationalWordLetter :=
  (xs.map Sum.inl++(restoreResidual (swapResidual xs)).map Sum.inr).filterMap reciprocalHeaderLetter

private noncomputable def reciprocalFrame_polytime :
    TM2ComputableInPolyTime (fun xs : List RationalWordLetter => xs) (fun ys : List RationalWordLetter => ys)
      reciprocalFrame := by
  let A := wordFilterMap_polytime (fun x => (operandParts x).map Sum.swap) (.inl false)
  let I := idComputableInPolyTime (fun xs : List Bool => xs)
  let B := machineTaggedMap_polytime I I false false false false
  let C := machineComposition_polytime A B (.inl false)
  let D := machineKeepInput_polytime C (.inr false) (.inl false)
  let E := machineComposition_polytime D (wordFilterMap_polytime reciprocalHeaderLetter (.inr false)) (.inr (.inl false))
  refine {tm:=E.tm,inputAlphabet:=E.inputAlphabet,outputAlphabet:=E.outputAlphabet,time:=E.time,outputsFun:=?_}
  intro xs
  have he : xs.filterMap (fun x => (operandParts x).map Sum.swap)=swapResidual xs := by
    unfold swapResidual
    rw [List.map_filterMap]
  simpa only [Function.comp_def,id,he,reciprocalFrame,restoreResidual] using E.outputsFun xs

private theorem reciprocalFrame_exact (q : BinaryRational) :
    reciprocalFrame (binaryRationalWord q)=binaryRationalReciprocalInput q := by
  have he : swapResidual (binaryRationalWord q)=q.numerator.magnitude.map Sum.inr++q.denominator.map Sum.inl := by
    simp only [swapResidual,operandParts_exact,List.map_append,List.map_map,Function.comp_def,Sum.swap_inl,Sum.swap_inr]
  have hL : taggedLeft (swapResidual (binaryRationalWord q))=q.denominator := by
    rw [he]
    simp only [taggedLeft,List.filterMap_append,List.filterMap_map,Function.comp_def,Sum.elim_inl,Sum.elim_inr,
      List.filterMap_none,List.nil_append]
    simp
  have hR : taggedRight (swapResidual (binaryRationalWord q))=q.numerator.magnitude := by
    rw [he]
    simp only [taggedRight,List.filterMap_append,List.filterMap_map,Function.comp_def,Sum.elim_inl,Sum.elim_inr,
      List.filterMap_none,List.append_nil]
    simp
  rw [reciprocalFrame,restoreResidual,hL,hR]
  simp only [binaryRationalWord,List.map_cons,List.map_append,List.map_map,List.filterMap_cons,List.filterMap_append,
    List.filterMap_map,Function.comp_def,reciprocalHeaderLetter,List.filterMap_none,List.nil_append,List.filterMap_eq_map',
    List.singleton_append,binaryRationalReciprocalInput]

noncomputable def rationalRegisterReciprocalWord_polytime :
    TM2ComputableInPolyTime binaryRationalWord binaryRationalWord (fun q => q.reciprocal.1) := by
  let F := reciprocalFrame_polytime
  let G : TM2ComputableInPolyTime binaryRationalWord binaryRationalReciprocalInput id := by
    refine {tm:=F.tm,inputAlphabet:=F.inputAlphabet,outputAlphabet:=F.outputAlphabet,time:=F.time,outputsFun:=?_}
    intro q
    simpa only [reciprocalFrame_exact,id] using F.outputsFun (binaryRationalWord q)
  let H := machineComposition_polytime G binaryRationalReciprocal_polytime (.inr false)
  exact H

end QMA1D

import QMA1D.BinaryRationalSquareRoot
import QMA1D.BinaryRationalAddMachine
import QMA1D.RationalTapeArithmetic
import QMA1D.TuringMachineWordExpand

/-! Dyadic rational square root on tape: divide the shifted numerator, group
the quotient bits, take an integer square root, and normalize. -/

namespace QMA1D

open Turing

private def groupStep (pending : Option Bool) (b : Bool) : Option Bool × Option (Bool × Bool) :=
  match pending with
  | none => (some b,none)
  | some a => (none,some (a,b))

private def groupEnd (pending : Option Bool) : Option (Bool × Bool) :=
  pending.map (fun b => (b,false))

private theorem groupStep_exact (xs : List Bool) :
    columnScan groupStep (fun s => (groupEnd s).toList) none xs=binaryGroupPairs xs := by
  match xs with
  | [] => rfl
  | [b] => rfl
  | a::b::xs =>
    change (a,b)::columnScan groupStep (fun s => (groupEnd s).toList) none xs=(a,b)::binaryGroupPairs xs
    rw [groupStep_exact xs]

/-- Consecutive least-significant-first bits are grouped into base-four digits. -/
noncomputable def binaryGroupPairs_polytime :
    TM2ComputableInPolyTime (fun xs => xs) (fun ys => ys) binaryGroupPairs := by
  let F := columnScanOptional_polytime none groupStep groupEnd (false,false)
  let G := machineComposition_polytime F (wordReverse_polytime (false,false)) (false,false)
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro xs
  simpa only [Function.comp_def,List.reverse_reverse,groupStep_exact,id] using G.outputsFun xs

structure DyadicSquareRootTapeInput where
  coefficient : BinaryRational
  precision : ℕ
  positiveDenominator : 0<binaryValueLE coefficient.denominator

private abbrev RootLetter := (Bool ⊕ Bool) ⊕ Bool

def binaryRationalSqrtDyadicInput (p : DyadicSquareRootTapeInput) : List RootLetter :=
  let numerator := List.replicate (2*p.precision) false++p.coefficient.numerator.magnitude
  (numerator.map Sum.inl++p.coefficient.denominator.map Sum.inr).map Sum.inl++
    (binaryTwoPower p.precision).numerator.magnitude.map Sum.inr

private def rootFromColumns (xs : List RootLetter) : List Bool :=
  binarySquareRootDigits (binaryGroupPairs
    (binaryDivisionQuotientWord (taggedPadZip false false (taggedLeft xs))))

private noncomputable def rootFromColumns_polytime :
    TM2ComputableInPolyTime (fun xs => xs) (fun ys => ys) rootFromColumns := by
  let A := wordFilterMap_polytime (Sum.elim (some : (Bool ⊕ Bool) → Option (Bool ⊕ Bool)) (fun _ : Bool => none)) (Sum.inl false)
  let B := machineComposition_polytime A (taggedPadZip_polytime false false) (Sum.inl false)
  let C := machineComposition_polytime B binaryDivisionQuotientWord_polytime (false,false)
  let D := machineComposition_polytime C binaryGroupPairs_polytime false
  exact machineComposition_polytime D binarySquareRootDigits_polytime (false,false)

private def rootNumeratorOrDenominator (a : Bool ⊕ Bool) : RationalWordLetter := .inl a

private def rootRawWord (xs : List RootLetter) : List RationalWordLetter :=
  .inr false::((rootFromColumns xs).map Sum.inl++(taggedRight xs).map Sum.inr).map rootNumeratorOrDenominator

private noncomputable def rootRawWord_polytime :
    TM2ComputableInPolyTime (fun xs => xs) (fun ys => ys) rootRawWord := by
  let A := wordFilterMap_polytime (Sum.elim (fun _ : Bool ⊕ Bool => none) some) false
  let B := machineFanout_polytime rootFromColumns_polytime A (.inr false) false false
  let C := wordFilterMap_polytime (some ∘ rootNumeratorOrDenominator) (.inr false)
  let D := machineComposition_polytime (machineComposition_polytime B C (.inl false))
    (wordReverse_polytime (.inr false : RationalWordLetter)) (.inr false)
  let E := machineComposition_polytime D (wordAppendOne_polytime (.inr false : RationalWordLetter)) (.inr false)
  let F := machineComposition_polytime E (wordReverse_polytime (.inr false : RationalWordLetter)) (.inr false)
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro xs
  simpa [rootRawWord,taggedRight,Function.comp_def,List.filterMap_eq_map'] using F.outputsFun xs

private theorem normalizeSameMagnitude (a b d : List Bool) (ha : binaryValueLE a=binaryValueLE b)
    (hd : 0<binaryValueLE d) :
    (⟨⟨false,a⟩,d⟩ : BinaryRational).normalize.1=(⟨⟨false,b⟩,d⟩ : BinaryRational).normalize.1 := by
  have h₁ := binaryRationalNormalize_values a d hd
  have h₂ := binaryRationalNormalize_values b d hd
  dsimp only at h₁ h₂
  rw [ha] at h₁
  have hn := binaryCanonicalWord_eq_of_value _ _ (h₁.1.trans h₂.1.symm)
  have he := binaryCanonicalWord_eq_of_value _ _ (h₁.2.trans h₂.2.symm)
  simp only [BinaryRational.normalize,hn,he]

private theorem rootRawWord_exact (p : DyadicSquareRootTapeInput) :
    normalizeRationalWord (rootRawWord (binaryRationalSqrtDyadicInput p))=
      binaryRationalWord (binaryRationalSqrtDyadic p.coefficient p.precision).1 := by
  let x := p.coefficient
  let shifted := List.replicate (2*p.precision) false++x.numerator.magnitude
  let d := (binaryTwoPower p.precision).numerator.magnitude
  let col := binaryPadColumns shifted x.denominator
  let a := (binarySquareRoot (binaryGroupPairs (binaryDivisionQuotientWord col))).root
  let b := (binarySquareRoot (binaryGroupPairs (binaryDivideColumns x.denominator shifted).quotient)).root
  have hc : taggedPadZip false false (shifted.map Sum.inl++x.denominator.map Sum.inr)=col := by
    rw [taggedPadZip,taggedLeft_concat,taggedRight_concat,padZip_binary]
  have hRaw : rootRawWord (binaryRationalSqrtDyadicInput p)=binaryRationalWord ⟨⟨false,a⟩,d⟩ := by
    have hTape : binaryRationalSqrtDyadicInput p=
        (shifted.map Sum.inl++x.denominator.map Sum.inr).map Sum.inl++d.map Sum.inr := rfl
    rw [hTape,rootRawWord,rootFromColumns,taggedLeft_concat,taggedRight_concat,hc]
    simp only [binaryRationalWord,a,binarySquareRootDigits,List.map_append,List.map_map,
      Function.comp_def,rootNumeratorOrDenominator]
  have hP := binaryPadColumns_value shifted x.denominator
  have hp : 0<binaryValueLE (col.map Prod.snd) := hP.2.symm ▸ p.positiveDenominator
  have hQ : binaryValueLE (binaryDivisionQuotientWord col)=
      binaryValueLE (binaryDivideColumns x.denominator shifted).quotient := by
    change binaryValueLE (binaryDivideColumns (col.map Prod.snd) (col.map Prod.fst)).quotient=_
    rw [binaryDivision_quotient _ _ hp,binaryDivision_quotient _ _ p.positiveDenominator,hP.1,hP.2]
  have ha : binaryValueLE a=binaryValueLE b := by
    change binaryValueLE (binarySquareRoot (binaryGroupPairs (binaryDivisionQuotientWord col))).root=
      binaryValueLE (binarySquareRoot (binaryGroupPairs (binaryDivideColumns x.denominator shifted).quotient)).root
    simp only [binarySquareRoot_exact,binaryGroupPairs_value,hQ]
  have hd : 0<binaryValueLE d := by
    change 0<binaryValueLE (List.replicate p.precision false++[true])
    rw [binaryTwoPower_word_value]
    positivity
  rw [hRaw,normalizeRationalWord_exact _ hd,normalizeSameMagnitude a b d ha hd]
  rfl

/-- The arithmetic used for HNN's dyadic gate entries has an exact polynomial
time tape implementation, including normalization of the resulting rational. -/
noncomputable def binaryRationalSqrtDyadic_polytime :
    TM2ComputableInPolyTime binaryRationalSqrtDyadicInput binaryRationalWord
      (fun p => (binaryRationalSqrtDyadic p.coefficient p.precision).1) := by
  let F := machineComposition_polytime rootRawWord_polytime normalizeRationalWord_polytime (.inr false)
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,id,rootRawWord_exact] using F.outputsFun (binaryRationalSqrtDyadicInput p)

abbrev RawDyadicRootLetter := RationalWordLetter ⊕ Unit

def binaryRawDyadicRootTape (p : DyadicSquareRootTapeInput) : List RawDyadicRootLetter :=
  (binaryRationalWord p.coefficient).map Sum.inl++List.replicate p.precision (.inr ())

private def shiftRootPrefix : RawDyadicRootLetter → Option RootLetter × Option RootLetter
  | .inr _ => (some (.inl (.inl false)),some (.inl (.inl false)))
  | _ => (none,none)

private def rootNumeratorCell : RawDyadicRootLetter → Option RootLetter
  | .inl (.inl (.inl b)) => some (.inl (.inl b))
  | _ => none

private def rootDenominatorCell : RawDyadicRootLetter → Option RootLetter
  | .inl (.inl (.inr b)) => some (.inl (.inr b))
  | _ => none

private def rootMeshCell : RawDyadicRootLetter → Option RootLetter
  | .inr _ => some (.inr false)
  | _ => none

private theorem rawDyadicRootPrefix_exact (p : DyadicSquareRootTapeInput) :
    (binaryRawDyadicRootTape p).flatMap (fun x => (shiftRootPrefix x).1.toList++(shiftRootPrefix x).2.toList)=
      List.replicate (2*p.precision) (.inl (.inl false)) := by
  have he (xs : List RationalWordLetter) :
      ((xs.map (Sum.inl : RationalWordLetter → RawDyadicRootLetter)).flatMap
        (fun x => (shiftRootPrefix x).1.toList++(shiftRootPrefix x).2.toList))=[] := by
    induction xs with
    | nil => rfl
    | cons a xs ih => exact ih
  have hn (n : ℕ) :
      (List.replicate n (.inr () : RawDyadicRootLetter)).flatMap
        (fun x => (shiftRootPrefix x).1.toList++(shiftRootPrefix x).2.toList)=
      List.replicate (2*n) (.inl (.inl false)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,List.flatMap_cons,ih,show 2*(n+1)=2*n+2 by omega,List.replicate_succ,List.replicate_succ]
      rfl
  rw [binaryRawDyadicRootTape,List.flatMap_append,he,List.nil_append,hn]

private theorem rawDyadicRootNumerator_exact (p : DyadicSquareRootTapeInput) :
    (binaryRawDyadicRootTape p).filterMap rootNumeratorCell=
      p.coefficient.numerator.magnitude.map (fun b => .inl (.inl b)) := by
  simp only [binaryRawDyadicRootTape,binaryRationalWord,List.map_append,List.map_map,List.map_cons,List.filterMap_append,
    List.filterMap_map,List.filterMap_replicate,List.filterMap_cons,Function.comp_def,rootNumeratorCell,
    List.filterMap_none,List.filterMap_eq_map',List.append_nil,List.nil_append]

private theorem rawDyadicRootDenominator_exact (p : DyadicSquareRootTapeInput) :
    (binaryRawDyadicRootTape p).filterMap rootDenominatorCell=
      p.coefficient.denominator.map (fun b => .inl (.inr b)) := by
  simp only [binaryRawDyadicRootTape,binaryRationalWord,List.map_append,List.map_map,List.map_cons,List.filterMap_append,
    List.filterMap_map,List.filterMap_replicate,List.filterMap_cons,Function.comp_def,rootDenominatorCell,
    List.filterMap_none,List.filterMap_eq_map',List.nil_append,List.append_nil]

private theorem rawDyadicRootMesh_exact (p : DyadicSquareRootTapeInput) :
    (binaryRawDyadicRootTape p).filterMap rootMeshCell=List.replicate p.precision (.inr false) := by
  simp only [binaryRawDyadicRootTape,List.filterMap_append,List.filterMap_map,List.filterMap_replicate,
    Function.comp_def,rootMeshCell,List.filterMap_none,List.nil_append]

/-- Generate the shifted numerator and dyadic denominator directly from
the rational coefficient and unary precision. -/
noncomputable def binaryRawDyadicRootPrepare_polytime :
    TM2ComputableInPolyTime binaryRawDyadicRootTape binaryRationalSqrtDyadicInput id := by
  let z : RootLetter := .inr false
  let A := wordExpandTwo_polytime shiftRootPrefix z
  let B := wordFilterMap_polytime rootNumeratorCell z
  let C := wordFilterMap_polytime rootDenominatorCell z
  let D := machineComposition_polytime (wordFilterMap_polytime rootMeshCell z) (wordAppendOne_polytime (.inr true : RootLetter)) z
  let F := machineCollect_polytime (machineCollect_polytime (machineCollect_polytime A B (.inr ()) z) C (.inr ()) z) D (.inr ()) z
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have he : binaryRationalSqrtDyadicInput p=
      List.replicate (2*p.precision) (.inl (.inl false))++
        p.coefficient.numerator.magnitude.map (fun b => .inl (.inl b))++
        p.coefficient.denominator.map (fun b => .inl (.inr b))++
        (List.replicate p.precision (.inr false)++[.inr true]) := by
    simp only [binaryRationalSqrtDyadicInput,binaryTwoPower,List.map_append,List.map_replicate,List.map_map,
      Function.comp_def,List.map_cons,List.map_nil,List.append_assoc]
  simpa only [Function.comp_def,id,rawDyadicRootPrefix_exact,rawDyadicRootNumerator_exact,rawDyadicRootDenominator_exact,
    rawDyadicRootMesh_exact,he] using F.outputsFun (binaryRawDyadicRootTape p)

/-- Evaluate a dyadic square root from the original rational word and
precision, including the preparation of the division tape. -/
noncomputable def binaryRawDyadicRoot_polytime :
    TM2ComputableInPolyTime binaryRawDyadicRootTape binaryRationalWord
      (fun p => (binaryRationalSqrtDyadic p.coefficient p.precision).1) := by
  let F := machineComposition_polytime binaryRawDyadicRootPrepare_polytime binaryRationalSqrtDyadic_polytime (.inr false)
  exact F

end QMA1D

import QMA1D.SelectorComparisonSchedule
import QMA1D.IndexPayloadMachine

/-! Emit the reversible comparisons from their register dimensions and boundary bits. -/

namespace QMA1D

open Turing

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

structure SelectorComparisonInput where
  width : ℕ
  base : ℕ
  bits : List Bool

private abbrev CompareColumn := Unit ⊕ Bool
private abbrev CompareField := Fin 3
private abbrev CompareCell := CompareColumn ⊕ CompareField

private def comparisonHeader (w b n : ℕ) : List CompareField :=
  List.replicate w 0++List.replicate b 1++List.replicate n 2

def selectorComparisonInputWord (p : SelectorComparisonInput) : List (Bool ⊕ Option Bool) :=
  rowFrameTaggedEncoding (List.replicate p.width false++List.replicate p.base true,p.bits.map (fun b => [b]))

private abbrev CompareRow := (ℕ × ℕ × ℕ) × (Bool × ℕ)

private def compareRowWord (p : CompareRow) : List CompareCell :=
  framedRow (comparisonHeader p.1.1 p.1.2.1 p.1.2.2) (framedRow [p.2.1] (unaryRationalWord p.2.2))

private def keepCompareBits (c : Bool ⊕ Option Bool) : Option (Option Bool) :=
  Sum.elim (fun _ => none) some c

private noncomputable def comparisonHeader_polytime :
    TM2ComputableInPolyTime selectorComparisonInputWord id
      (fun p => comparisonHeader p.width p.base p.bits.length) := by
  let cells (side : Bool) : Bool ⊕ Option Bool → Option CompareField
    | .inl b => if b=side then some (if side then 1 else 0) else none
    | .inr _ => none
  let last : Bool ⊕ Option Bool → Option CompareField
    | .inr none => some 2
    | _ => none
  let L := wordFilterMap_polytime (cells false) 0
  let M := wordFilterMap_polytime (cells true) 0
  let R := wordFilterMap_polytime last 0
  have hd (bs : List Bool) :
      ((encodedRows id (bs.map (fun b => [b]))).map (Sum.inr : Option Bool → Bool ⊕ Option Bool)).filterMap last =
        List.replicate bs.length 2 := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      simpa only [encodedRows,List.map_cons,List.flatMap_cons,id,List.map_append,List.map_nil,List.append_nil,
        List.filterMap_append,List.filterMap_cons,List.filterMap_nil,last,List.nil_append,List.singleton_append,
        List.length_cons,List.replicate_succ] using congrArg (2::·) ih
  let T := machineCollect_polytime L (machineCollect_polytime M R (.inl false) 0) (.inl false) 0
  refine {toTM2ComputableAux:=T.toTM2ComputableAux,time:=T.time,outputsFun:=?_}
  intro p
  have h := T.outputsFun (selectorComparisonInputWord p)
  simp only [selectorComparisonInputWord,rowFrameTaggedEncoding,List.map_append,List.filterMap_append,
    List.map_replicate,List.filterMap_replicate,cells,last,ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false,
    List.filterMap_map,Function.comp_def,List.filterMap_none,List.nil_append,List.append_nil,id] at h
  have hh := hd p.bits
  simp only [List.filterMap_map,Function.comp_def,last] at hh
  simpa only [selectorComparisonInputWord,rowFrameTaggedEncoding,List.map_append,List.map_replicate,
    comparisonHeader,hh,List.append_assoc,List.map_replicate,List.map_append,id] using h

private theorem selectorIndexBits (bits : List Bool) (start : ℕ) :
    ((bits.map (fun b => [b])).zipIdx start).map (fun r => framedRow r.1 (unaryRationalWord r.2)) =
      (bits.zipIdx start).map (fun r => framedRow [r.1] (unaryRationalWord r.2)) := by
  induction bits generalizing start with
  | nil => rfl
  | cons b bits ih => simp only [List.map_cons,List.zipIdx_cons,ih]

private noncomputable def comparisonCells_polytime :
    TM2ComputableInPolyTime selectorComparisonInputWord (encodedRows compareRowWord)
      (fun p => p.bits.zipIdx.map (fun r => ((p.width,p.base,p.bits.length),r))) := by
  let F := wordFilterMap_polytime keepCompareBits none
  let S : TM2ComputableInPolyTime selectorComparisonInputWord (encodedRows id)
      (fun p => p.bits.map (fun b => [b])) := by
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    have h := F.outputsFun (selectorComparisonInputWord p)
    change TM2OutputsInTime F.tm _ (some ((taggedRight (selectorComparisonInputWord p)).map _)) _ at h
    rw [selectorComparisonInputWord,rowFrameTaggedEncoding,taggedRight_concat] at h
    exact h
  let T := machineComposition_polytime S (machineIndexPayloads_polytime false) none
  let J := machineEncodedFanout_polytime comparisonHeader_polytime T (.inl false) 0 none
  let K : TM2ComputableInPolyTime selectorComparisonInputWord rowFrameTaggedEncoding
      (fun p => (comparisonHeader p.width p.base p.bits.length,
        ((p.bits.map (fun b => [b])).zipIdx).map (fun r => framedRow r.1 (unaryRationalWord r.2)))) :=
    {toTM2ComputableAux:=J.toTM2ComputableAux,time:=J.time,outputsFun:=J.outputsFun}
  let U := machineComposition_polytime K (machineRowFrameTagged_polytime 0) (.inl 0)
  refine {toTM2ComputableAux:=U.toTM2ComputableAux,time:=U.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,selectorIndexBits,compareRowWord,encodedRows,List.flatMap_map,List.map_map,id]
    using U.outputsFun p

private noncomputable def compareField (j : CompareField) : UnaryTapeRoutine compareRowWord := by
  let pick : CompareCell → Option Unit
    | .inl _ => none
    | .inr a => if j=a then some () else none
  let val (p : CompareRow) := if j=0 then p.1.1 else if j=1 then p.1.2.1 else p.1.2.2
  exact .ofFilter val pick (fun p => by
    fin_cases j <;> simp [val,pick,compareRowWord,comparisonHeader,framedRow,List.filterMap_cons,
      List.filterMap_replicate,unaryRationalWord])

private noncomputable def compareIndex : UnaryTapeRoutine compareRowWord :=
  .ofFilter (fun p => p.2.2) (fun x => match x with | .inl (.inl _) => some () | _ => none) (fun p => by
    simp [compareRowWord,comparisonHeader,framedRow,unaryRationalWord,List.filterMap_cons,List.filterMap_replicate])

private noncomputable def compareBit_polytime :
    TM2ComputableInPolyTime compareRowWord (fun b => [b]) (fun p => p.2.1) := by
  let F := wordFilterMap_polytime (fun x : CompareCell => match x with | .inl (.inr b) => some b | _ => none) false
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  simpa [compareRowWord,comparisonHeader,framedRow,unaryRationalWord,List.filterMap_cons,List.filterMap_replicate]
    using F.outputsFun (compareRowWord p)

private def compareNegationCell (p : CompareRow) : List ReversibleBitGate :=
  selectorNegation (p.1.2.2-1-p.2.2) (p.1.2.1+2*p.2.2)

private def compareCombineCell (p : CompareRow) : List ReversibleBitGate :=
  let lo := p.1.2.1+2*(p.1.2.2-1)+1-2*p.2.2
  let prev := p.1.2.1+2*p.1.2.2+p.2.2
  selectorCombine p.2.1 lo prev (prev+1)

private noncomputable def comparisonRow_polytime (neg : Bool) :
    TM2ComputableInPolyTime compareRowWord id
      (fun p => encodedRows (reversibleControlWord p.1.1)
        (if neg then compareNegationCell p else compareCombineCell p)) := by
  let a : CompareCell := .inl (.inl ())
  let c := UnaryTapeRoutine.constant (encoding := compareRowWord)
  let add := UnaryTapeRoutine.add (encoding := compareRowWord) a
  let mul := UnaryTapeRoutine.mul (encoding := compareRowWord) a
  let w := compareField 0
  let b := compareField 1
  let n := compareField 2
  let i := compareIndex
  let copy (x y : UnaryTapeRoutine compareRowWord) := circuitTemplateRowOn_polytime a ReversibleOpcode.copy w ![x,y,c 0,c 0]
  let flip (x : UnaryTapeRoutine compareRowWord) := circuitTemplateRowOn_polytime a ReversibleOpcode.flip w ![x,w,c 0,c 0]
  let andGate (x y z : UnaryTapeRoutine compareRowWord) :=
    circuitTemplateRowOn_polytime a ReversibleOpcode.andInto w ![x,y,z,c 0]
  let join {f g : CompareRow → List (Option ReversibleControlLetter)}
      (F : TM2ComputableInPolyTime compareRowWord id f)
      (G : TM2ComputableInPolyTime compareRowWord id g) := machineCollect_polytime F G a none
  have hw (p : CompareRow) (k : Fin 4) (x y z t : UnaryTapeRoutine compareRowWord) :
      (![x,y,z,t] k).value p=![x.value p,y.value p,z.value p,t.value p] k := by
    fin_cases k <;> rfl
  have hCopy (w i j : ℕ) : reversibleControlWord w (.copy i j)=circuitTemplateWord w .copy ![i,j,0,0] := rfl
  have hFlip (w i : ℕ) : reversibleControlWord w (.flip i)=circuitTemplateWord w .flip ![i,w,0,0] := rfl
  have hAnd (w i j k : ℕ) : reversibleControlWord w (.andInto i j k)=circuitTemplateWord w .andInto ![i,j,k,0] := rfl
  cases neg
  · let lo := (add (add b (mul (c 2) n.pred)) (c 1)).sub a (mul (c 2) i)
    let prev := add (add b (mul (c 2) n)) i
    let out := add prev (c 1)
    let H := join (copy lo out) (copy prev out)
    let E := machineLiteralWord_polytime (encoding := compareRowWord) a (none : Option ReversibleControlLetter) []
    let G := machineChooseWord_polytime a none compareBit_polytime H E
    let F := join G (andGate lo prev out)
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    cases hb : p.2.1 <;> simpa only [hw,copy,andGate,lo,prev,out,w,b,n,i,c,add,mul,
      compareField,compareIndex,UnaryTapeRoutine.ofFilter,UnaryTapeRoutine.add_value,UnaryTapeRoutine.mul_value,
      UnaryTapeRoutine.pred_value,UnaryTapeRoutine.sub_value,UnaryTapeRoutine.constant_value,
      Nat.pred_eq_sub_one,show (1 : Fin 3)≠0 by decide,show (2 : Fin 3)≠0 by decide,show (2 : Fin 3)≠1 by decide,
      id,hb,ite_true,ite_false,Bool.false_eq_true,List.nil_append,List.append_nil,List.append_assoc,
      compareCombineCell,selectorCombine,encodedRows,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,hCopy,hAnd] using F.outputsFun p
  · let q := n.pred.sub a i
    let u := add b (mul (c 2) i)
    let v := add u (c 1)
    let F := join (copy q u) (join (copy u v) (flip v))
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    simpa only [join,hw,copy,flip,q,u,v,w,b,n,i,c,add,mul,
      compareField,compareIndex,UnaryTapeRoutine.ofFilter,UnaryTapeRoutine.add_value,UnaryTapeRoutine.mul_value,
      UnaryTapeRoutine.pred_value,UnaryTapeRoutine.sub_value,UnaryTapeRoutine.constant_value,
      Nat.pred_eq_sub_one,show (1 : Fin 3)≠0 by decide,show (2 : Fin 3)≠0 by decide,show (2 : Fin 3)≠1 by decide,
      id,ite_true,ite_false,List.append_nil,List.append_assoc,
      compareNegationCell,selectorNegation,encodedRows,List.flatMap_cons,List.flatMap_nil,hCopy,hFlip] using F.outputsFun p

/-- Compute the gates for a constant comparison from its generated bit
columns and register offsets. -/
noncomputable def selectorComparison_polytime :
    TM2ComputableInPolyTime selectorComparisonInputWord id
      (fun p => encodedRows (reversibleControlWord p.width)
        ((binaryLessThanConstantFormula p.bits).compileReversible p.base).gates) := by
  let neg := machineComposition_polytime comparisonCells_polytime (machineMapRows_polytime (comparisonRow_polytime true)
    (.inl (.inl ()))) none
  let combine := machineComposition_polytime comparisonCells_polytime (machineMapRows_polytime (comparisonRow_polytime false)
    (.inl (.inl ()))) none
  let F := machineCollect_polytime
    (machineComposition_polytime neg (machineFlattenWordRows_polytime none) none)
    (machineComposition_polytime combine (machineFlattenWordRows_polytime none) none) (.inl false) none
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have hn : (p.bits.zipIdx.flatMap fun r => compareNegationCell ((p.width,p.base,p.bits.length),r)) =
      selectorNegations 0 p.base p.bits.length := by
    rw [selectorNegations_indexed]
    have hIdx : (p.bits.zipIdx).map Prod.snd=List.range p.bits.length := by
      apply List.ext_getElem
      · simp
      · intro j hj hk
        simp only [List.getElem_map,List.getElem_zipIdx,List.getElem_range,Nat.zero_add]
    rw [← hIdx,List.flatMap_map]
    simp only [compareNegationCell,Nat.zero_add]
  have h := F.outputsFun p
  simp only [Function.comp_def,List.map_map,List.flatten_eq_flatMap,List.flatMap_map,ite_true,
    ite_false,Bool.false_eq_true,id] at h
  rw [compileSelectorComparison_schedule,← hn,selectorCombines_indexed]
  simpa only [encodedRows,List.flatMap_append,List.flatMap_assoc,compareCombineCell,id] using h

end QMA1D

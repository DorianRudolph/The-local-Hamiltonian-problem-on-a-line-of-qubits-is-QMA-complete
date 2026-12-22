import QMA1D.UnaryProgramMachine
import QMA1D.AcceptanceCounterSchedule

/-! Generate the acceptance counter from unary register dimensions. -/

namespace QMA1D

open Turing

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

structure CounterDimensions where
  width : ℕ
  repetitions : ℕ
  cutoff : ℕ
  trialWidth : ℕ
  readout : ℕ

private abbrev DimensionLetter := Fin 5

def CounterDimensions.word (p : CounterDimensions) : List DimensionLetter :=
  List.replicate p.width 0 ++ List.replicate p.repetitions 1 ++ List.replicate p.cutoff 2 ++
    List.replicate p.trialWidth 3 ++ List.replicate p.readout 4

def CounterDimensions.finalWidth (p : CounterDimensions) : ℕ :=
  if p.cutoff=0 ∨ p.repetitions<p.cutoff then p.width+1 else p.width+2+5*(p.repetitions*p.cutoff)

private abbrev CounterRow := CounterDimensions × ℕ
private abbrev CounterCell := CounterRow × ℕ
private abbrev RowLetter := Unit ⊕ DimensionLetter
private abbrev CellLetter := Unit ⊕ RowLetter

private def counterRowWord (p : CounterRow) : List RowLetter :=
  framedRow p.1.word (unaryRationalWord p.2)

private def counterCellWord (p : CounterCell) : List CellLetter :=
  framedRow (counterRowWord p.1) (unaryRationalWord p.2)

private def counterField (i : DimensionLetter) (s : CounterDimensions) : ℕ :=
  match i.val with
  | 0 => s.width
  | 1 => s.repetitions
  | 2 => s.cutoff
  | 3 => s.trialWidth
  | _ => s.readout

private theorem counterField_width (p : CounterDimensions) : counterField 0 p=p.width := rfl
private theorem counterField_rounds (p : CounterDimensions) : counterField 1 p=p.repetitions := rfl
private theorem counterField_cutoff (p : CounterDimensions) : counterField 2 p=p.cutoff := rfl
private theorem counterField_trial (p : CounterDimensions) : counterField 3 p=p.trialWidth := rfl
private theorem counterField_readout (p : CounterDimensions) : counterField 4 p=p.readout := rfl

private theorem filterCounterFields (i : DimensionLetter) (p : CounterDimensions) :
    p.word.filterMap (fun x => if x=i then some () else none)=unaryRationalWord (counterField i p) := by
  fin_cases i <;> simp [CounterDimensions.word,counterField,List.filterMap_append,unaryRationalWord]

private noncomputable def counterDimension (i : DimensionLetter) : UnaryTapeRoutine CounterDimensions.word :=
  .ofFilter (counterField i) (fun x => if x=i then some () else none) (filterCounterFields i)

private noncomputable def counterRowCutoff : UnaryTapeRoutine counterRowWord :=
  .ofFilter (fun p => p.1.cutoff) (Sum.elim (fun _ => none) (fun x => if x=2 then some () else none))
    (fun p => by
      simpa only [counterRowWord,framedRow,List.filterMap_append,List.filterMap_map,Function.comp_def,
        Sum.elim_inl,Sum.elim_inr,List.filterMap_none,List.nil_append] using
        (show p.1.word.filterMap (fun x => if x=2 then some () else none)=unaryRationalWord p.1.cutoff
          from filterCounterFields 2 p.1))

private noncomputable def counterCellDimension (i : DimensionLetter) : UnaryTapeRoutine counterCellWord :=
  .ofFilter (fun p => counterField i p.1.1)
    (Sum.elim (fun _ => none) (Sum.elim (fun _ => none) (fun x => if x=i then some () else none)))
    (fun p => by
      simpa only [counterCellWord,counterRowWord,framedRow,List.filterMap_append,List.filterMap_map,Function.comp_def,
        Sum.elim_inl,Sum.elim_inr,List.filterMap_none,List.nil_append] using filterCounterFields i p.1.1)

private noncomputable def counterCellRow : UnaryTapeRoutine counterCellWord :=
  .ofFilter (fun p => p.1.2) (Sum.elim (fun _ => none) (Sum.elim some (fun _ => none)))
    (fun p => by simp [counterCellWord,counterRowWord,framedRow,List.filterMap_map,Function.comp_def])

private noncomputable def counterCellColumn : UnaryTapeRoutine counterCellWord :=
  .ofFilter Prod.snd (Sum.elim some (fun _ => none))
    (fun p => by simp [counterCellWord,framedRow,List.filterMap_map,Function.comp_def])

private def counterRowGates (p : CounterRow) : List ReversibleBitGate :=
  counterScheduledRow p.1.width p.1.cutoff p.2 (p.2*p.1.trialWidth+p.1.readout)

private def counterCellGates (p : CounterCell) : List ReversibleBitGate :=
  let (s,i) := p.1
  let j := p.2
  thresholdCellGates (i*s.trialWidth+s.readout)
    (if j=0 then s.width else counterOldSlot s.width s.cutoff i (j-1))
    (counterOldSlot s.width s.cutoff i j) (counterCellBase s.width s.cutoff i j)

def controlRowsWord (width : ℕ) (gates : List ReversibleBitGate) : List (Option ReversibleControlLetter) :=
  encodedRows (reversibleControlWord width) gates

private theorem controlWord_flip (w i : ℕ) :
    reversibleControlWord w (.flip i)=circuitTemplateWord w .flip ![i,w,0,0] := rfl

private theorem controlWord_copy (w i j : ℕ) :
    reversibleControlWord w (.copy i j)=circuitTemplateWord w .copy ![i,j,0,0] := rfl

private theorem controlWord_and (w i j k : ℕ) :
    reversibleControlWord w (.andInto i j k)=circuitTemplateWord w .andInto ![i,j,k,0] := rfl

private noncomputable def counterCell_polytime :
    TM2ComputableInPolyTime counterCellWord id
      (fun p => controlRowsWord (p.1.1.width+2+5*(p.1.1.repetitions*p.1.1.cutoff)) (counterCellGates p)) := by
  let a : CellLetter := .inl ()
  let c := UnaryTapeRoutine.constant (encoding := counterCellWord)
  let add := UnaryTapeRoutine.add (encoding := counterCellWord) a
  let mul := UnaryTapeRoutine.mul (encoding := counterCellWord) a
  let w := counterCellDimension 0
  let m := counterCellDimension 1
  let t := counterCellDimension 2
  let tw := counterCellDimension 3
  let readout := counterCellDimension 4
  let i := counterCellRow
  let j := counterCellColumn
  let W := add (add w (c 2)) (mul (c 5) (mul m t))
  let address := add (mul i tw) readout
  let base (r k : UnaryTapeRoutine counterCellWord) := add (add w (c 2)) (mul (c 5) (add (mul r t) k))
  let old (k : UnaryTapeRoutine counterCellWord) :=
    i.chooseZero a (add w (c 1)) (add (base i.pred k) (c 4))
  let low := j.chooseZero a w (old j.pred)
  let b := base i j
  let copy (x y : UnaryTapeRoutine counterCellWord) := circuitTemplateRowOn_polytime a ReversibleOpcode.copy W ![x,y,c 0,c 0]
  let andGate (x y z : UnaryTapeRoutine counterCellWord) := circuitTemplateRowOn_polytime a ReversibleOpcode.andInto W ![x,y,z,c 0]
  let join {f g : CounterCell → List (Option ReversibleControlLetter)}
      (F : TM2ComputableInPolyTime counterCellWord id f)
      (G : TM2ComputableInPolyTime counterCellWord id g) := machineCollect_polytime F G a none
  let b1 := add b (c 1)
  let b2 := add b (c 2)
  let b3 := add b (c 3)
  let b4 := add b (c 4)
  let F := join (copy (old j) b)
    (join (copy address b1) (join (copy low b2) (join (andGate b1 b2 b3)
      (join (copy b b4) (join (copy b3 b4) (andGate b b3 b4))))))
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have hw (k : Fin 4) (x y z h : UnaryTapeRoutine counterCellWord) :
      (![x,y,z,h] k).value p=![x.value p,y.value p,z.value p,h.value p] k := by
    fin_cases k <;> rfl
  simp only [counterCellGates,thresholdCellGates,counterCellBase,counterOldSlot,controlRowsWord,
    encodedRows,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  simpa only [hw,copy,andGate,join,id,CounterDimensions.word,Function.comp_def,W,c,a,add,mul,w,m,t,tw,
    readout,i,j,address,base,old,low,b,b1,b2,b3,b4,UnaryTapeRoutine.add_value,UnaryTapeRoutine.mul_value,
    UnaryTapeRoutine.pred_value,UnaryTapeRoutine.constant_value,UnaryTapeRoutine.chooseZero_value,
    counterCellDimension,counterCellRow,counterCellColumn,UnaryTapeRoutine.ofFilter,counterField_width,counterField_rounds,counterField_cutoff,
    counterField_trial,counterField_readout,Nat.pred_eq_sub_one,controlWord_copy,controlWord_and,List.append_assoc] using F.outputsFun p

private noncomputable def counterRow_polytime :
    TM2ComputableInPolyTime counterRowWord id
      (fun p => controlRowsWord (p.1.width+2+5*(p.1.repetitions*p.1.cutoff)) (counterRowGates p)) := by
  let H := wordFilterMap_polytime (some : RowLetter → Option RowLetter) (.inl ())
  let I : TM2ComputableInPolyTime counterRowWord id counterRowWord :=
    {toTM2ComputableAux:=H.toTM2ComputableAux,time:=H.time,outputsFun:=fun p => by simpa only [List.filterMap_some,id] using H.outputsFun (counterRowWord p)}
  let J := unaryIndexedRows_polytime (.inl ()) (.inl ()) I counterRowCutoff
  let F : TM2ComputableInPolyTime counterRowWord (encodedRows counterCellWord)
      (fun p => (List.range p.1.cutoff).map (fun j => (p,j))) := by
    refine {toTM2ComputableAux:=J.toTM2ComputableAux,time:=J.time,outputsFun:=?_}
    intro p
    simpa only [counterRowCutoff,UnaryTapeRoutine.ofFilter,counterCellWord,encodedRows,List.flatMap_map,id]
      using J.outputsFun p
  let G := machineComposition_polytime F (machineMapRows_polytime counterCell_polytime (.inl ())) none
  let K := machineComposition_polytime G (machineFlattenWordRows_polytime none) none
  refine {toTM2ComputableAux:=K.toTM2ComputableAux,time:=K.time,outputsFun:=?_}
  intro p
  have h := K.outputsFun p
  simp only [Function.comp_def,id,List.map_map,List.flatten_eq_flatMap,List.flatMap_map,
    controlRowsWord,encodedRows] at h
  simpa only [counterRowGates,counterScheduledRow_eq,counterCellGates,List.flatMap_assoc,controlRowsWord,encodedRows,id] using h

private noncomputable def counterGrid_polytime :
    TM2ComputableInPolyTime CounterDimensions.word id (fun p =>
      controlRowsWord (p.width+2+5*(p.repetitions*p.cutoff))
        (counterScheduledGates p.width p.cutoff p.repetitions (fun i => i*p.trialWidth+p.readout))) := by
  let H := wordFilterMap_polytime (some : DimensionLetter → Option DimensionLetter) 0
  let I : TM2ComputableInPolyTime CounterDimensions.word id CounterDimensions.word :=
    {toTM2ComputableAux:=H.toTM2ComputableAux,time:=H.time,outputsFun:=fun p => by
      simpa only [List.filterMap_some,id] using H.outputsFun p.word}
  let J := unaryIndexedRows_polytime 0 0 I (counterDimension 1)
  let F : TM2ComputableInPolyTime CounterDimensions.word (encodedRows counterRowWord)
      (fun p => (List.range p.repetitions).map (fun i => (p,i))) := by
    refine {toTM2ComputableAux:=J.toTM2ComputableAux,time:=J.time,outputsFun:=?_}
    intro p
    simpa only [counterDimension,UnaryTapeRoutine.ofFilter,counterField_rounds,counterRowWord,encodedRows,
      List.flatMap_map,id] using J.outputsFun p
  let G := machineComposition_polytime F (machineMapRows_polytime counterRow_polytime (.inl ())) none
  let K := machineComposition_polytime G (machineFlattenWordRows_polytime none) none
  refine {toTM2ComputableAux:=K.toTM2ComputableAux,time:=K.time,outputsFun:=?_}
  intro p
  have h := K.outputsFun p
  simp only [Function.comp_def,id,List.map_map,List.flatten_eq_flatMap,List.flatMap_map,
    controlRowsWord,encodedRows] at h
  simpa only [counterScheduledGates,counterRowGates,List.flatMap_assoc,controlRowsWord,encodedRows,id] using h

def counterProgramWord (p : CounterDimensions) : List (Option ReversibleControlLetter) :=
  controlRowsWord p.finalWidth
    (if p.cutoff=0 then [.flip p.width] else if p.repetitions<p.cutoff then []
      else .flip p.width::counterScheduledGates p.width p.cutoff p.repetitions
        (fun i => i*p.trialWidth+p.readout))

noncomputable def counterProgram_polytime :
    TM2ComputableInPolyTime CounterDimensions.word id counterProgramWord := by
  let c := UnaryTapeRoutine.constant (encoding := CounterDimensions.word)
  let w := counterDimension 0
  let m := counterDimension 1
  let t := counterDimension 2
  let add := UnaryTapeRoutine.add (encoding := CounterDimensions.word) 0
  let mul := UnaryTapeRoutine.mul (encoding := CounterDimensions.word) 0
  let u := add w (c 1)
  let W := add (add w (c 2)) (mul (c 5) (mul m t))
  let Z := circuitTemplateRowOn_polytime 0 ReversibleOpcode.flip u ![w,u,c 0,c 0]
  let L := circuitTemplateRowOn_polytime 0 ReversibleOpcode.flip W ![w,W,c 0,c 0]
  let B := machineCollect_polytime L counterGrid_polytime 0 none
  let E := machineLiteralWord_polytime (encoding := CounterDimensions.word) 0
    (none : Option ReversibleControlLetter) []
  let G := machineChooseWord_polytime 0 none ((t.sub 0 m).isZero) B E
  let F := machineChooseWord_polytime 0 none t.isZero Z G
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have hw (k : Fin 4) (x y z h : UnaryTapeRoutine CounterDimensions.word) :
      (![x,y,z,h] k).value p=![x.value p,y.value p,z.value p,h.value p] k := by
    fin_cases k <;> rfl
  have h := F.outputsFun p
  simp only [hw,id,u,W,w,m,t,c,add,mul,counterDimension,UnaryTapeRoutine.ofFilter,counterField_width,counterField_rounds,counterField_cutoff,
    UnaryTapeRoutine.constant_value,
    UnaryTapeRoutine.add_value,UnaryTapeRoutine.mul_value,UnaryTapeRoutine.sub_value] at h
  by_cases ht : p.cutoff=0
  · simpa only [ht,ite_true,decide_true,true_or,CounterDimensions.finalWidth,counterProgramWord,controlRowsWord,
      encodedRows,List.flatMap_cons,List.flatMap_nil,List.append_nil,id,controlWord_flip] using h
  by_cases hm : p.repetitions<p.cutoff
  · simpa only [ht,hm,show p.cutoff-p.repetitions≠0 by omega,decide_false,Bool.false_eq_true,ite_false,ite_true,
      counterProgramWord,CounterDimensions.finalWidth,controlRowsWord,encodedRows,List.flatMap_nil,id] using h
  · simpa only [ht,hm,show p.cutoff-p.repetitions=0 by omega,decide_true,decide_false,Bool.false_eq_true,
      ite_true,ite_false,false_or,counterProgramWord,CounterDimensions.finalWidth,controlRowsWord,encodedRows,
      List.flatMap_cons,List.append_assoc,controlWord_flip,id] using h

end QMA1D

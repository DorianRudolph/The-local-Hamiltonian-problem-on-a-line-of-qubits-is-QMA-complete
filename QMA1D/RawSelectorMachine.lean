import QMA1D.RawSelectorFrames
import QMA1D.SelectorComparisonMachine
import QMA1D.CoherentControlMachine
import QMA1D.TuringMachineWordExpand

/-! Generate every selector control record from the original verifier input. -/

namespace QMA1D

open Turing

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private abbrev IntervalFrame := (ℕ × ℕ) × (List (Bool × Bool) × ℕ)
private abbrev IntervalCell := (Unit ⊕ (Bool × Bool)) ⊕ Bool

private def intervalWord (p : IntervalFrame) : List IntervalCell :=
  framedRow (List.replicate p.1.1 false++List.replicate p.1.2 true)
    (framedRow p.2.1 (unaryRationalWord p.2.2))

private def intervalField (f : Fin 4) (p : IntervalFrame) : ℕ :=
  match f.val with | 0 => p.1.1 | 1 => p.1.2 | 2 => p.2.2 | _ => p.2.1.length

private def intervalFieldCell (f : Fin 4) (cell : IntervalCell) : Option Unit :=
  match cell with
  | .inr false => if f=0 then some () else none
  | .inr true => if f=1 then some () else none
  | .inl (.inl _) => if f=2 then some () else none
  | .inl (.inr _) => if f=3 then some () else none

private noncomputable def intervalFieldRoutine (f : Fin 4) : UnaryTapeRoutine intervalWord :=
  .ofFilter (intervalField f) (intervalFieldCell f) (fun p => by
    fin_cases f <;> simp [intervalWord,framedRow,intervalField,intervalFieldCell,
      List.filterMap_map,Function.comp_def,unaryRationalWord,
      List.filterMap_eq_map',List.map_const'])

private def intervalMap (high : Bool) (x : Bool × Bool) : Bool := if high then x.2 else x.1

private def intervalExpand (high : Bool) (x : IntervalCell) :
    Option (Bool ⊕ Option Bool) × Option (Bool ⊕ Option Bool) :=
  match x with
  | .inl (.inr v) => (some (.inr (some (intervalMap high v))),some (.inr none))
  | _ => (none,none)

private noncomputable def intervalBits_polytime (high : Bool) :
    TM2ComputableInPolyTime intervalWord id (fun p =>
      (encodedRows (fun b => [b]) (p.2.1.map (intervalMap high))).map (Sum.inr : Option Bool → Bool ⊕ Option Bool)) := by
  let F := wordExpandTwo_polytime (intervalExpand high) (.inr none)
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have he : (intervalWord p).flatMap (fun x => (intervalExpand high x).1.toList++(intervalExpand high x).2.toList)=
      (encodedRows (fun b => [b]) (p.2.1.map (intervalMap high))).map
        (Sum.inr : Option Bool → Bool ⊕ Option Bool) := by
    simp [intervalWord,framedRow,intervalExpand,encodedRows,List.flatMap_map,List.flatMap_append,List.map_flatMap,
      List.flatMap_replicate,Function.comp_def,Option.toList]
  simpa only [he,id] using F.outputsFun (intervalWord p)

private noncomputable def intervalComparisonOn (high : Bool) (w b : UnaryTapeRoutine intervalWord) :
    TM2ComputableInPolyTime intervalWord selectorComparisonInputWord (fun p =>
      ⟨w.value p,b.value p,p.2.1.map (intervalMap high)⟩) := by
  let a : IntervalCell := .inl (.inl ())
  let z : Bool ⊕ Option Bool := .inr none
  let W := machineMapOutputLetters_polytime w.machine (fun _ => (.inl false : Bool ⊕ Option Bool)) () z
  let B := machineMapOutputLetters_polytime b.machine (fun _ => (.inl true : Bool ⊕ Option Bool)) () z
  let F := machineCollect_polytime W (machineCollect_polytime B (intervalBits_polytime high) a z) a z
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  simpa only [selectorComparisonInputWord,rowFrameTaggedEncoding,encodedRows,List.flatMap_map,List.map_append,
    List.map_replicate,unaryRationalWord,List.append_assoc,id] using F.outputsFun p

private def intervalBase (p : IntervalFrame) : ℕ :=
  p.1.2+p.2.2*(4+6*p.1.2)

private def intervalProgramWord (p : IntervalFrame) : List (Option ReversibleControlLetter) :=
  encodedRows (reversibleControlWord p.1.1)
    (selectorIntervalGates (p.2.1.map Prod.fst) (p.2.1.map Prod.snd) (intervalBase p))

private noncomputable def intervalProgram_polytime :
    TM2ComputableInPolyTime intervalWord id intervalProgramWord := by
  let a : IntervalCell := .inl (.inl ())
  let c := UnaryTapeRoutine.constant (encoding := intervalWord)
  let add := UnaryTapeRoutine.add (encoding := intervalWord) a
  let mul := UnaryTapeRoutine.mul (encoding := intervalWord) a
  let w := intervalFieldRoutine 0
  let k := intervalFieldRoutine 1
  let j := intervalFieldRoutine 2
  let n := intervalFieldRoutine 3
  let b := add k (mul j (add (c 4) (mul (c 6) k)))
  let d := mul (c 3) n
  let lo := add b d
  let neg := add lo (c 1)
  let hBase := add lo (c 2)
  let hi := add hBase d
  let out := add hi (c 1)
  let comp (high : Bool) (base : UnaryTapeRoutine intervalWord) :=
    machineComposition_polytime (intervalComparisonOn high w base) selectorComparison_polytime (.inr none)
  let C := circuitTemplateRowOn_polytime a ReversibleOpcode.copy w ![lo,neg,c 0,c 0]
  let X := circuitTemplateRowOn_polytime a ReversibleOpcode.flip w ![neg,w,c 0,c 0]
  let A := circuitTemplateRowOn_polytime a ReversibleOpcode.andInto w ![neg,hi,out,c 0]
  let join {f g : IntervalFrame → List (Option ReversibleControlLetter)}
      (F : TM2ComputableInPolyTime intervalWord id f)
      (G : TM2ComputableInPolyTime intervalWord id g) := machineCollect_polytime F G a none
  let F := join (comp false b) (join C (join X (join (comp true hBase) A)))
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have hw (l : Fin 4) (x y z t : UnaryTapeRoutine intervalWord) :
      (![x,y,z,t] l).value p=![x.value p,y.value p,z.value p,t.value p] l := by
    fin_cases l <;> rfl
  have hCopy (w i j : ℕ) : reversibleControlWord w (.copy i j)=circuitTemplateWord w .copy ![i,j,0,0] := rfl
  have hFlip (w i : ℕ) : reversibleControlWord w (.flip i)=circuitTemplateWord w .flip ![i,w,0,0] := rfl
  have hAnd (w i j k : ℕ) : reversibleControlWord w (.andInto i j k)=circuitTemplateWord w .andInto ![i,j,k,0] := rfl
  simpa only [comp,join,hw,w,k,j,n,b,d,lo,neg,hBase,hi,out,c,add,mul,intervalFieldRoutine,
    UnaryTapeRoutine.ofFilter,UnaryTapeRoutine.constant_value,UnaryTapeRoutine.add_value,UnaryTapeRoutine.mul_value,
    intervalField,show (0 : Fin 4).val=0 from rfl,show (1 : Fin 4).val=1 from rfl,
    show (2 : Fin 4).val=2 from rfl,show (3 : Fin 4).val=3 from rfl,
    intervalProgramWord,selectorIntervalGates,intervalBase,
    show intervalMap false=Prod.fst from rfl,show intervalMap true=Prod.snd from rfl,
    List.length_map,Function.comp_def,id,
    encodedRows,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,
    hCopy,hFlip,hAnd] using F.outputsFun p

private def intervalsFromOriginal (p : RawVerifierInstance) : List IntervalFrame :=
  (rawSamplerIntervalWords p).zipIdx |>.map (fun r =>
    ((trialSelectorWidth (rawCoherentNumerators p)-1,rawVerifierCoinCount p+1),r))

/-- Lower the generated interval frames to the precise reversible selector
tape consumed by the quantum gate compiler. -/
noncomputable def rawCoherentSelectorTape_polytime :
    TM2ComputableInPolyTime rawVerifierInputTape trialSelectorTape rawCoherentNumerators := by
  let S := rawSelectorFrames_polytime
  let F : TM2ComputableInPolyTime rawVerifierInputTape (encodedRows intervalWord) intervalsFromOriginal := by
    refine {toTM2ComputableAux:=S.toTM2ComputableAux,time:=S.time,outputsFun:=?_}
    intro p
    simpa only [rawSelectorFrames,intervalsFromOriginal,rawSelectorHeader,intervalWord,encodedRows,List.flatMap_map,id]
      using S.outputsFun p
  let G := machineComposition_polytime F (machineMapRows_polytime intervalProgram_polytime (.inl (.inl ()))) none
  let H := machineComposition_polytime G (machineFlattenWordRows_polytime none) none
  refine {toTM2ComputableAux:=H.toTM2ComputableAux,time:=H.time,outputsFun:=?_}
  intro p
  have hW : trialSelectorWidth (rawCoherentNumerators p)-1=(trialSelector (rawCoherentNumerators p)).next :=
    Nat.add_sub_cancel _ _
  have he := rawSelectorSchedule_exact p
  simpa only [Function.comp_def,intervalProgramWord,intervalsFromOriginal,List.map_map,List.flatten_eq_flatMap,
    List.flatMap_map,encodedRows,List.flatMap_assoc,id,intervalBase,hW,trialSelectorTape,trialSelectorMachineInput,
    reversibleControlEncoding,he] using H.outputsFun p

noncomputable def rawCoherentSelectorGates_polytime :=
  machineComposition_polytime rawCoherentSelectorTape_polytime trialSelectorGates_polytime none

end QMA1D

import QMA1D.RawHNNPartIHandoffMachine

/-! Distribute the generated Part I parameters to every HNN bond record. -/

namespace QMA1D

open Turing

private abbrev BondBodyLetter := Bool × Option RationalWordLetter
private abbrev PartIBondFrameLetter := BondBodyLetter ⊕ RawPartISetupLetter

private def parityBondBody (oddLeft : Bool) (row : List BinaryRational) : List BondBodyLetter :=
  (encodedRows binaryRationalWord row).map (fun c => (oddLeft,c))

private def parityBondRows (oddLeft : Bool) : List (List BinaryRational) → List (List BondBodyLetter)
  | [] => []
  | r::rs => parityBondBody oddLeft r :: parityBondRows (!oddLeft) rs

private theorem parityBondRows_index (start : ℕ) (rows : List (List BinaryRational)) :
    parityBondRows (decide (start%2=0)) rows =
      (rows.zipIdx start).map (fun r => parityBondBody (decide (r.2%2=0)) r.1) := by
  induction rows generalizing start with
  | nil => rfl
  | cons row rows ih =>
    have hp : (!(decide (start%2=0))) = decide ((start+1)%2=0) := by
      by_cases h : start%2=0
      · have hn : (start+1)%2≠0 := by omega
        simp [h,hn]
      · have hy : (start+1)%2=0 := by omega
        simp [h,hy]
    simp only [parityBondRows,List.zipIdx_cons,List.map_cons,hp,ih]


private def parityBondCell (oddLeft : Bool) (c : Option (Option RationalWordLetter)) :
    Bool × Option (Option BondBodyLetter) :=
  match c with
  | none => (!oddLeft,some none)
  | some a => (oddLeft,some (some (oddLeft,a)))

private theorem parityBondScan_payload (b : Bool) (cs : List (Option RationalWordLetter))
    (rest : List (Option (Option RationalWordLetter))) :
    columnScan parityBondCell (fun _ => []) b (cs.map some ++ none::rest)=
      (cs.map (fun c => some (b,c)))++none::columnScan parityBondCell (fun _ => []) (!b) rest := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact congrArg (some (b,c)::·) ih

private theorem parityBondScan_exact (b : Bool) (rows : List (List BinaryRational)) :
    columnScan parityBondCell (fun _ => []) b (encodedRows (encodedRows binaryRationalWord) rows)=
      encodedRows id (parityBondRows b rows) := by
  induction rows generalizing b with
  | nil => rfl
  | cons row rows ih =>
    simp only [encodedRows,List.flatMap_cons,parityBondRows,parityBondBody,List.append_assoc,
      List.singleton_append,List.map_map,Function.comp_def,id]
    rw [parityBondScan_payload]
    simpa only [encodedRows,id] using congrArg (fun tail =>
      ((encodedRows binaryRationalWord row).map (fun c => some (b,c)))++none::tail) (ih (!b))

private noncomputable def parityBondRows_polytime :
    TM2ComputableInPolyTime (encodedRows (encodedRows binaryRationalWord)) (encodedRows id) (parityBondRows true) := by
  let F := columnScanOptional_polytime true parityBondCell (fun _ => none) none
  let G := machineComposition_polytime F (wordReverse_polytime none) none
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,id,Option.toList,List.reverse_reverse,parityBondScan_exact]
    using G.outputsFun (encodedRows (encodedRows binaryRationalWord) p)

private noncomputable def partISetup (params : PartIRationalParameters) (p : RawHNNHardnessInput) : BinaryPartISetup :=
  let q := rawHNNPartISetupInput p
  (binaryPartISetup params q.length q.gap).1

private noncomputable def partISetupFromHandoff_polytime (params : PartIRationalParameters) :
    TM2ComputableInPolyTime (rawHNNPartIHandoffTape params) rawPartISetupWord (partISetup params) := by
  let F := wordFilterMap_polytime (Sum.elim (some : RawPartISetupLetter → Option RawPartISetupLetter) (fun _ : RawHNNSetupLetter ⊕ Option (Option RationalWordLetter) => none)) (.inl none)
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have h := F.outputsFun (rawHNNPartIHandoffTape params p)
  change TM2OutputsInTime F.tm _ (some ((taggedLeft (rawHNNPartIHandoffTape params p)).map _)) _ at h
  rw [rawHNNPartIHandoffTape,taggedLeft_concat] at h
  exact h

private def handoffBondCell :
    RawPartISetupLetter ⊕ (RawHNNSetupLetter ⊕ Option (Option RationalWordLetter)) →
      Option (Option (Option RationalWordLetter))
  | .inr (.inr c) => some c
  | _ => none

private theorem handoffBondCells (setup : List RawPartISetupLetter) (hnn : List RawHNNSetupLetter)
    (bonds : List (Option (Option RationalWordLetter))) :
    (setup.map Sum.inl ++ (hnn.map Sum.inl ++ bonds.map Sum.inr).map Sum.inr).filterMap handoffBondCell=bonds := by
  simp only [List.map_append,List.map_map,List.filterMap_append,List.filterMap_map,Function.comp_def,
    handoffBondCell,List.filterMap_none,List.filterMap_some,List.nil_append]

private noncomputable def partIBondsFromHandoff_polytime (params : PartIRationalParameters) :
    TM2ComputableInPolyTime (rawHNNPartIHandoffTape params) (encodedRows (encodedRows binaryRationalWord))
      rawHNNGroupedEntryWords := by
  let F := wordFilterMap_polytime handoffBondCell none
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  simpa only [rawHNNPartIHandoffTape,rawHNNInstanceEncoding,handoffBondCells]
    using F.outputsFun (rawHNNPartIHandoffTape params p)

noncomputable def rawPartIBondFrames (params : PartIRationalParameters) (p : RawHNNHardnessInput) :
    List (List PartIBondFrameLetter) :=
  (parityBondRows true (rawHNNGroupedEntryWords p)).map (framedRow (rawPartISetupWord (partISetup params p)))

theorem rawPartIBondFrames_exact (params : PartIRationalParameters) (p : RawHNNHardnessInput) :
    rawPartIBondFrames params p =
      ((rawHNNGroupedEntryWords p).zipIdx).map (fun r =>
        framedRow (rawPartISetupWord (binaryPartISetup params (rawHNNPartISetupInput p).length
          (rawHNNPartISetupInput p).gap).1)
          ((encodedRows binaryRationalWord r.1).map (fun c => (decide (r.2%2=0),c)))) := by
  unfold rawPartIBondFrames
  rw [show true=decide ((0:ℕ)%2=0) from rfl,parityBondRows_index]
  simp only [List.map_map,Function.comp_def,parityBondBody,partISetup]


/-- Each bond inherits the actual setup word and the correct left-site parity
from the HNN handoff, alongside its full generated matrix record. -/
noncomputable def partIBondFramesFromHandoff_polytime (params : PartIRationalParameters) :
    TM2ComputableInPolyTime (rawHNNPartIHandoffTape params) (encodedRows id) (rawPartIBondFrames params) := by
  let S := partISetupFromHandoff_polytime params
  let B := machineComposition_polytime (partIBondsFromHandoff_polytime params) parityBondRows_polytime none
  let F := machineEncodedFanout_polytime S B (.inl (.inl none)) (.inl none) none
  let G : TM2ComputableInPolyTime (rawHNNPartIHandoffTape params) rowFrameTaggedEncoding (fun p =>
      (rawPartISetupWord (partISetup params p),parityBondRows true (rawHNNGroupedEntryWords p))) :=
    {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=F.outputsFun}
  exact machineComposition_polytime G (machineRowFrameTagged_polytime (.inl none)) (.inl (.inl none))

/-- The input to each Part I table is produced by machines from the original circuit. -/
noncomputable def rawPartIBondFrames_polytime (params : PartIRationalParameters) :
    TM2ComputableInPolyTime rawHNNHardnessTape (encodedRows id) (rawPartIBondFrames params) :=
  machineComposition_polytime (rawHNNPartIHandoff_polytime params)
    (partIBondFramesFromHandoff_polytime params) (.inl (.inl none))

end QMA1D

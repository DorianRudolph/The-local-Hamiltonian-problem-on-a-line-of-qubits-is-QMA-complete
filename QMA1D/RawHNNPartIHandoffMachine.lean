import QMA1D.RawPartISetupMachine
import QMA1D.RawHNNBondOperandsMachine

/-! Feed the generated HNN length and gap into the Part I setup machine. -/

namespace QMA1D

open Turing

private noncomputable def pairPhysicalLength_polytime :
    TM2ComputableInPolyTime hnnPairScheduleEncoding unaryRationalWord
      (fun p => (pairClockNumbers p).length) := by
  let F := hnnPairClockParameters_polytime
  let L := wordFilterMap_polytime (Sum.elim (some : Unit → Option Unit) (fun _ : Unit => none)) ()
  let A : TM2ComputableInPolyTime hnnPairScheduleEncoding
      (fun p : HNNPairScheduleInput =>
        (unaryRationalWord (pairClockNumbers p).length).map Sum.inl++
          (unaryRationalWord (pairClockNumbers p).history).map Sum.inr) id := by
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    simpa only [pairClockNumbers,unaryRationalWord,List.map_replicate,id] using F.outputsFun p
  let B : TM2ComputableInPolyTime
      (fun p : HNNPairScheduleInput =>
        (unaryRationalWord (pairClockNumbers p).length).map Sum.inl++
          (unaryRationalWord (pairClockNumbers p).history).map Sum.inr)
      unaryRationalWord (fun p => (pairClockNumbers p).length) := by
    refine {toTM2ComputableAux:=L.toTM2ComputableAux,time:=L.time,outputsFun:=?_}
    intro p
    have h := L.outputsFun ((unaryRationalWord (pairClockNumbers p).length).map Sum.inl++
      (unaryRationalWord (pairClockNumbers p).history).map Sum.inr)
    change TM2OutputsInTime L.tm _ (some ((taggedLeft _).map _)) _ at h
    rw [taggedLeft_concat] at h
    exact h
  let G := machineComposition_polytime A B (.inl ())
  exact G

private noncomputable def hnnGapSelect_polytime :
    TM2ComputableInPolyTime rawHNNSetupWord binaryRationalWord BinaryHNNSetup.gap := by
  let F := wordFilterMap_polytime (Sum.elim (some : Option RationalWordLetter → Option (Option RationalWordLetter))
    (fun _ : Unit => none)) none
  let A : TM2ComputableInPolyTime rawHNNSetupWord (encodedRows binaryRationalWord) hnnSetupRationalValues := by
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    have h := F.outputsFun (rawHNNSetupWord p)
    change TM2OutputsInTime F.tm _ (some ((taggedLeft (rawHNNSetupWord p)).map _)) _ at h
    rw [rawHNNSetupWord,taggedLeft_concat] at h
    exact h
  let G := machineComposition_polytime A (machineSelectRecord_polytime binaryRationalWord 5 (.inr false)) none
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  exact G.outputsFun p

def rawHNNPartISetupInput (p : RawHNNHardnessInput) : RawPartISetupInput where
  length := rawHNNPhysicalLength p
  lengthValid := by
    have hw := p.circuit.widthValid
    exact (by omega : 2≤2*p.circuit.width).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  gap := (hnnPairSetupRecord p.circuit).gap
  gapCanonical := by
    let q := pairClockNumbers p.circuit
    exact (binaryHNNSetup_spec q.length q.history).2.2.2.2.2.2.1.1

/-- The gap and chain length consumed by Part I are computed from the
original HNN circuit tape. -/
noncomputable def rawHNNPartISetupInput_polytime :
    TM2ComputableInPolyTime rawHNNHardnessTape rawPartISetupInputTape rawHNNPartISetupInput := by
  let F := rawHNNInputCircuit_polytime
  let L := machineComposition_polytime F pairPhysicalLength_polytime (.inl ())
  let S := machineComposition_polytime F hnnPairSetup_polytime (.inl ())
  let G := machineComposition_polytime S hnnGapSelect_polytime (.inl none)
  let A := machineEncodedFanout_polytime L G (.inl ()) () (.inr false)
  refine {toTM2ComputableAux:=A.toTM2ComputableAux,time:=A.time,outputsFun:=?_}
  intro p
  exact A.outputsFun p

noncomputable def rawHNNPartIHandoffTape (params : PartIRationalParameters) (p : RawHNNHardnessInput) :
    List (RawPartISetupLetter ⊕ (RawHNNSetupLetter ⊕ Option (Option RationalWordLetter))) :=
  let q := rawHNNPartISetupInput p
  let S := (binaryPartISetup params q.length q.gap).1
  (rawPartISetupWord S).map Sum.inl++(rawHNNInstanceEncoding p).map Sum.inr

attribute [local irreducible] binaryPartISetup rawHNNInstanceEncoding rawHNNPartISetupInput

/-- Generate the Part I setup and the HNN matrix tape from the original
circuit and ancilla count, with neither supplied on input. -/
noncomputable def rawHNNPartIHandoff_polytime (params : PartIRationalParameters) :
    TM2ComputableInPolyTime rawHNNHardnessTape (rawHNNPartIHandoffTape params) id := by
  let A := machineComposition_polytime rawHNNPartISetupInput_polytime (rawPartISetup_polytime params) (.inl ())
  let F := machineEncodedFanout_polytime A rawHNNInstance_polytime (.inl ()) (.inl none) (.inl (.inl none))
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  exact F.outputsFun p

end QMA1D

import QMA1D.RawHNNSetupMachine
import QMA1D.RawHNNGateMatrixMachine

/-! Generate the ordered HNN gate matrices from the original pair circuit. -/

namespace QMA1D

open Turing Matrix

def gateHeader (p : HNNPairScheduleInput) : BinaryRational :=
  let q := pairClockNumbers p
  let precision := (binaryHNNSetup q.length q.history).1.precision
  (binaryRationalSqrtDyadic (binaryEncodeRational (1/2)) precision).1

section
attribute [local irreducible] binaryRationalSqrtDyadic binaryHNNSetup

theorem gateHeader_canonical (p : HNNPairScheduleInput) : (gateHeader p).Canonical := by
  unfold gateHeader
  exact (binaryRationalSqrtDyadic_exact (binaryEncodeRational (1/2)) _
    (binaryEncodeRational_canonical (1/2))).1

end

private def pairGateRows (p : HNNPairScheduleInput) : List RawHNNGateMatrixInput :=
  (hnnPairPhysicalSlots p).map (fun g => ⟨g,gateHeader p⟩)

def hnnPairGateTableWords (p : HNNPairScheduleInput) : List BinaryRational :=
  (pairGateRows p).flatMap rawHNNGateMatrixWords

private def gateSlotsAsRows (xs : List (Option CircuitAdjacentGate)) : List (List (Option CircuitAdjacentGate)) :=
  xs.map (fun g => [g])

private def gateSlotDelimiter (g : Option CircuitAdjacentGate) :
    Option (Option (Option CircuitAdjacentGate)) × Option (Option (Option CircuitAdjacentGate)) :=
  (some (some g),some none)

private theorem gateSlotDelimiter_exact (xs : List (Option CircuitAdjacentGate)) :
    xs.flatMap (fun x => (gateSlotDelimiter x).1.toList++(gateSlotDelimiter x).2.toList)=
      encodedRows id (gateSlotsAsRows xs) := by
  induction xs with
  | nil => rfl
  | cons g gs ih => exact congrArg (fun ys => some g::none::ys) ih

private noncomputable def gateSlotsAsRows_polytime :
    TM2ComputableInPolyTime (id : List (Option CircuitAdjacentGate) → _) (encodedRows id) gateSlotsAsRows := by
  let F := wordExpandTwo_polytime gateSlotDelimiter none
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro xs
  simpa only [gateSlotDelimiter_exact,id] using F.outputsFun xs

private def pairGateFrame (p : HNNPairScheduleInput) :
    List RationalWordLetter × List (List (Option CircuitAdjacentGate)) :=
  (binaryRationalWord (gateHeader p),gateSlotsAsRows (hnnPairPhysicalSlots p))

private noncomputable def pairGateFrame_polytime :
    TM2ComputableInPolyTime hnnPairScheduleEncoding rowFrameTaggedEncoding pairGateFrame := by
  let L := machineMapOutputLetters_polytime hnnPairGateFactor_polytime
    (Sum.inl : RationalWordLetter → RationalWordLetter ⊕ Option (Option CircuitAdjacentGate))
    (.inr false) (.inr none)
  let A := machineComposition_polytime hnnPairPhysicalSlots_polytime gateSlotsAsRows_polytime none
  let R := machineMapOutputLetters_polytime A
    (Sum.inr : Option (Option CircuitAdjacentGate) → RationalWordLetter ⊕ Option (Option CircuitAdjacentGate))
    none (.inr none)
  let F := machineCollect_polytime L R (.inl ()) (.inr none)
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  exact F.outputsFun p

/-- Produce one row with the computed factor and one physical gate tag for
each bond, including bonds with identity gates. -/
noncomputable def hnnPairGateMatrixInput_polytime :
    TM2ComputableInPolyTime hnnPairScheduleEncoding (encodedRows rawHNNGateMatrixTape) pairGateRows := by
  let F := machineComposition_polytime pairGateFrame_polytime
    (machineRowFrameTagged_polytime (.inr false : RationalWordLetter)) (.inl (.inr false))
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have he : (pairGateFrame p).2.map (framedRow (pairGateFrame p).1)=
      (pairGateRows p).map rawHNNGateMatrixTape := by
    simp only [pairGateFrame,pairGateRows,gateSlotsAsRows,List.map_map,Function.comp_def,
      framedRow,rawHNNGateMatrixTape,List.map_cons,List.map_nil,List.singleton_append]
  have h := F.outputsFun p
  simp only [Function.comp_def,he] at h
  simpa only [encodedRows,List.flatMap_map,id,Function.comp_def] using h

private theorem flattenMatrixWords (rows : List (List BinaryRational)) :
    (encodedRows (encodedRows binaryRationalWord) rows).filterMap id=
      encodedRows binaryRationalWord rows.flatten := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    simp only [encodedRows,List.flatMap_cons,List.filterMap_append,List.filterMap_map,
      Function.comp_def,id,List.filterMap_some,List.filterMap_cons,List.filterMap_nil,
      List.append_nil,List.flatten_cons,List.flatMap_append] at ih ⊢
    rw [ih]

private noncomputable def flattenMatrixWords_polytime :
    TM2ComputableInPolyTime (encodedRows (encodedRows binaryRationalWord))
      (encodedRows binaryRationalWord) List.flatten := by
  let F := wordFilterMap_polytime (id : Option (Option RationalWordLetter) → _) none
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have h := F.outputsFun (encodedRows (encodedRows binaryRationalWord) p)
  change TM2OutputsInTime F.tm _ (some (((encodedRows (encodedRows binaryRationalWord) p).filterMap id).map _)) _ at h
  rw [flattenMatrixWords] at h
  exact h

/-- Emit all rational words of the HNN gate table from the original
arbitrary-wire input, using the computed schedule and common gate factor. -/
noncomputable def hnnPairGateTable_polytime :
    TM2ComputableInPolyTime hnnPairScheduleEncoding (encodedRows binaryRationalWord) hnnPairGateTableWords := by
  let A := machineComposition_polytime hnnPairGateMatrixInput_polytime
    (machineMapRows_polytime rawHNNGateMatrix_polytime (.inl none)) none
  let F := machineComposition_polytime A flattenMatrixWords_polytime none
  exact F

private def matrixWords (G : Matrix (Fin 4) (Fin 4) BinaryGaussianRat) : List BinaryRational :=
  (List.ofFn fun i : Fin 4 => (List.ofFn fun j : Fin 4 => [(G i j).re,(G i j).im]).flatten).flatten

private theorem rawHNNGateMatrixWords_eq_matrixWords (p : RawHNNGateMatrixInput) :
    rawHNNGateMatrixWords p=matrixWords (rawScheduledGateMatrix p.factor p.gate) := by
  simp only [rawHNNGateMatrixWords,rawGateMatrixIndices,matrixWords,List.map_flatten,List.map_ofFn,List.map_map,
    Function.comp_def,List.map_cons,List.map_nil,Bool.false_eq_true,ite_false,ite_true]

theorem hnnPairGateTableWords_exact (p : HNNPairScheduleInput) :
    let q := pairClockNumbers p
    let r := (binaryHNNSetup q.length q.history).1.precision
    let g := (routeCircuitWithWork p.gates).1
    hnnPairGateTableWords p=(List.ofFn fun i => matrixWords ((binaryHNNGateTable g r).1 i)).flatten := by
  dsimp only
  unfold hnnPairGateTableWords pairGateRows
  rw [hnnPairPhysicalSlots_exact,List.flatMap_map,List.flatMap_map,List.flatMap_def]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_map,List.length_range,List.length_ofFn]
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn,rawHNNGateMatrixWords_eq_matrixWords,
      gateHeader,binaryHNNGateTable,eagerFiniteVector_eq,eagerFiniteMatrix_eq,rawScheduledGateMatrix]
    cases hnnWireGateSlot p.width (routeCircuitWithWork p.gates).1 i <;> rfl

end QMA1D

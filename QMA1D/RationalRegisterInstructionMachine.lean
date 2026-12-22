import QMA1D.TuringMachineUniform
import QMA1D.RationalRegisterBinaryMachine

/-! A single machine for the finite opcode alphabet of the rational register
language. Operand addresses are read from the tape on every call. -/

namespace QMA1D

open Turing

inductive RationalRegisterOpcode
  | add | mul | neg | inv | floor | selectNegative | noop
  deriving DecidableEq

instance : Fintype RationalRegisterOpcode :=
  ⟨{.add,.mul,.neg,.inv,.floor,.selectNegative,.noop},by intro k; cases k <;> decide⟩

abbrev RationalInstructionLetter := RationalRegisterOpcode ⊕ RationalRegisterBinaryLetter
private abbrev Cell := RegisterCell RationalWordLetter
private abbrev Both := Cell ⊕ Cell
private abbrev CandidateCell := Both ⊕ (Both ⊕ (Both ⊕ Cell))

def instantiateRationalOpcode {r : ℕ} (p : RationalBinaryRegisterCommand r) :
    RationalRegisterOpcode → Option (RationalInstruction r)
  | .add => some (.add p.destination p.left p.right)
  | .mul => some (.mul p.destination p.left p.right)
  | .neg => some (.neg p.destination p.left)
  | .inv => some (.inv p.destination p.left)
  | .floor => some (.floor p.destination p.left)
  | .selectNegative => some (.selectNegative p.destination p.test p.left p.right)
  | .noop => none

def rationalRegisterExecute {r : ℕ} (p : RationalBinaryRegisterCommand r)
    (op : RationalRegisterOpcode) : Fin r → BinaryRational :=
  match instantiateRationalOpcode p op with
  | some i => (i.runBinary p.registers).1
  | none => p.registers

def rationalRegisterInstructionInput {r : ℕ} (p : RationalRegisterOpcode × RationalBinaryRegisterCommand r) :
    List RationalInstructionLetter :=
  .inl p.1::(rationalBinaryRegisterInput p.2).map Sum.inr

private def identityTapePart : RationalRegisterBinaryLetter → Option Cell :=
  Sum.elim (fun _ => none) some

private noncomputable def registerNoop_polytime (r : ℕ) :
    TM2ComputableInPolyTime (rationalBinaryRegisterInput (r := r)) rationalRegisterTape
      (fun p => p.registers) := by
  let F := wordFilterMap_polytime identityTapePart (some none)
  refine {tm:=F.tm,inputAlphabet:=F.inputAlphabet,outputAlphabet:=F.outputAlphabet,time:=F.time,outputsFun:=?_}
  intro p
  have he : (rationalBinaryRegisterInput p).filterMap identityTapePart=rationalRegisterTape p.registers := by
    have hz (x : RationalRegisterRole) (n : ℕ) : (List.replicate n (.inl x)).filterMap identityTapePart=[] := by
      induction n <;> simp [List.replicate_succ,List.filterMap_cons,identityTapePart, *]
    simp only [rationalBinaryRegisterInput,List.filterMap_append,hz,List.nil_append]
    simp only [List.filterMap_map,Function.comp_def,identityTapePart,Sum.elim_inr]
    simp
  simpa only [he] using F.outputsFun (rationalBinaryRegisterInput p)

private def candidatePairTape {r : ℕ} (p : RationalBinaryRegisterCommand r)
    (a b : RationalRegisterOpcode) : List Both :=
  (rationalRegisterTape (rationalRegisterExecute p a)).map Sum.inl++
    (rationalRegisterTape (rationalRegisterExecute p b)).map Sum.inr

private def candidateTape {r : ℕ} (p : RationalBinaryRegisterCommand r) : List CandidateCell :=
  (candidatePairTape p .add .mul).map Sum.inl++
    ((candidatePairTape p .neg .inv).map Sum.inl++
      ((candidatePairTape p .floor .selectNegative).map Sum.inl++
        (rationalRegisterTape p.registers).map Sum.inr).map Sum.inr).map Sum.inr

private noncomputable def candidateTape_polytime (r : ℕ) :
    TM2ComputableInPolyTime (rationalBinaryRegisterInput (r := r)) (fun ys : List CandidateCell => ys) candidateTape := by
  let z := (Sum.inr (some none) : RationalRegisterBinaryLetter)
  let c : Cell := some none
  let t : Both := .inl c
  let A := machineEncodedFanout_polytime (rationalRegisterAddInstruction_polytime r)
    (rationalRegisterMultiplyInstruction_polytime r) z c c
  let B := machineEncodedFanout_polytime (rationalRegisterNegateInstruction_polytime r)
    (rationalRegisterReciprocalInstruction_polytime r) z c c
  let C := machineEncodedFanout_polytime (rationalRegisterFloorInstruction_polytime r)
    (rationalRegisterSelectInstruction_polytime r) z c c
  let D := machineEncodedFanout_polytime C (registerNoop_polytime r) z t c
  let E := machineEncodedFanout_polytime B D z t (.inl t)
  let F := machineEncodedFanout_polytime A E z t (.inl t)
  exact F

private def candidateCell (x : CandidateCell) : RationalRegisterOpcode × Cell :=
  match x with
  | .inl (.inl c) => (.add,c)
  | .inl (.inr c) => (.mul,c)
  | .inr (.inl (.inl c)) => (.neg,c)
  | .inr (.inl (.inr c)) => (.inv,c)
  | .inr (.inr (.inl (.inl c))) => (.floor,c)
  | .inr (.inr (.inl (.inr c))) => (.selectNegative,c)
  | .inr (.inr (.inr c)) => (.noop,c)

private def pickCandidate (op : RationalRegisterOpcode) (x : CandidateCell) : Option Cell :=
  if (candidateCell x).1=op then some (candidateCell x).2 else none

private theorem candidateTape_exact {r : ℕ} (p : RationalBinaryRegisterCommand r) (op : RationalRegisterOpcode) :
    (candidateTape p).filterMap (pickCandidate op)=rationalRegisterTape (rationalRegisterExecute p op) := by
  cases op <;>
    simp [candidateTape,candidatePairTape,pickCandidate,candidateCell,List.map_append,List.map_map,
      List.filterMap_append,List.filterMap_map,Function.comp_def,rationalRegisterExecute,instantiateRationalOpcode]

private def instructionSource : RationalInstructionLetter → Option RationalRegisterBinaryLetter :=
  Sum.elim (fun _ => none) some

private theorem instructionSource_exact {r : ℕ} (p : RationalRegisterOpcode × RationalBinaryRegisterCommand r) :
    (rationalRegisterInstructionInput p).filterMap instructionSource=rationalBinaryRegisterInput p.2 := by
  simp only [rationalRegisterInstructionInput,List.filterMap_cons,List.filterMap_map,Function.comp_def,
    instructionSource,Sum.elim_inl,Sum.elim_inr]
  simp

private def instructionSelect (op : RationalRegisterOpcode) (x : RationalInstructionLetter ⊕ CandidateCell) :
    RationalRegisterOpcode × Option Cell :=
  match x with
  | .inl (.inl a) => (a,none)
  | .inl (.inr _) => (op,none)
  | .inr x => (op,pickCandidate op x)

private def instructionSelection (xs : List (RationalInstructionLetter ⊕ CandidateCell)) : List Cell :=
  columnScan instructionSelect (fun _ => []) .noop xs

private noncomputable def instructionSelection_polytime :
    TM2ComputableInPolyTime (fun xs : List (RationalInstructionLetter ⊕ CandidateCell) => xs)
      (fun ys : List Cell => ys) instructionSelection := by
  let F := columnScanOptional_polytime .noop instructionSelect (fun _ => none) (some none)
  let G := machineComposition_polytime F (wordReverse_polytime (some none : Cell)) (some none)
  have he : List.reverse ∘ (fun xs => (instructionSelection xs).reverse)=instructionSelection := by
    funext xs
    exact List.reverse_reverse _
  exact he ▸ G

private theorem instructionSelect_ignore (xs : List RationalRegisterBinaryLetter)
    (rest : List (RationalInstructionLetter ⊕ CandidateCell)) (op : RationalRegisterOpcode) :
    columnScan instructionSelect (fun _ => []) op (xs.map (fun x => .inl (.inr x))++rest)=
      columnScan instructionSelect (fun _ => []) op rest := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,List.cons_append,columnScan,instructionSelect,Option.toList,
      List.nil_append,ih]

private theorem instructionSelect_candidates (xs : List CandidateCell) (op : RationalRegisterOpcode) :
    columnScan instructionSelect (fun _ => []) op (xs.map Sum.inr)=xs.filterMap (pickCandidate op) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : pickCandidate op a <;> simp [columnScan,instructionSelect,ih,h]

private theorem instructionSelection_exact {r : ℕ} (p : RationalRegisterOpcode × RationalBinaryRegisterCommand r) :
    instructionSelection ((rationalRegisterInstructionInput p).map Sum.inl++(candidateTape p.2).map Sum.inr)=
      rationalRegisterTape (rationalRegisterExecute p.2 p.1) := by
  simp only [instructionSelection,rationalRegisterInstructionInput,List.map_cons,List.cons_append,List.map_map,
    Function.comp_def,columnScan,instructionSelect,Option.toList,List.nil_append]
  rw [instructionSelect_ignore,instructionSelect_candidates,candidateTape_exact]

/-- A polynomial-time machine for one interpreter step on rational registers,
including the opcode dispatch and the addressed update. -/
noncomputable def rationalRegisterInstruction_polytime (r : ℕ) :
    TM2ComputableInPolyTime (rationalRegisterInstructionInput (r := r)) rationalRegisterTape
      (fun p => rationalRegisterExecute p.2 p.1) := by
  let F := wordFilterMap_polytime instructionSource (.inr (some none))
  let G : TM2ComputableInPolyTime (rationalRegisterInstructionInput (r := r)) rationalBinaryRegisterInput Prod.snd := by
    refine {tm:=F.tm,inputAlphabet:=F.inputAlphabet,outputAlphabet:=F.outputAlphabet,time:=F.time,outputsFun:=?_}
    intro p
    simpa only [instructionSource_exact] using F.outputsFun (rationalRegisterInstructionInput p)
  let A := machineComposition_polytime G (candidateTape_polytime r) (.inr (some none))
  let B := machineKeepInput_polytime A (.inl .noop) (.inr (.inr (.inr (some none))))
  let C := machineComposition_polytime B instructionSelection_polytime (.inl (.inl .noop))
  refine {tm:=C.tm,inputAlphabet:=C.inputAlphabet,outputAlphabet:=C.outputAlphabet,time:=C.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,instructionSelection_exact] using C.outputsFun p

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem candidateTapeHardware_uniform (r s : ℕ) :
    machineHardware (candidateTape_polytime r)=machineHardware (candidateTape_polytime s) := by
  unfold candidateTape_polytime
  apply encodedFanoutHardware_congr
  · apply encodedFanoutHardware_congr
    · rfl
    · rfl
  · apply encodedFanoutHardware_congr
    · apply encodedFanoutHardware_congr
      · rfl
      · rfl
    · apply encodedFanoutHardware_congr
      · apply encodedFanoutHardware_congr
        · rfl
        · exact rationalRegisterSelectHardware_uniform r s
      · rfl

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rationalRegisterInstructionHardware_uniform (r s : ℕ) :
    machineHardware (rationalRegisterInstruction_polytime r)=
      machineHardware (rationalRegisterInstruction_polytime s) := by
  unfold rationalRegisterInstruction_polytime
  apply compositionHardware_congr
  · apply keepInputHardware_congr
    apply compositionHardware_congr
    · rfl
    · exact candidateTapeHardware_uniform r s
  · rfl

end QMA1D

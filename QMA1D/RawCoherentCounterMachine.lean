import QMA1D.CounterProgramMachine
import QMA1D.RawCoherentLayoutMachine
import QMA1D.CoherentControlMachine

/-! Generate the counter's reversible instruction tape from the original verifier input. -/

namespace QMA1D

open Turing

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

private def rawVerifierCutoff {gapBound : UnaryArithmetic} (p : RawVerifierPromiseInput gapBound) : ℕ :=
  min (binaryRationalVerifier p.input.chain p.input.bounds.lower p.input.bounds.upper).1.sampler.threshold
    (verifierLayoutRounds p+1)

private noncomputable def rawVerifierCutoff_polytime (gapBound : UnaryArithmetic) :
    TM2ComputableInPolyTime (rawVerifierPromiseTape (gapBound := gapBound)) unaryRationalWord rawVerifierCutoff := by
  let F := wordFilterMap_polytime (Sum.elim (fun _ : Unit => none) (some : Unit → Option Unit)) ()
  let G : TM2ComputableInPolyTime (rawVerifierUnaryCountTape (gapBound := gapBound)) unaryRationalWord
      rawVerifierCutoff := by
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    have h := F.outputsFun (rawVerifierUnaryCountTape p)
    change TM2OutputsInTime F.tm _ (some ((taggedRight (rawVerifierUnaryCountTape p)).map _)) _ at h
    change TM2OutputsInTime F.tm _ (some ((taggedRight
      ((unaryRationalWord (verifierLayoutRounds p)).map Sum.inl++
        (unaryRationalWord (rawVerifierCutoff p)).map Sum.inr)).map _)) _ at h
    rw [taggedRight_concat] at h
    exact h
  let R := machineComposition_polytime (rawVerifierUnaryCounts_polytime gapBound) G (.inl ())
  exact R

private def rawCounterDimensions {gapBound : UnaryArithmetic}
    (p : RawVerifierPromiseInput gapBound) : CounterDimensions :=
  ⟨rawCoherentReplicaWidth p,verifierLayoutRounds p,rawVerifierCutoff p,
    rawCoherentCopyWidth p.input,rawCoherentReadoutAddress p.input⟩

private noncomputable def rawCounterDimensions_polytime (gapBound : UnaryArithmetic) :
    TM2ComputableInPolyTime (rawVerifierPromiseTape (gapBound := gapBound)) CounterDimensions.word
      rawCounterDimensions := by
  let lift {f : RawVerifierInstance → ℕ}
      (F : TM2ComputableInPolyTime rawVerifierInputTape unaryRationalWord f) :
      TM2ComputableInPolyTime (rawVerifierPromiseTape (gapBound := gapBound)) unaryRationalWord
        (fun p => f p.input) :=
    {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=fun p => F.outputsFun p.input}
  let field {f : RawVerifierPromiseInput gapBound → ℕ}
      (F : TM2ComputableInPolyTime rawVerifierPromiseTape unaryRationalWord f) (j : Fin 5) :=
    machineMapOutputLetters_polytime F (fun _ => j) () 0
  let a := verifierLayoutBlank
  let E := field (lift rawCoherentReadout_polytime) 4
  let D := machineCollect_polytime (field (lift rawCoherentCopyWidth_polytime) 3) E a 0
  let C := machineCollect_polytime (field (rawVerifierCutoff_polytime gapBound) 2) D a 0
  let B := machineCollect_polytime (field (verifierLayoutRounds_polytime gapBound) 1) C a 0
  let F := machineCollect_polytime (field (rawCoherentReplicaWidth_polytime gapBound) 0) B a 0
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  simpa only [id,CounterDimensions.word,rawCounterDimensions,unaryRationalWord,List.map_replicate,
    List.append_assoc] using F.outputsFun p

def rawCoherentCounterParameters {gapBound : UnaryArithmetic}
    (p : RawVerifierPromiseInput gapBound) : CoherentCounterMachineInput :=
  ⟨trialWidth (rawCoherentNumerators p.input) p.input.bounds.sites,verifierLayoutRounds p,
    (binaryRationalVerifier p.input.chain p.input.bounds.lower p.input.bounds.upper).1.sampler.threshold,
    trialOutput (rawCoherentNumerators p.input) p.input.bounds.sites⟩

private theorem counterProgram_exact (s : CounterDimensions) (q : CoherentCounterMachineInput)
    (hb : (List.range s.repetitions).map (fun i => i*s.trialWidth+s.readout)=
      repeatedReadoutSlots q.repetitions q.trialOutput)
    (hw : repeatedRegisterWidth q.trialWidth q.repetitions=s.width)
    (ht : s.cutoff=min q.threshold ((repeatedReadoutSlots q.repetitions q.trialOutput).length+1)) :
    counterProgramWord s=coherentCounterTape q := by
  let bits := repeatedReadoutSlots q.repetitions q.trialOutput
  have h := compileAcceptanceCount_schedule s.width s.cutoff s.repetitions
    (fun i => i*s.trialWidth+s.readout)
  have hc : compileAcceptanceCount bits s.cutoff s.width=compileAcceptanceCount bits q.threshold s.width := by
    rw [ht,compileAcceptanceCount_clip]
  rw [hb,hc] at h
  change controlRowsWord s.finalWidth _ =
    controlRowsWord (compileAcceptanceCount bits q.threshold (repeatedRegisterWidth q.trialWidth q.repetitions)).next
      (compileAcceptanceCount bits q.threshold (repeatedRegisterWidth q.trialWidth q.repetitions)).gates
  rw [hw]
  exact congrArg₂ controlRowsWord h.2.symm h.1.symm

attribute [local irreducible] binaryRationalVerifier rawCoherentNumerators
  counterProgramWord coherentCounterTape

private theorem rawCounterProgram_exact {gapBound : UnaryArithmetic} (p : RawVerifierPromiseInput gapBound) :
    counterProgramWord (rawCounterDimensions p)=coherentCounterTape (rawCoherentCounterParameters p) := by
  let s := rawCounterDimensions p
  let q := rawCoherentCounterParameters p
  have hb : (List.range s.repetitions).map (fun i => i*s.trialWidth+s.readout)=
      repeatedReadoutSlots q.repetitions q.trialOutput := rawCoherentReadoutAddresses_exact p
  have hw : repeatedRegisterWidth q.trialWidth q.repetitions=s.width := rfl
  have hr : (repeatedReadoutSlots q.repetitions q.trialOutput).length=verifierLayoutRounds p := List.length_ofFn
  have hCut : s.cutoff=min q.threshold (verifierLayoutRounds p+1) := rfl
  exact counterProgram_exact s q hb hw (by rw [hr]; exact hCut)

attribute [local irreducible] rawCounterDimensions_polytime counterProgram_polytime

def rawCoherentGeneratedCounterTape {gapBound : UnaryArithmetic}
    (p : RawVerifierPromiseInput gapBound) : List (Option ReversibleControlLetter) :=
  counterProgramWord (rawCounterDimensions p)

noncomputable def rawCoherentGeneratedCounterTape_polytime (gapBound : UnaryArithmetic) :
    TM2ComputableInPolyTime (rawVerifierPromiseTape (gapBound := gapBound)) id rawCoherentGeneratedCounterTape :=
  @machineComposition_polytime (RawVerifierPromiseInput gapBound) CounterDimensions
    (List (Option ReversibleControlLetter))
    (RawVerifierBoundsLetter ⊕ Option RawVerifierCoefficientLetter) (Fin 5) (Option ReversibleControlLetter)
    rawVerifierPromiseTape CounterDimensions.word id rawCounterDimensions counterProgramWord
    (rawCounterDimensions_polytime gapBound) counterProgram_polytime 0

theorem rawCoherentGeneratedCounterTape_exact {gapBound : UnaryArithmetic} (p : RawVerifierPromiseInput gapBound) :
    rawCoherentGeneratedCounterTape p=coherentCounterTape (rawCoherentCounterParameters p) :=
  rawCounterProgram_exact p

private noncomputable def counterTapeCongr {X Y A B : Type} {input : X → List A}
    {old : X → List B} {word : Y → List B} {result : X → Y}
    (F : TM2ComputableInPolyTime input id old) (h : ∀ p, old p=word (result p)) :
    TM2ComputableInPolyTime input word result := by
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have he := F.outputsFun p
  change TM2OutputsInTime F.tm _ (some ((old p).map _)) _ at he
  rw [h p] at he
  exact he

/-- Generate every counter instruction record from the original chain and
bounds. The machine uses the computed cutoff and replica-register offsets. -/
noncomputable def rawCoherentCounterTape_polytime (gapBound : UnaryArithmetic) :
    TM2ComputableInPolyTime (rawVerifierPromiseTape (gapBound := gapBound)) coherentCounterTape
      rawCoherentCounterParameters :=
  @counterTapeCongr (RawVerifierPromiseInput gapBound) CoherentCounterMachineInput
    (RawVerifierBoundsLetter ⊕ Option RawVerifierCoefficientLetter) (Option ReversibleControlLetter)
    rawVerifierPromiseTape rawCoherentGeneratedCounterTape coherentCounterTape rawCoherentCounterParameters
    (rawCoherentGeneratedCounterTape_polytime gapBound) rawCoherentGeneratedCounterTape_exact

/-- Compile the generated counter records into the verifier's quantum gate word. -/
noncomputable def rawCoherentCounterGates_polytime (gapBound : UnaryArithmetic) :=
  machineComposition_polytime (rawCoherentCounterTape_polytime gapBound) coherentVerifierCounterGates_polytime none

end QMA1D

import QMA1D.CoherentTrialCompiler
import QMA1D.CoherentRepeatVerifier
import QMA1D.ReversibleControlMachine

/-! Connect the coherent verifier's two Boolean control programs to the
finite quantum control compiler. -/

namespace QMA1D

open Turing

def trialSelectorMachineInput (zs : List ℤ) : ReversibleControlMachineInput :=
  ⟨(trialSelector zs).next,(trialSelector zs).gates,(trialSelector_valid zs).2⟩

def trialSelectorTape (zs : List ℤ) : List (Option ReversibleControlLetter) :=
  reversibleControlEncoding (trialSelectorMachineInput zs)

/-- Lower the trial selector's reversible instructions to its quantum gates. -/
noncomputable def trialSelectorGates_polytime :
    TM2ComputableInPolyTime trialSelectorTape
      (fun p : Σ w, List (CircuitPairInstruction w) => circuitPairTape p.2)
      (fun zs => ⟨trialSelectorWidth zs,trialSelectorGates zs⟩) := by
  let G := pairedControlProgram_polytime
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  exact G.outputsFun (trialSelectorMachineInput p)

structure CoherentCounterMachineInput where
  trialWidth : ℕ
  repetitions : ℕ
  threshold : ℕ
  trialOutput : Fin trialWidth

private def coherentCounterControlProgram (p : CoherentCounterMachineInput) : ReversibleControlMachineInput :=
  let bits := repeatedReadoutSlots p.repetitions p.trialOutput
  let w := repeatedRegisterWidth p.trialWidth p.repetitions
  let R := compileAcceptanceCount bits p.threshold w
  ⟨R.next,R.gates,(compileAcceptanceCount_exact bits p.threshold w
    (repeatedReadoutSlots_below p.repetitions p.trialOutput)).2.1⟩

def coherentCounterTape (p : CoherentCounterMachineInput) : List (Option ReversibleControlLetter) :=
  reversibleControlEncoding (coherentCounterControlProgram p)

/-- Lower the acceptance counter's reversible instructions to the same gates
that precede the coherent verifier's single final measurement. -/
noncomputable def coherentVerifierCounterGates_polytime :
    TM2ComputableInPolyTime coherentCounterTape
      (fun p : Σ w, List (CircuitPairInstruction w) => circuitPairTape p.2)
      (fun p => ⟨coherentVerifierWidth p.repetitions p.threshold p.trialOutput,
        coherentVerifierCounterGates p.repetitions p.threshold p.trialOutput⟩) := by
  let G := pairedControlProgram_polytime
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  exact G.outputsFun (coherentCounterControlProgram p)

theorem coherentCounterTape_length_le (p : CoherentCounterMachineInput) :
    let m := p.repetitions
    let W := repeatedRegisterWidth p.trialWidth m
    (coherentCounterTape p).length≤(1+15*(m*m))*(W+5+5*(m*m)) := by
  intro m W
  let R := coherentCounterControlProgram p
  have h := compileAcceptanceCount_size (repeatedReadoutSlots m p.trialOutput) p.threshold W
  have hl : (repeatedReadoutSlots m p.trialOutput).length=m := List.length_ofFn
  rw [hl] at h
  have hw : R.width≤W+2+5*(m*m) := h.1
  have hg : R.gates.length≤1+15*(m*m) := h.2
  exact (reversibleControlEncoding_length_le R).trans (Nat.mul_le_mul hg (by omega))

end QMA1D

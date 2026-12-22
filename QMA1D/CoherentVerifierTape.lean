import QMA1D.CoherentAssemblyMachine
import QMA1D.CoherentReadoutMachine
import QMA1D.CoherentXYZVerifier

/-! Match the finite tape-machine output to the circuit used by the
coherent acceptance and resource theorems. -/

namespace QMA1D

open Turing

structure DyadicCoherentMachineInput where
  sites : ℕ
  chain : DyadicXYZChain sites
  repetitions : ℕ
  threshold : ℕ

private def preparedVerifierAssembly (p : DyadicCoherentMachineInput) : CoherentAssemblyMachineInput :=
  ⟨trialWidth p.chain.coefficientList p.sites,
    coherentTrialCircuit p.chain.coefficientList p.chain.coherentTrialTerms,
    p.repetitions,p.threshold,trialOutput p.chain.coefficientList p.sites⟩

def dyadicCoherentAssemblyEncoding (p : DyadicCoherentMachineInput) :=
  coherentAssemblyEncoding (preparedVerifierAssembly p)

def dyadicCoherentVerifierGateTape (p : DyadicCoherentMachineInput) : List (Option CircuitPairLetter) :=
  circuitPairTape (dyadicCoherentVerifierCircuit p.chain p.repetitions p.threshold)

/-- On prepared replica and counter records, the finite machine outputs
the exact pair-circuit tape whose acceptance is verified. -/
noncomputable def dyadicCoherentVerifierAssembly_polytime :
    TM2ComputableInPolyTime dyadicCoherentAssemblyEncoding dyadicCoherentVerifierGateTape id := by
  let F := coherentVerifierAssembly_polytime
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  exact F.outputsFun (preparedVerifierAssembly p)

private def preparedVerifierTrial (p : DyadicCoherentMachineInput) : CoherentTrialMachineInput :=
  ⟨p.chain.coefficientList,p.sites,p.chain.coherentTrialTerms⟩

def dyadicCoherentTrialEncoding (p : DyadicCoherentMachineInput) :=
  coherentTrialEncoding (preparedVerifierTrial p)

def dyadicCoherentTrialGateTape (p : DyadicCoherentMachineInput) : List (Option CircuitPairLetter) :=
  circuitPairTape (coherentTrialCircuit p.chain.coefficientList p.chain.coherentTrialTerms)

/-- On prepared coin, selector and Pauli records, the finite machine outputs
the exact trial gate tape used by replica assembly. -/
noncomputable def dyadicCoherentTrialCircuit_polytime :
    TM2ComputableInPolyTime dyadicCoherentTrialEncoding dyadicCoherentTrialGateTape id := by
  let F := coherentTrialCircuit_polytime
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  exact F.outputsFun (preparedVerifierTrial p)

private def preparedVerifierProgram (p : DyadicCoherentMachineInput) : CoherentVerifierMachineInput :=
  ⟨preparedVerifierTrial p,p.repetitions,p.threshold⟩

def dyadicCoherentVerifierProgramEncoding (p : DyadicCoherentMachineInput) :=
  coherentVerifierProgramEncoding (preparedVerifierProgram p)

/-- The complete gate-emission circuit compiler for the prepared dyadic
trial and counter program records. Replica offsets are computed on the tape. -/
noncomputable def dyadicCoherentVerifierProgram_polytime :
    TM2ComputableInPolyTime dyadicCoherentVerifierProgramEncoding dyadicCoherentVerifierGateTape id := by
  let F := coherentVerifierProgram_polytime
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  exact F.outputsFun (preparedVerifierProgram p)

/-- The same gate compiler followed by arbitrary-wire routing. -/
noncomputable def dyadicCoherentVerifierRouted_polytime :
    TM2ComputableInPolyTime dyadicCoherentVerifierProgramEncoding
      (fun p : Σ w, FiniteAdjacentCircuit w => adjacentCircuitWord p.2)
      (fun p => ⟨coherentVerifierWidth p.repetitions p.threshold (trialOutput p.chain.coefficientList p.sites),
        (routeCircuitWithWork (dyadicCoherentVerifierCircuit p.chain p.repetitions p.threshold)).1⟩) := by
  let F := dyadicCoherentVerifierProgram_polytime
  let A : TM2ComputableInPolyTime dyadicCoherentVerifierProgramEncoding
      (fun g : Σ w, List (CircuitPairInstruction w) => circuitPairTape g.2)
      (fun p => ⟨coherentVerifierWidth p.repetitions p.threshold (trialOutput p.chain.coefficientList p.sites),
        dyadicCoherentVerifierCircuit p.chain p.repetitions p.threshold⟩) :=
    {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=F.outputsFun}
  let G := machineComposition_polytime A routeCircuitUniform_polytime none
  exact G

/-- The gate compiler's prepared tape has polynomial length in the trial
width, coin count, term count and number of repetitions. -/
theorem dyadicCoherentVerifierProgramEncoding_length_le (p : DyadicCoherentMachineInput) :
    let m := p.repetitions
    let zs := p.chain.coefficientList
    let W := trialWidth zs p.sites
    let W₀ := trialSelectorWidth zs
    let k := dyadicVerifierSamplingBits zs
    let B := (zs.length+1)*(4+6*(k+1))
    (dyadicCoherentVerifierProgramEncoding p).length≤
      k*(W₀+3)+3*B*(W₀+3)+(5*zs.length+1)*(W+3)+(m+W)+
        (1+15*(m*m))*(m*W+5+5*(m*m)) :=
  coherentVerifierProgramEncoding_length_le (preparedVerifierProgram p)

end QMA1D

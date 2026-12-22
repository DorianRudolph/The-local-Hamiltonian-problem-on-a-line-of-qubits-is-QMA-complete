import QMA1D.RawCoherentCoinMachine
import QMA1D.RawSelectorMachine
import QMA1D.RawCoherentReadoutMachine
import QMA1D.RawCoherentCounterMachine
import QMA1D.CoherentVerifierTape

/-! Compose the coherent verifier from the original chain and threshold words. -/

namespace QMA1D

open Turing

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def rawCoherentTrialGateTape (p : RawVerifierInstance) : List (Option CircuitPairLetter) :=
  let q := rawCoherentTrialInput p
  circuitPairTape (coherentTrialCircuit q.1 q.2.2)

private theorem pairTape_lift (w n : ℕ) (g : List (CircuitPairInstruction w)) :
    circuitPairTape (g.map (CircuitPairInstruction.liftLeft n))=circuitPairTape g := by
  simp only [circuitPairTape,encodedRows,List.flatMap_map]
  rfl

noncomputable def rawCoherentTrialGates_polytime :
    TM2ComputableInPolyTime rawVerifierInputTape rawCoherentTrialGateTape id := by
  let a := verifierLayoutBlank
  let A := machineCollect_polytime rawCoherentCoinGates_polytime rawCoherentSelectorGates_polytime a none
  let F := machineCollect_polytime A rawCoherentReadoutGates_polytime a none
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have he : rawCoherentTrialGateTape p =
      (circuitPairTape (trialCoinGates (rawCoherentNumerators p))++
       circuitPairTape (trialSelectorGates (rawCoherentNumerators p)))++
       circuitPairTape (trialReadoutGates (rawCoherentTrialInput p).1 (rawCoherentTrialInput p).2.2) := by
    have hAppend {w : ℕ} (g h : List (CircuitPairInstruction w)) :
        circuitPairTape (g++h)=circuitPairTape g++circuitPairTape h := by
      simp only [circuitPairTape,encodedRows,List.flatMap_append]
    simp only [rawCoherentTrialGateTape,coherentTrialCircuit,hAppend,pairTape_lift,List.append_assoc]
    rfl
  simpa only [Function.comp_def,id,he] using F.outputsFun p

private def rawCoherentAssemblyInput {gapBound : UnaryArithmetic}
    (p : RawVerifierPromiseInput gapBound) : CoherentAssemblyMachineInput :=
  let q := rawCoherentTrialInput p.input
  let c := rawCoherentCounterParameters p
  ⟨trialWidth q.1 q.2.1,coherentTrialCircuit q.1 q.2.2,verifierLayoutRounds p,c.threshold,
    trialOutput q.1 q.2.1⟩

attribute [local irreducible] binaryRationalVerifier rawCoherentNumerators
  rawCoherentTrialGates_polytime rawCoherentCopyOffsets_polytime rawCoherentCounterTape_polytime

private noncomputable def assemblyWordCongr {X Y Z A B : Type} {input : X → List A}
    {oldWord : Y → List B} {word : Z → List B} {f : X → Y} {g : X → Z}
    (F : TM2ComputableInPolyTime input oldWord f) (h : ∀ p, oldWord (f p)=word (g p)) :
    TM2ComputableInPolyTime input word g := by
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have he := F.outputsFun p
  rw [h p] at he
  exact he

private noncomputable def rawCoherentReplicaTape_polytime (gapBound : UnaryArithmetic) :
    TM2ComputableInPolyTime (rawVerifierPromiseTape (gapBound := gapBound)) coherentSharedTrialEncoding
      rawCoherentAssemblyInput := by
  let A : TM2ComputableInPolyTime (rawVerifierPromiseTape (gapBound := gapBound))
      rawCoherentTrialGateTape RawVerifierPromiseInput.input :=
    {toTM2ComputableAux:=rawCoherentTrialGates_polytime.toTM2ComputableAux,
      time:=rawCoherentTrialGates_polytime.time,outputsFun:=fun p => rawCoherentTrialGates_polytime.outputsFun p.input}
  let F := machineEncodedFanout_polytime A (rawCoherentCopyOffsets_polytime gapBound) verifierLayoutBlank none none
  refine assemblyWordCongr F (fun p => ?_)
  have hr : (rawCoherentAssemblyInput p).repetitions=verifierLayoutRounds p := rfl
  have hw : (rawCoherentAssemblyInput p).width=rawCoherentCopyWidth p.input := rfl
  have ht : circuitPairTape (rawCoherentAssemblyInput p).trial=rawCoherentTrialGateTape p.input := rfl
  simp only [coherentSharedTrialEncoding,rowFrameTaggedEncoding,hr,hw,ht,unaryOffsetRows]

private abbrev ReplicaLetter := Option CircuitPairLetter ⊕ Option Unit
private abbrev RawAssemblyLetter := ReplicaLetter ⊕ Option ReversibleControlLetter

private def rawCoherentAssemblyWord {gapBound : UnaryArithmetic} (p : RawVerifierPromiseInput gapBound) :
    List RawAssemblyLetter :=
  (coherentSharedTrialEncoding (rawCoherentAssemblyInput p)).map Sum.inl++
    (coherentCounterTape (rawCoherentCounterParameters p)).map Sum.inr

private theorem rawAssemblyWord_exact {gapBound : UnaryArithmetic} (p : RawVerifierPromiseInput gapBound) :
    rawCoherentAssemblyWord p=coherentSharedAssemblyEncoding (rawCoherentAssemblyInput p) := rfl

private noncomputable def rawCoherentAssemblyWord_polytime (gapBound : UnaryArithmetic) :
    TM2ComputableInPolyTime (rawVerifierPromiseTape (gapBound := gapBound)) id rawCoherentAssemblyWord :=
  @machineEncodedFanout_polytime (RawVerifierPromiseInput gapBound) CoherentAssemblyMachineInput
    CoherentCounterMachineInput (RawVerifierBoundsLetter ⊕ Option RawVerifierCoefficientLetter)
    ReplicaLetter (Option ReversibleControlLetter) inferInstance inferInstance inferInstance
    rawVerifierPromiseTape coherentSharedTrialEncoding
    coherentCounterTape rawCoherentAssemblyInput rawCoherentCounterParameters
    (rawCoherentReplicaTape_polytime gapBound) (rawCoherentCounterTape_polytime gapBound) verifierLayoutBlank (.inl none) none

/-- Starting with the original verifier input, generate all trial records,
replica offsets and counter records for the assembly machine. -/
noncomputable def rawCoherentAssemblyTape_polytime (gapBound : UnaryArithmetic) :
    TM2ComputableInPolyTime (rawVerifierPromiseTape (gapBound := gapBound)) coherentSharedAssemblyEncoding
      rawCoherentAssemblyInput :=
  @assemblyWordCongr (RawVerifierPromiseInput gapBound) (List RawAssemblyLetter) CoherentAssemblyMachineInput
    (RawVerifierBoundsLetter ⊕ Option RawVerifierCoefficientLetter) RawAssemblyLetter
    rawVerifierPromiseTape id coherentSharedAssemblyEncoding rawCoherentAssemblyWord rawCoherentAssemblyInput
    (rawCoherentAssemblyWord_polytime gapBound) rawAssemblyWord_exact

def rawCoherentVerifierGateTape {gapBound : UnaryArithmetic} (p : RawVerifierPromiseInput gapBound) :
    List (Option CircuitPairLetter) :=
  let R := (binaryRationalVerifier p.input.chain p.input.bounds.lower p.input.bounds.upper).1
  circuitPairTape (dyadicCoherentVerifierCircuit (R.chain.value.onMesh R.grid) R.sampler.rounds R.sampler.threshold)

private theorem rawAssemblyOutput_exact {gapBound : UnaryArithmetic} (p : RawVerifierPromiseInput gapBound) :
    circuitPairTape (coherentAssemblyOutput (rawCoherentAssemblyInput p))=rawCoherentVerifierGateTape p := by
  let R := (binaryRationalVerifier p.input.chain p.input.bounds.lower p.input.bounds.upper).1
  let M := R.chain.value.onMesh R.grid
  let n := p.input.bounds.sites
  let m := R.sampler.rounds
  let T := R.sampler.threshold
  let run (zs : List ℤ) (h : zs.length=xyzPauliTermCount n) : List (Option CircuitPairLetter) :=
    let term (i : Fin zs.length) := (xyzPauliTermIndex n).symm (Fin.cast h i)
    circuitPairTape (coherentVerifierCircuit (coherentTrialCircuit zs term) m T (trialOutput zs n))
  have hs : (rawCoherentNumerators p.input).length=xyzPauliTermCount n := by
    rw [rawCoherentNumerators_exact]
    exact List.length_ofFn
  have hh : rawCoherentNumerators p.input=M.coefficientList := rawCoherentNumerators_exact p.input
  have hL : circuitPairTape (coherentAssemblyOutput (rawCoherentAssemblyInput p))=
      run (rawCoherentNumerators p.input) hs := rfl
  have hR : rawCoherentVerifierGateTape p=run M.coefficientList List.length_ofFn := rfl
  rw [hL,hR]
  have go (xs ys : List ℤ) (hx : xs.length=xyzPauliTermCount n)
      (hy : ys.length=xyzPauliTermCount n) (h : xs=ys) : run xs hx=run ys hy := by
    cases h
    rfl
  exact go _ _ hs List.length_ofFn hh

/-- The gate tape produced from the original chain is the one used by the
coherent acceptance, completeness and soundness theorems. -/
noncomputable def rawCoherentVerifier_polytime (gapBound : UnaryArithmetic) :
    TM2ComputableInPolyTime (rawVerifierPromiseTape (gapBound := gapBound)) rawCoherentVerifierGateTape id := by
  let F := @machineComposition_polytime (RawVerifierPromiseInput gapBound) CoherentAssemblyMachineInput
    CoherentAssemblyMachineInput (RawVerifierBoundsLetter ⊕ Option RawVerifierCoefficientLetter)
    RawAssemblyLetter (Option CircuitPairLetter) rawVerifierPromiseTape coherentSharedAssemblyEncoding
    (fun p => circuitPairTape (coherentAssemblyOutput p)) rawCoherentAssemblyInput id
    (rawCoherentAssemblyTape_polytime gapBound) coherentSharedVerifierAssembly_polytime (.inl (.inl none))
  exact @assemblyWordCongr (RawVerifierPromiseInput gapBound) CoherentAssemblyMachineInput
    (RawVerifierPromiseInput gapBound) (RawVerifierBoundsLetter ⊕ Option RawVerifierCoefficientLetter)
    (Option CircuitPairLetter) rawVerifierPromiseTape (fun p => circuitPairTape (coherentAssemblyOutput p))
    rawCoherentVerifierGateTape (id ∘ rawCoherentAssemblyInput) id F rawAssemblyOutput_exact

/-- The gate tape generated from each promised raw input is the circuit
with the stated completeness and soundness bounds. -/
theorem rawCoherentVerifier_promises {gapBound : UnaryArithmetic} (p : RawVerifierPromiseInput gapBound) :
    let R := (binaryRationalVerifier p.input.chain p.input.bounds.lower p.input.bounds.upper).1
    let H := R.chain.value.onMesh R.grid
    let m := R.sampler.rounds
    let T := R.sampler.threshold
    (Emin p.input.chain.value.interpret.toMatrix≤(p.input.bounds.lower.value : ℝ) →
      ∃ v : (Fin m → SpinConfig 2 p.input.bounds.sites) → ℂ,
        vecNormSq v=1 ∧ (2/3 : ℝ)≤dyadicCoherentVerifierAcceptance H m T v) ∧
    ((p.input.bounds.upper.value : ℝ)≤Emin p.input.chain.value.interpret.toMatrix →
      ∀ v : (Fin m → SpinConfig 2 p.input.bounds.sites) → ℂ,
        vecNormSq v=1 → dyadicCoherentVerifierAcceptance H m T v≤1/3) := by
  let q := p.input
  let bound (upper : Bool) := if upper then q.bounds.upper.value else q.bounds.lower.value
  obtain ⟨d,hd⟩ := finiteRatEntryBits bound
  let w := q.width+d
  have hS : q.chain.scalar.Canonical ∧ RatFitsBits w q.chain.scalar.value :=
    ⟨q.scalarFits.1,ratFitsBits_mono (Nat.le_add_right ..) q.scalarFits.2⟩
  have hH : q.chain.coefficientsFit w := by
    refine ⟨?_,?_⟩
    · intro i a
      exact ⟨(q.coefficientsFit.1 i a).1,ratFitsBits_mono (Nat.le_add_right ..) (q.coefficientsFit.1 i a).2⟩
    · intro i a
      exact ⟨(q.coefficientsFit.2 i a).1,ratFitsBits_mono (Nat.le_add_right ..) (q.coefficientsFit.2 i a).2⟩
  have ha : q.bounds.lower.Canonical ∧ RatFitsBits w q.bounds.lower.value :=
    ⟨q.bounds.lowerCanonical,ratFitsBits_mono (Nat.le_add_left ..) (hd false)⟩
  have hb : q.bounds.upper.Canonical ∧ RatFitsBits w q.bounds.upper.value :=
    ⟨q.bounds.upperCanonical,ratFitsBits_mono (Nat.le_add_left ..) (hd true)⟩
  have h := binaryRationalCoherentVerifier_promises q.chain q.bounds.lower q.bounds.upper w
    (gapBound.eval q.bounds.sites+1) hS hH ha hb p.scalarZero p.exchangeFixed p.fieldsBounded
    p.ordered (Nat.succ_pos _) p.gap
  exact ⟨h.1,h.2.1⟩

end QMA1D

import QMA1D.CoherentReadoutMachine
import QMA1D.TuringMachineRowFrame

/-! Assemble a coherent verifier from its trial gate list and the counter's
reversible instructions. -/

namespace QMA1D

open Turing

set_option maxHeartbeats 1500000

private abbrev ShiftLetter := CircuitPairLetter ⊕ Unit

private def shiftPairStep (g : Option CircuitAdjacentGate) : ShiftLetter → Option CircuitAdjacentGate × Option CircuitPairLetter
  | .inl (.inr a) => (some a,none)
  | .inl (.inl b) => (g,some (.inl b))
  | .inr _ => (g,some (.inl (true,true)))

private def shiftedPairWord (xs : List ShiftLetter) : List CircuitPairLetter :=
  columnScan shiftPairStep (fun g => (g.map Sum.inr).toList) none xs

private noncomputable def shiftedPairWord_polytime :
    TM2ComputableInPolyTime (fun xs => xs) (fun ys => ys) shiftedPairWord := by
  let F := columnScanOptional_polytime none shiftPairStep (fun g => g.map Sum.inr) (.inl (false,false))
  let G := machineComposition_polytime F (wordReverse_polytime (.inl (false,false) : CircuitPairLetter)) (.inl (false,false))
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,id,shiftedPairWord,List.reverse_reverse] using G.outputsFun p

private def shiftPairEncoding (offset : ℕ) (xs : List CircuitPairLetter) : List ShiftLetter :=
  xs.map Sum.inl++List.replicate offset (.inr ())

private theorem shiftPairScan_columns (xs : List (Bool × Bool)) (ys : List ShiftLetter) :
    columnScan shiftPairStep (fun g => (g.map Sum.inr).toList) none (xs.map (fun b => .inl (.inl b))++ys)=
      xs.map Sum.inl++columnScan shiftPairStep (fun g => (g.map Sum.inr).toList) none ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (List.cons (Sum.inl a)) ih

private theorem shiftPairScan_offset (g : CircuitAdjacentGate) (n : ℕ) :
    columnScan shiftPairStep (fun g => (g.map Sum.inr).toList) (some g) (List.replicate n (.inr ()))=
      List.replicate n (.inl (true,true))++[.inr g] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Sum.inl (true,true)::columnScan shiftPairStep (fun g => (g.map Sum.inr).toList)
      (some g) (List.replicate n (.inr ()))=_
    rw [ih]
    rfl

private theorem zipWithSharedPrefix (i : ℕ) (a b : List Bool) :
    zipWithDefaults false false (List.replicate i true++a) (List.replicate i true++b)=
      List.replicate i (true,true)++zipWithDefaults false false a b := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [List.replicate_succ,List.cons_append,zipWithDefaults,ih]

private theorem shiftPairWord_exact {w : ℕ} (a : CircuitPairInstruction w) (i : ℕ) :
    shiftedPairWord (shiftPairEncoding i (circuitPairWord a))=circuitPairWord (a.liftRight i) := by
  let cols := (zipWithDefaults false false (List.replicate a.left.val true)
    (List.replicate a.right.val true)).reverse
  have hEnc : shiftPairEncoding i (circuitPairWord a)=
      cols.map (fun b => .inl (.inl b))++(.inl (.inr a.gate)::List.replicate i (.inr ())) := by
    simp only [shiftPairEncoding,circuitPairWord,cols,List.map_append,List.map_map,List.map_cons,List.map_nil,
      Function.comp_def,List.append_assoc,List.singleton_append]
  rw [hEnc,shiftedPairWord,shiftPairScan_columns]
  change cols.map Sum.inl++(columnScan shiftPairStep (fun g => (g.map Sum.inr).toList) (some a.gate)
    (List.replicate i (.inr ())))=_
  rw [shiftPairScan_offset]
  simp only [circuitPairWord,CircuitPairInstruction.liftRight,CircuitPairInstruction.relabel,
    CircuitPairInstruction.liftLeft,finAddFlip_apply_castAdd,Fin.val_natAdd]
  simp only [List.replicate_add,zipWithSharedPrefix,List.reverse_append,List.reverse_replicate,List.map_append,
    List.map_replicate,List.append_assoc,cols]

private theorem shiftPairWord_add {w : ℕ} (a : CircuitPairInstruction w) (i j : ℕ) :
    circuitPairWord ((a.liftRight i).liftRight j)=circuitPairWord (a.liftRight (j+i)) := by
  simp only [circuitPairWord,CircuitPairInstruction.liftRight,CircuitPairInstruction.relabel,
    CircuitPairInstruction.liftLeft,finAddFlip_apply_castAdd,Fin.val_natAdd,Nat.add_assoc]

private theorem repeatedPairWords {w : ℕ} (g : List (CircuitPairInstruction w)) (m j : ℕ) :
    ((repeatedPairCircuit g m).map (fun a => circuitPairWord (a.liftRight (j*w)))) =
      (List.range m).flatMap (fun i => g.map (fun a => circuitPairWord (a.liftRight ((j+i)*w)))) := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    rw [repeatedPairCircuit,List.range_succ_eq_map]
    simp only [List.map_append,List.map_map,Function.comp_def,List.flatMap_cons,List.flatMap_map,Nat.add_zero]
    congr 1
    · apply List.map_congr_left
      intro a _
      simp only [circuitPairWord,CircuitPairInstruction.liftRight,CircuitPairInstruction.relabel,
        CircuitPairInstruction.liftLeft,finAddFlip_apply_castAdd,Fin.val_natAdd,Fin.val_castAdd]
    · have h := ih (j+1)
      have hL : (((repeatedPairCircuit g m).map (fun a => circuitPairWord ((a.liftRight w).liftRight (j*w)))))=
          (repeatedPairCircuit g m).map (fun a => circuitPairWord (a.liftRight ((j+1)*w))) := by
        apply List.map_congr_left
        intro a _
        exact (shiftPairWord_add a w (j*w)).trans (by rw [Nat.add_mul,one_mul])
      rw [hL,h]
      apply congrArg (fun f => (List.range m).flatMap f)
      funext a
      rw [show j+1+a=j+a.succ by omega]

private theorem repeatedPairWords_zero {w : ℕ} (g : List (CircuitPairInstruction w)) (m : ℕ) :
    (repeatedPairCircuit g m).map circuitPairWord =
      (List.range m).flatMap (fun i => g.map (fun a => circuitPairWord (a.liftRight (i*w)))) := by
  have h (a : CircuitPairInstruction (repeatedRegisterWidth w m)) : circuitPairWord (a.liftRight 0)=circuitPairWord a := by
    simp only [circuitPairWord,CircuitPairInstruction.liftRight,CircuitPairInstruction.relabel,
      CircuitPairInstruction.liftLeft,finAddFlip_apply_castAdd,Fin.val_natAdd,Nat.zero_add]
  have hh := repeatedPairWords g m 0
  have hL : ((repeatedPairCircuit g m).map (fun a => circuitPairWord (a.liftRight (0*w))))=
      (repeatedPairCircuit g m).map circuitPairWord := by
    apply List.map_congr_left
    intro a _
    rw [Nat.zero_mul]
    exact h a
  have hR : (List.range m).flatMap (fun i => g.map (fun a => circuitPairWord (a.liftRight ((0+i)*w))))=
      (List.range m).flatMap (fun i => g.map (fun a => circuitPairWord (a.liftRight (i*w)))) := by
    apply congrArg (fun f => (List.range m).flatMap f)
    funext i
    rw [Nat.zero_add]
  rw [hL,hR] at hh
  exact hh

structure CoherentAssemblyMachineInput where
  width : ℕ
  trial : List (CircuitPairInstruction width)
  repetitions : ℕ
  threshold : ℕ
  output : Fin width

private def shiftedTrialPackets (p : CoherentAssemblyMachineInput) : List (List ShiftLetter) :=
  (List.range p.repetitions).flatMap (fun i => p.trial.map
    (fun a => shiftPairEncoding (i*p.width) (circuitPairWord a)))

private def shiftedTrialTape (p : CoherentAssemblyMachineInput) : List (Option ShiftLetter) :=
  encodedRows (fun xs => xs) (shiftedTrialPackets p)

private def counterTapeInput (p : CoherentAssemblyMachineInput) : CoherentCounterMachineInput :=
  ⟨p.width,p.repetitions,p.threshold,p.output⟩

private abbrev AssemblyLetter := Option ShiftLetter ⊕ Option ReversibleControlLetter

def coherentAssemblyEncoding (p : CoherentAssemblyMachineInput) : List AssemblyLetter :=
  (shiftedTrialTape p).map Sum.inl++(coherentCounterTape (counterTapeInput p)).map Sum.inr

private def shiftedTrialResult (p : CoherentAssemblyMachineInput) : List (CircuitPairInstruction
    (repeatedRegisterWidth p.width p.repetitions)) :=
  repeatedPairCircuit p.trial p.repetitions

private noncomputable def shiftedTrialPart_polytime :
    TM2ComputableInPolyTime coherentAssemblyEncoding (fun p => circuitPairTape (shiftedTrialResult p)) id := by
  let F := wordFilterMap_polytime (Sum.elim (some : Option ShiftLetter → Option (Option ShiftLetter))
    (fun _ : Option ReversibleControlLetter => none)) none
  let A : TM2ComputableInPolyTime coherentAssemblyEncoding shiftedTrialTape id := by
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    have h := taggedLeft_concat (shiftedTrialTape p) (coherentCounterTape (counterTapeInput p))
    have he : (coherentAssemblyEncoding p).filterMap (Sum.elim some (fun _ => none))=shiftedTrialTape p := h
    simpa only [he,id] using F.outputsFun (coherentAssemblyEncoding p)
  let B := machineMapRows_polytime shiftedPairWord_polytime (.inr ())
  let C : TM2ComputableInPolyTime shiftedTrialTape (fun p => circuitPairTape (shiftedTrialResult p)) id := by
    refine {toTM2ComputableAux:=B.toTM2ComputableAux,time:=B.time,outputsFun:=?_}
    intro p
    have h := B.outputsFun (shiftedTrialPackets p)
    have he : (shiftedTrialPackets p).map shiftedPairWord=(shiftedTrialResult p).map circuitPairWord := by
      rw [shiftedTrialResult,repeatedPairWords_zero,shiftedTrialPackets,List.map_flatMap]
      simp only [List.map_map,Function.comp_def,shiftPairWord_exact]
    have hTape : encodedRows (fun xs => xs) ((shiftedTrialPackets p).map shiftedPairWord)=circuitPairTape (shiftedTrialResult p) := by
      rw [he]
      simp [encodedRows,circuitPairTape,List.flatMap_map]
    simpa only [Function.comp_def,id,hTape,shiftedTrialTape] using h
  let G := machineComposition_polytime A C none
  exact G

def coherentAssemblyOutput (p : CoherentAssemblyMachineInput) :
    List (CircuitPairInstruction (coherentVerifierWidth p.repetitions p.threshold p.output)) :=
  coherentVerifierCircuit p.trial p.repetitions p.threshold p.output

private noncomputable def counterPart_polytime :
    TM2ComputableInPolyTime coherentAssemblyEncoding
      (fun p => circuitPairTape (coherentVerifierCounterGates p.repetitions p.threshold p.output)) id := by
  let F := wordFilterMap_polytime (Sum.elim (fun _ : Option ShiftLetter => none)
    (some : Option ReversibleControlLetter → Option (Option ReversibleControlLetter))) none
  let A : TM2ComputableInPolyTime coherentAssemblyEncoding coherentCounterTape counterTapeInput := by
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    have he : (coherentAssemblyEncoding p).filterMap (Sum.elim (fun _ => none) some)=
        coherentCounterTape (counterTapeInput p) :=
      taggedRight_concat (shiftedTrialTape p) (coherentCounterTape (counterTapeInput p))
    simpa only [he,id] using F.outputsFun (coherentAssemblyEncoding p)
  let G := machineComposition_polytime A coherentVerifierCounterGates_polytime none
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  exact G.outputsFun p

/-- Place every compiled trial on its own wires and append the compiled
counter for the final measurement, using a fixed classical tape machine. -/
noncomputable def coherentVerifierAssembly_polytime :
    TM2ComputableInPolyTime coherentAssemblyEncoding (fun p => circuitPairTape (coherentAssemblyOutput p)) id := by
  let F := machineEncodedFanout_polytime shiftedTrialPart_polytime counterPart_polytime (.inl none) none none
  let R := wordFilterMap_polytime (fun a : Option CircuitPairLetter ⊕ Option CircuitPairLetter => some (Sum.elim id id a)) none
  let G := machineComposition_polytime F R (.inl none)
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  have he : circuitPairTape (coherentAssemblyOutput p)=
      circuitPairTape (shiftedTrialResult p)++circuitPairTape (coherentVerifierCounterGates p.repetitions p.threshold p.output) := by
    simp only [coherentAssemblyOutput,coherentVerifierCircuit,circuitPairTape,encodedRows,List.flatMap_append,List.flatMap_map]
    rfl
  simpa only [Function.comp_def,id,he,List.filterMap_append,List.filterMap_map,Sum.elim_inl,Sum.elim_inr,List.filterMap_some]
    using G.outputsFun p

/-- Assemble the verifier and route it to adjacent wires on tape. -/
noncomputable def coherentVerifierAssemblyRouted_polytime :
    TM2ComputableInPolyTime coherentAssemblyEncoding
      (fun p : Σ w, FiniteAdjacentCircuit w => adjacentCircuitWord p.2)
      (fun p => ⟨coherentVerifierWidth p.repetitions p.threshold p.output,
        (routeCircuitWithWork (coherentAssemblyOutput p)).1⟩) := by
  let F := coherentVerifierAssembly_polytime
  let A : TM2ComputableInPolyTime coherentAssemblyEncoding
      (fun g : Σ w, List (CircuitPairInstruction w) => circuitPairTape g.2)
      (fun p => ⟨coherentVerifierWidth p.repetitions p.threshold p.output,coherentAssemblyOutput p⟩) :=
    {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=F.outputsFun}
  let G := machineComposition_polytime A routeCircuitUniform_polytime none
  exact G

private structure ShiftedCircuitTapeInput where
  width : ℕ
  gates : List (CircuitPairInstruction width)
  offset : ℕ

private def shiftedCircuitFrame (p : ShiftedCircuitTapeInput) : List Unit × List (List CircuitPairLetter) :=
  (List.replicate p.offset (),p.gates.map circuitPairWord)

private def shiftedCircuitEncoding (p : ShiftedCircuitTapeInput) : List (Unit ⊕ Option CircuitPairLetter) :=
  rowFrameTaggedEncoding (shiftedCircuitFrame p)

private def shiftedCircuitResult (p : ShiftedCircuitTapeInput) : List (CircuitPairInstruction (p.offset+p.width)) :=
  p.gates.map (CircuitPairInstruction.liftRight p.offset)

private noncomputable def shiftedCircuitTape_polytime :
    TM2ComputableInPolyTime shiftedCircuitEncoding (fun p => circuitPairTape (shiftedCircuitResult p)) id := by
  let F := machineRowFrameTagged_polytime (A := CircuitPairLetter) ()
  let A : TM2ComputableInPolyTime shiftedCircuitEncoding (encodedRows (fun xs : List ShiftLetter => xs))
      (fun p => p.gates.map (fun g => shiftPairEncoding p.offset (circuitPairWord g))) := by
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    have h := F.outputsFun (shiftedCircuitFrame p)
    have he : encodedRows id ((shiftedCircuitFrame p).2.map (framedRow (shiftedCircuitFrame p).1))=
        encodedRows (fun xs => xs) (p.gates.map (fun g => shiftPairEncoding p.offset (circuitPairWord g))) := by
      simp only [shiftedCircuitFrame,List.map_map,Function.comp_def,framedRow,shiftPairEncoding,List.map_replicate]
      rfl
    rw [he] at h
    exact h
  let B := machineMapRows_polytime shiftedPairWord_polytime (.inr ())
  let C := machineComposition_polytime A B none
  refine {toTM2ComputableAux:=C.toTM2ComputableAux,time:=C.time,outputsFun:=?_}
  intro p
  have he : encodedRows (fun ys => ys) ((p.gates.map (fun g => shiftPairEncoding p.offset (circuitPairWord g))).map shiftedPairWord)=
      circuitPairTape (shiftedCircuitResult p) := by
    simp only [shiftedCircuitResult,List.map_map,Function.comp_def,shiftPairWord_exact,circuitPairTape,encodedRows,List.flatMap_map,id]
  simpa only [Function.comp_def,he,id] using C.outputsFun p

def coherentSharedTrialEncoding (p : CoherentAssemblyMachineInput) : List (Option CircuitPairLetter ⊕ Option Unit) :=
  rowFrameTaggedEncoding (circuitPairTape p.trial,(List.range p.repetitions).map (fun i => List.replicate (i*p.width) ()))

private def trialReplicaInputs (p : CoherentAssemblyMachineInput) : List ShiftedCircuitTapeInput :=
  (List.range p.repetitions).map (fun i => ⟨p.width,p.trial,i*p.width⟩)

private theorem shiftedCircuitEncoding_exact (p : ShiftedCircuitTapeInput) :
    shiftedCircuitEncoding p=framedRow (circuitPairTape p.gates) (List.replicate p.offset ()) := by
  simp only [shiftedCircuitEncoding,shiftedCircuitFrame,rowFrameTaggedEncoding,framedRow,
    circuitPairTape,encodedRows,List.flatMap_map,Function.comp_def,id]

private noncomputable def flattenTapeRows_polytime {A : Type} [Fintype A] (a : A) :
    TM2ComputableInPolyTime (encodedRows (id : List A → List A)) (fun xs => xs) List.flatten := by
  let F := wordFilterMap_polytime (id : Option A → Option A) a
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro xs
  have he : (encodedRows id xs).filterMap id=xs.flatten := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change ((x.map some++[none])++encodedRows id xs).filterMap id=x++xs.flatten
      rw [List.filterMap_append,ih]
      simp
  have h := F.outputsFun (encodedRows id xs)
  change TM2OutputsInTime F.tm _ (some (((encodedRows id xs).filterMap id).map _)) _ at h
  rw [he] at h
  exact h

/-- Emit the shifted trial replicas from a single trial gate tape and one
unary offset per replica. All gate rows are copied on the machine. -/
noncomputable def coherentSharedTrial_polytime :
    TM2ComputableInPolyTime coherentSharedTrialEncoding (fun p => circuitPairTape (shiftedTrialResult p)) id := by
  let F := machineRowFrameTagged_polytime (A := Unit) (none : Option CircuitPairLetter)
  let A : TM2ComputableInPolyTime coherentSharedTrialEncoding (encodedRows shiftedCircuitEncoding) trialReplicaInputs := by
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    have he : encodedRows shiftedCircuitEncoding (trialReplicaInputs p)=
        encodedRows id (((List.range p.repetitions).map (fun i => List.replicate (i*p.width) ())).map
          (framedRow (circuitPairTape p.trial))) := by
      simp only [trialReplicaInputs,encodedRows,List.flatMap_map,List.map_map,Function.comp_def,shiftedCircuitEncoding_exact,id]
    simpa only [coherentSharedTrialEncoding,he] using
      F.outputsFun (circuitPairTape p.trial,(List.range p.repetitions).map (fun i => List.replicate (i*p.width) ()))
  let B := machineMapRows_polytime shiftedCircuitTape_polytime (.inl ())
  let R := flattenTapeRows_polytime (none : Option CircuitPairLetter)
  let D : TM2ComputableInPolyTime (encodedRows (fun p => circuitPairTape (shiftedCircuitResult p)))
      (fun xs => xs) (fun ps => (ps.map (fun p => circuitPairTape (shiftedCircuitResult p))).flatten) := by
    refine {toTM2ComputableAux:=R.toTM2ComputableAux,time:=R.time,outputsFun:=?_}
    intro ps
    have hr := R.outputsFun (ps.map (fun p => circuitPairTape (shiftedCircuitResult p)))
    simpa only [encodedRows,List.flatMap_map,Function.comp_def,id] using hr
  let C := machineComposition_polytime (machineComposition_polytime A B none) D none
  refine {toTM2ComputableAux:=C.toTM2ComputableAux,time:=C.time,outputsFun:=?_}
  intro p
  have hp {w : ℕ} (g : List (CircuitPairInstruction w)) :
      circuitPairTape g=encodedRows id (g.map circuitPairWord) := by
    simp only [circuitPairTape,encodedRows,List.flatMap_map,Function.comp_def,id]
  have he : ((trialReplicaInputs p).map (fun q => circuitPairTape (shiftedCircuitResult q))).flatten=
      circuitPairTape (shiftedTrialResult p) := by
    rw [shiftedTrialResult,hp,repeatedPairWords_zero,encodedRows,List.flatMap_assoc]
    simp only [List.flatten_eq_flatMap,trialReplicaInputs,List.map_map,Function.comp_def,id,List.flatMap_map,
      shiftedCircuitResult,circuitPairTape,encodedRows]
  simpa only [Function.comp_def,List.map_id_fun,id,he] using C.outputsFun p

def coherentSharedAssemblyEncoding (p : CoherentAssemblyMachineInput) :
    List ((Option CircuitPairLetter ⊕ Option Unit) ⊕ Option ReversibleControlLetter) :=
  (coherentSharedTrialEncoding p).map Sum.inl++(coherentCounterTape (counterTapeInput p)).map Sum.inr

/-- Assemble the accepted coherent circuit from one trial tape, unary replica
offsets and the prepared counter wire instructions. -/
noncomputable def coherentSharedVerifierAssembly_polytime :
    TM2ComputableInPolyTime coherentSharedAssemblyEncoding (fun p => circuitPairTape (coherentAssemblyOutput p)) id := by
  let C := coherentVerifierCounterGates_polytime
  let B : TM2ComputableInPolyTime (fun p => coherentCounterTape (counterTapeInput p))
      (fun g : Σ w, List (CircuitPairInstruction w) => circuitPairTape g.2)
      (fun p => ⟨coherentVerifierWidth p.repetitions p.threshold p.output,
        coherentVerifierCounterGates p.repetitions p.threshold p.output⟩) :=
    {toTM2ComputableAux:=C.toTM2ComputableAux,time:=C.time,outputsFun:=fun p => C.outputsFun (counterTapeInput p)}
  let F := machineEncodedAppend_polytime coherentSharedTrial_polytime B (.inl none) none none
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have he : circuitPairTape (coherentAssemblyOutput p)=
      circuitPairTape (shiftedTrialResult p)++circuitPairTape (coherentVerifierCounterGates p.repetitions p.threshold p.output) := by
    simp only [coherentAssemblyOutput,coherentVerifierCircuit,circuitPairTape,encodedRows,List.flatMap_append,List.flatMap_map]
    rfl
  simpa only [coherentSharedAssemblyEncoding,he,id] using F.outputsFun p

structure CoherentVerifierMachineInput where
  trial : CoherentTrialMachineInput
  repetitions : ℕ
  threshold : ℕ

private def verifierAssemblyInput (p : CoherentVerifierMachineInput) : CoherentAssemblyMachineInput :=
  ⟨trialWidth p.trial.1 p.trial.2.1,coherentTrialCircuit p.trial.1 p.trial.2.2,p.repetitions,p.threshold,
    trialOutput p.trial.1 p.trial.2.1⟩

private def verifierCopySize (p : CoherentVerifierMachineInput) : ℕ × ℕ :=
  (trialWidth p.trial.1 p.trial.2.1,p.repetitions)

private def verifierCopyEncoding (p : CoherentVerifierMachineInput) :=
  (coherentTrialEncoding p.trial).map Sum.inl++(unaryOffsetEncoding (verifierCopySize p)).map Sum.inr

private def verifierCounterEncoding (p : CoherentVerifierMachineInput) : List (Option ReversibleControlLetter) :=
  coherentCounterTape (counterTapeInput (verifierAssemblyInput p))

def coherentVerifierProgramEncoding (p : CoherentVerifierMachineInput) :=
  (verifierCopyEncoding p).map Sum.inl++(verifierCounterEncoding p).map Sum.inr

def coherentVerifierProgramOutput (p : CoherentVerifierMachineInput) : List (Option CircuitPairLetter) :=
  circuitPairTape (coherentAssemblyOutput (verifierAssemblyInput p))

private noncomputable def verifierCopyInput_polytime :
    TM2ComputableInPolyTime verifierCopyEncoding coherentSharedTrialEncoding verifierAssemblyInput := by
  let L := machineMapOutputLetters_polytime coherentTrialCircuit_polytime
    (Sum.inl : Option CircuitPairLetter → Option CircuitPairLetter ⊕ Option Unit) none (.inl none)
  let R := machineMapOutputLetters_polytime unaryOffsetRows_polytime
    (Sum.inr : Option Unit → Option CircuitPairLetter ⊕ Option Unit) none (.inr none)
  let A : TM2ComputableInPolyTime (fun p : CoherentVerifierMachineInput => coherentTrialEncoding p.trial)
      (fun p => (circuitPairTape (verifierAssemblyInput p).trial).map Sum.inl) id := by
    refine {toTM2ComputableAux:=L.toTM2ComputableAux,time:=L.time,outputsFun:=?_}
    intro p
    have hl := L.outputsFun p.trial
    exact hl
  let B : TM2ComputableInPolyTime (fun p : CoherentVerifierMachineInput => unaryOffsetEncoding (verifierCopySize p))
      (fun p => (encodedRows id (unaryOffsetRows (verifierCopySize p).1 (verifierCopySize p).2)).map Sum.inr) id :=
    {toTM2ComputableAux:=R.toTM2ComputableAux,time:=R.time,outputsFun:=fun p => R.outputsFun (verifierCopySize p)}
  let F := machineEncodedAppend_polytime A B (.inl (.inl none)) none (.inl none)
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  simpa only [verifierCopyEncoding,coherentSharedTrialEncoding,rowFrameTaggedEncoding,unaryOffsetRows,
    verifierCopySize,verifierAssemblyInput,id] using F.outputsFun p

/-- Compile a trial once, generate every replica offset on the tape, then
append the lowered acceptance counter. The input supplies the reversible
programs and the trial's aligned address records. -/
noncomputable def coherentVerifierProgram_polytime :
    TM2ComputableInPolyTime coherentVerifierProgramEncoding (fun xs => xs) coherentVerifierProgramOutput := by
  let A := machineComposition_polytime verifierCopyInput_polytime coherentSharedTrial_polytime (.inl none)
  let C := coherentVerifierCounterGates_polytime
  let B : TM2ComputableInPolyTime verifierCounterEncoding
      (fun g : Σ w, List (CircuitPairInstruction w) => circuitPairTape g.2)
      (fun p =>
        let q := verifierAssemblyInput p
        ⟨coherentVerifierWidth q.repetitions q.threshold q.output,coherentVerifierCounterGates q.repetitions q.threshold q.output⟩) :=
    {toTM2ComputableAux:=C.toTM2ComputableAux,time:=C.time,outputsFun:=fun p => C.outputsFun (counterTapeInput (verifierAssemblyInput p))}
  let F := machineEncodedAppend_polytime A B (.inl (.inl (.inl none))) none none
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have he : coherentVerifierProgramOutput p=
      circuitPairTape (shiftedTrialResult (verifierAssemblyInput p))++
        circuitPairTape (coherentVerifierCounterGates p.repetitions p.threshold (verifierAssemblyInput p).output) := by
    simp only [coherentVerifierProgramOutput,coherentAssemblyOutput,coherentVerifierCircuit,
      circuitPairTape,encodedRows,List.flatMap_append,List.flatMap_map]
    rfl
  simpa only [coherentVerifierProgramEncoding,he,Function.comp_def,id,verifierAssemblyInput]
    using F.outputsFun p

theorem coherentVerifierProgramEncoding_length_le (p : CoherentVerifierMachineInput) :
    let m := p.repetitions
    let W := trialWidth p.trial.1 p.trial.2.1
    let W₀ := trialSelectorWidth p.trial.1
    let k := dyadicVerifierSamplingBits p.trial.1
    let B := (p.trial.1.length+1)*(4+6*(k+1))
    (coherentVerifierProgramEncoding p).length≤
      k*(W₀+3)+3*B*(W₀+3)+(5*p.trial.1.length+1)*(W+3)+(m+W)+
        (1+15*(m*m))*(m*W+5+5*(m*m)) := by
  intro m W W₀ k B
  have ha := coherentTrialEncoding_length_le p.trial
  have hc := coherentCounterTape_length_le (counterTapeInput (verifierAssemblyInput p))
  have hd : (unaryOffsetEncoding (verifierCopySize p)).length=m+W := by
    simp only [unaryOffsetEncoding,List.length_append,List.length_replicate,verifierCopySize,m,W]
  simp only [coherentVerifierProgramEncoding,verifierCopyEncoding,List.length_append,List.length_map,hd]
  apply Nat.add_le_add (Nat.add_le_add ha le_rfl)
  simpa only [verifierCounterEncoding,counterTapeInput,verifierAssemblyInput,repeatedRegisterWidth_eq,m,W] using hc

end QMA1D

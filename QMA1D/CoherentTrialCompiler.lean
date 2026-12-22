import QMA1D.CoherentXYZReadout
import QMA1D.CircuitRegisterLift
import QMA1D.CoinRegisterEncoding
import QMA1D.CoherentThreshold

/-! Emit the finite gate list for one signed-Pauli sampling trial. -/

namespace QMA1D

open Matrix

def trialSelector (zs : List ℤ) : ReversibleThresholdRow :=
  let p := dyadicVerifierSamplingBits zs
  compileSamplerFlags (completeSamplerWeights (zs.map Int.natAbs) (2^p)) p (p+1)

theorem trialSelector_size (zs : List ℤ) :
    let p := dyadicVerifierSamplingBits zs
    let B := (zs.length+1)*(4+6*(p+1))
    let R := trialSelector zs
    R.next=p+1+B ∧ R.gates.length≤3*B ∧ R.outputs.length=zs.length+1 := by
  intro p B R
  have h := compileSamplerFlags_size (completeSamplerWeights (zs.map Int.natAbs) (2^p)) p (p+1)
  simpa only [trialSelector,R,B,completeSamplerWeights,List.length_append,List.length_map,List.length_singleton] using h

theorem trialSelector_valid (zs : List ℤ) :
    let R := trialSelector zs
    (∀ i ∈ R.outputs, i<R.next) ∧ (∀ g ∈ R.gates, g.valid R.next) := by
  intro R
  let p := dyadicVerifierSamplingBits zs
  have h := compileSamplerFlags_exact (completeSamplerWeights (zs.map Int.natAbs) (2^p)) p (p+1)
    le_rfl (completeSamplerWeights_sum (zs.map Int.natAbs) _ (dyadicVerifierSamplingBits_spec zs)).le
  exact ⟨fun i hi => (h.2.1 i hi).2,h.2.2.1⟩

def trialSelectorWidth (zs : List ℤ) : ℕ := (trialSelector zs).next+1

def trialFlag (zs : List ℤ) (i : Fin (zs.length+1)) : Fin (trialSelectorWidth zs) :=
  let R := trialSelector zs
  have hi : i.val<R.outputs.length := (trialSelector_size zs).2.2.symm ▸ i.isLt
  ⟨R.outputs[i.val],((trialSelector_valid zs).1 _ (List.getElem_mem hi)).trans (Nat.lt_succ_self _)⟩

def trialCoinWire (zs : List ℤ) (i : Fin (dyadicVerifierSamplingBits zs)) : Fin (trialSelectorWidth zs) :=
  ⟨i.val, i.isLt.trans (by unfold trialSelectorWidth; rw [(trialSelector_size zs).1]; omega)⟩

def trialCoinWires (zs : List ℤ) : List (Fin (trialSelectorWidth zs)) := List.ofFn (trialCoinWire zs)

def trialSpare (zs : List ℤ) : Fin (trialSelectorWidth zs) := Fin.last (trialSelector zs).next

theorem trialCoinWire_ne_spare (zs : List ℤ) (i : Fin (dyadicVerifierSamplingBits zs)) :
    trialCoinWire zs i≠trialSpare zs := by
  intro he
  have hh := congrArg (fun j : Fin (trialSelectorWidth zs) => j.val) he
  change i.val=(trialSelector zs).next at hh
  have hi := i.isLt
  rw [(trialSelector_size zs).1] at hh
  omega

def trialCoinGates (zs : List ℤ) : List (CircuitPairInstruction (trialSelectorWidth zs)) :=
  coinHadamardCircuit (trialSpare zs) (trialCoinWires zs) (by
    intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact trialCoinWire_ne_spare zs i)

def trialSelectorGates (zs : List ℤ) : List (CircuitPairInstruction (trialSelectorWidth zs)) :=
  pairedControlProgram (trialSelector zs).next (trialSelector zs).gates (trialSelector_valid zs).2

abbrev trialWidth (zs : List ℤ) (n : ℕ) : ℕ := trialSelectorWidth zs+(n+1)

def trialOutput (zs : List ℤ) (n : ℕ) : Fin (trialWidth zs n) :=
  Fin.natAdd (trialSelectorWidth zs) (Fin.last n)

def trialData (zs : List ℤ) {n : ℕ} (i : Fin n) : Fin (trialWidth zs n) :=
  Fin.natAdd (trialSelectorWidth zs) (Fin.castAdd 1 i)

def trialFlagGlobal (zs : List ℤ) (n : ℕ) (i : Fin (zs.length+1)) : Fin (trialWidth zs n) :=
  Fin.castAdd (n+1) (trialFlag zs i)

theorem trialFlagGlobal_ne_output (zs : List ℤ) (n : ℕ) (i : Fin (zs.length+1)) :
    trialFlagGlobal zs n i≠trialOutput zs n := by
  intro he
  have h := congrArg (fun j : Fin (trialWidth zs n) => j.val) he
  change (trialFlag zs i).val = trialSelectorWidth zs+n at h
  have hj := (trialFlag zs i).isLt
  omega

theorem trialData_ne_output (zs : List ℤ) {n : ℕ} (i : Fin n) :
    trialData zs i≠trialOutput zs n := by
  intro he
  have h := congrArg (fun j : Fin (trialWidth zs n) => j.val) he
  change trialSelectorWidth zs+i.val=trialSelectorWidth zs+n at h
  exact i.isLt.ne (Nat.add_left_cancel h)

theorem trialData_ne_flag (zs : List ℤ) {n : ℕ} (i : Fin n) (j : Fin (zs.length+1)) :
    trialData zs i≠trialFlagGlobal zs n j := by
  intro he
  have h := congrArg (fun j : Fin (trialWidth zs n) => j.val) he
  change trialSelectorWidth zs+i.val = (trialFlag zs j).val at h
  have hj := (trialFlag zs j).isLt
  omega

def trialBranch (zs : List ℤ) {n : ℕ} (term : Fin zs.length → XYZPauliTerm n) (i : Fin zs.length) :
    CoherentPauliBranch (trialOutput zs n) :=
  coherentXYZBranch (trialData zs) (trialFlagGlobal zs n (Fin.castSucc i)) (trialOutput zs n)
    (trialFlagGlobal_ne_output zs n (Fin.castSucc i)) (fun j => trialData_ne_flag zs j _) (trialData_ne_output zs)
    (term i) (decide (zs[i.val]<0))

def trialReadoutGates (zs : List ℤ) {n : ℕ} (term : Fin zs.length → XYZPauliTerm n) :
    List (CircuitPairInstruction (trialWidth zs n)) :=
  coherentSamplerReadoutCircuit (List.ofFn (trialBranch zs term)) (trialFlagGlobal zs n (Fin.last zs.length))
    (trialFlagGlobal_ne_output zs n (Fin.last zs.length))

/-- The coin, Boolean selector and basis/parity gates are all emitted in the same gate alphabet
as the arbitrary-wire verifier accepted by the reduction. -/
def coherentTrialCircuit (zs : List ℤ) {n : ℕ} (term : Fin zs.length → XYZPauliTerm n) :
    List (CircuitPairInstruction (trialWidth zs n)) :=
  (trialCoinGates zs).map (CircuitPairInstruction.liftLeft (n+1)) ++
    (trialSelectorGates zs).map (CircuitPairInstruction.liftLeft (n+1)) ++ trialReadoutGates zs term

theorem coherentTrialCircuit_size (zs : List ℤ) {n : ℕ} (term : Fin zs.length → XYZPauliTerm n) :
    let p := dyadicVerifierSamplingBits zs
    let B := (zs.length+1)*(4+6*(p+1))
    trialWidth zs n=p+1+B+1+(n+1) ∧
      (coherentTrialCircuit zs term).length≤p+57*B+83*zs.length+17 := by
  intro p B
  obtain ⟨hN,hS,_⟩ := trialSelector_size zs
  constructor
  · simp only [trialWidth,trialSelectorWidth,hN,p,B]
  · have hc : (trialCoinGates zs).length=p := by
      simp only [trialCoinGates,coinHadamardCircuit_length,trialCoinWires,List.length_ofFn,p]
    have hs : (trialSelectorGates zs).length≤57*B := (pairedControlProgram_length ..).trans
      ((Nat.mul_le_mul_left 19 hS).trans_eq (by ring))
    have hr : ((List.ofFn (trialBranch zs term)).flatMap CoherentPauliBranch.circuit).length≤83*zs.length := by
      simp only [List.length_flatMap,List.map_ofFn,List.sum_ofFn,Function.comp_def]
      calc
        _ ≤ ∑ _ : Fin zs.length, 83 := Finset.sum_le_sum (fun i _ => coherentXYZBranch_length ..)
        _ = _ := by simp [Nat.mul_comm]
    simp only [coherentTrialCircuit,trialReadoutGates,coherentSamplerReadoutCircuit,List.length_append,List.length_map,
      controlledHadamardCircuit_length,hc]
    omega

end QMA1D

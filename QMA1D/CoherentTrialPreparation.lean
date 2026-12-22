import QMA1D.CoherentTrialSelection

/-! Ancilla initialization, uniform coins and selection for a coherent trial. -/

namespace QMA1D

open Matrix

def trialWireSplit (zs : List ℤ) (n : ℕ) :
    (Fin (trialWidth zs n) → Bool) ≃ (Fin (trialSelectorWidth zs) → Bool) × (Fin (n+1) → Bool) :=
  pairCircuitRegisterSplit (trialSelectorWidth zs) (n+1)

/-- The witness is in the first n data wires. Every other input wire is blank. -/
noncomputable def trialInitializedState (zs : List ℤ) {n : ℕ} (x : (Fin n → Bool) → ℂ)
    (z : Fin (trialWidth zs n) → Bool) : ℂ :=
  let v := trialWireSplit zs n z
  if (∀ i, v.1 i=false) ∧ v.2 (Fin.last n)=false then x (fun j => v.2 (Fin.castAdd 1 j)) else 0

def trialPreparationGates (zs : List ℤ) (n : ℕ) : List (CircuitPairInstruction (trialWidth zs n)) :=
  (trialCoinGates zs ++ trialSelectorGates zs).map (CircuitPairInstruction.liftLeft (n+1))

theorem coherentTrialCircuit_append (zs : List ℤ) {n : ℕ} (term : Fin zs.length → XYZPauliTerm n) :
    coherentTrialCircuit zs term = trialPreparationGates zs n ++ trialReadoutGates zs term := by
  simp only [coherentTrialCircuit,trialPreparationGates,List.map_append]

private theorem trialCoinWires_mem (zs : List ℤ) (i : Fin (trialSelectorWidth zs)) :
    i∈trialCoinWires zs ↔ i.val<dyadicVerifierSamplingBits zs := by
  constructor
  · intro h
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
    exact j.isLt
  · intro h
    exact List.mem_ofFn.mpr ⟨⟨i.val,h⟩,Fin.ext rfl⟩

private theorem trialCoinWires_nodup (zs : List ℤ) : (trialCoinWires zs).Nodup := by
  apply List.nodup_ofFn.mpr
  intro i j h
  exact Fin.ext (congrArg (fun k : Fin (trialSelectorWidth zs) => k.val) h)

private theorem trialBlank_iff (zs : List ℤ) (header : Fin (trialSelectorWidth zs) → Bool) :
    (∀ i, coinBlank (trialCoinWires zs) header i=false) ↔
      (∀ i : Fin (trialSelectorWidth zs), dyadicVerifierSamplingBits zs ≤ i.val → header i=false) := by
  simp only [coinBlank_apply,trialCoinWires_mem]
  constructor
  · intro h i hi
    simpa only [if_neg (Nat.not_lt.mpr hi)] using h i
  · intro h i
    by_cases hi : i.val<dyadicVerifierSamplingBits zs
    · simp [hi]
    · simp only [if_neg hi,h i (Nat.le_of_not_gt hi)]

private theorem trialInitial_as_coin (zs : List ℤ) {n : ℕ} (x : (Fin n → Bool) → ℂ)
    (tail : Fin (n+1) → Bool) :
    (fun header => trialInitializedState zs x ((trialWireSplit zs n).symm (header,tail))) =
      coinInitialization (trialCoinWires zs)
        (fun header => trialInitializedState zs x ((trialWireSplit zs n).symm (header,tail))) := by
  funext header
  by_cases h : ∀ i∈trialCoinWires zs, header i=false
  · simp only [coinInitialization,if_pos h]
  · simp only [coinInitialization,if_neg h]
    unfold trialInitializedState
    rw [Equiv.apply_symm_apply]
    have hn : ¬(∀ i, header i=false) := fun he => h (fun i _ => he i)
    simp [hn]

private theorem trialCoinGate_amplitudes (zs : List ℤ) {n : ℕ} (x : (Fin n → Bool) → ℂ)
    (header : Fin (trialSelectorWidth zs) → Bool) (tail : Fin (n+1) → Bool) :
    pairCircuitVector (trialCoinGates zs)
        (fun h => trialInitializedState zs x ((trialWireSplit zs n).symm (h,tail))) header =
      if (∀ i : Fin (trialSelectorWidth zs), dyadicVerifierSamplingBits zs ≤ i.val → header i=false) ∧
        tail (Fin.last n)=false then
        uniformCoinAmplitude (2^dyadicVerifierSamplingBits zs) * x (fun j => tail (Fin.castAdd 1 j)) else 0 := by
  let v := fun h => trialInitializedState zs x ((trialWireSplit zs n).symm (h,tail))
  have hv : v=coinInitialization (trialCoinWires zs) v := trialInitial_as_coin zs x tail
  have hSpare (i : Fin (trialSelectorWidth zs)) (hi : i∈trialCoinWires zs) : i≠trialSpare zs := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
    exact trialCoinWire_ne_spare zs j
  have he := coinHadamardCircuit_exact (trialSpare zs) (trialCoinWires zs) hSpare (trialCoinWires_nodup zs) v header
  change pairCircuitVector (trialCoinGates zs) (coinInitialization (trialCoinWires zs) v) header=_ at he
  rw [← hv] at he
  rw [he]
  have hl : (trialCoinWires zs).length=dyadicVerifierSamplingBits zs := List.length_ofFn
  simp only [v,trialInitializedState,Equiv.apply_symm_apply,hl,mul_ite,mul_zero]
  exact ite_cond_congr (propext (and_congr_left (fun _ => trialBlank_iff zs header)))

theorem trialPreparation_programmed (zs : List ℤ) {n : ℕ} (x : (Fin n → Bool) → ℂ)
    (u : Fin (dyadicVerifierSamplingBits zs) → Bool) (tail : Fin (n+1) → Bool) :
    pairCircuitVector (trialPreparationGates zs n) (trialInitializedState zs x)
      ((trialWireSplit zs n).symm (trialProgrammedCoin zs u,tail)) =
      if tail (Fin.last n)=false then
        uniformCoinAmplitude (2^dyadicVerifierSamplingBits zs) * x (fun j => tail (Fin.castAdd 1 j)) else 0 := by
  change pairCircuitVector _ _ ((pairCircuitRegisterSplit _ _).symm (trialProgrammedCoin zs u,tail))=_
  rw [trialPreparationGates,pairCircuitVector_liftLeft,pairCircuitVector_append,trialSelector_amplitude]
  change pairCircuitVector (trialCoinGates zs)
    (fun h => trialInitializedState zs x ((trialWireSplit zs n).symm (h,tail))) (trialCoinSeed zs u)=_
  rw [trialCoinGate_amplitudes]
  have h : ∀ i : Fin (trialSelectorWidth zs), dyadicVerifierSamplingBits zs ≤ i.val →
      trialCoinSeed zs u i=false := fun _ hi => dif_neg (Nat.not_lt.mpr hi)
  have he : ((∀ i : Fin (trialSelectorWidth zs), dyadicVerifierSamplingBits zs ≤ i.val →
      trialCoinSeed zs u i=false) ∧ tail (Fin.last n)=false)=(tail (Fin.last n)=false) :=
    propext (and_iff_right h)
  exact ite_cond_congr he

theorem trialPreparation_outside (zs : List ℤ) {n : ℕ} (x : (Fin n → Bool) → ℂ)
    (header : Fin (trialSelectorWidth zs) → Bool) (tail : Fin (n+1) → Bool)
    (hh : ¬∃ u, trialProgrammedCoin zs u=header) :
    pairCircuitVector (trialPreparationGates zs n) (trialInitializedState zs x)
      ((trialWireSplit zs n).symm (header,tail))=0 := by
  let R := trialSelector zs
  let e := reversibleRegisterEquiv R.gates (fun a ha =>
    ReversibleBitGate.valid_mono (Nat.le_succ _) ((trialSelector_valid zs).2 a ha))
  let z := e.symm header
  have he : reversibleRegisterRun R.gates z=header := e.apply_symm_apply _
  change pairCircuitVector _ _ ((pairCircuitRegisterSplit _ _).symm (header,tail))=_
  rw [trialPreparationGates,pairCircuitVector_liftLeft,pairCircuitVector_append,← he]
  let v : (Fin (R.next+1) → Bool) → ℂ := pairCircuitVector (trialCoinGates zs)
    (fun h => trialInitializedState zs x ((trialWireSplit zs n).symm (h,tail)))
  have hv := pairedControlProgram_onForward R.gates (trialSelector_valid zs).2 v z
  refine hv.trans ?_
  change pairCircuitVector (trialCoinGates zs)
    (fun h => trialInitializedState zs x ((trialWireSplit zs n).symm (h,tail))) z=_
  refine (trialCoinGate_amplitudes zs x z tail).trans ?_
  have h : ¬∀ i : Fin (trialSelectorWidth zs), dyadicVerifierSamplingBits zs ≤ i.val → z i=false := by
    intro hz
    let u (i : Fin (dyadicVerifierSamplingBits zs)) := z (trialCoinWire zs i)
    have hu : trialCoinSeed zs u=z := by
      funext i
      by_cases hi : i.val<dyadicVerifierSamplingBits zs
      · change (if h : i.val<dyadicVerifierSamplingBits zs then u ⟨i.val,h⟩ else false)=z i
        rw [dif_pos hi]
        exact congrArg z (Fin.ext rfl)
      · exact (dif_neg hi).trans (hz i (Nat.le_of_not_gt hi)).symm
    exact hh ⟨u,(congrArg (reversibleRegisterRun R.gates) hu).trans he⟩
  simp only [h,false_and,ite_false]

end QMA1D

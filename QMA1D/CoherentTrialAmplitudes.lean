import QMA1D.CoherentTrialBasisAction
import QMA1D.CoherentTrialSlices

/-! Exact amplitudes of the coherent trial in each coin and output basis sector. -/

namespace QMA1D

open Matrix

noncomputable def trialInitializedSpinState (zs : List ℤ) {n : ℕ} (x : SpinConfig 2 n → ℂ) :
    (Fin (trialWidth zs n) → Bool) → ℂ :=
  trialInitializedState zs (fun b => x (fun j => finTwoEquiv.symm (b j)))

private theorem trialPrepared_basis (zs : List ℤ) {n : ℕ} (ψ : SpinConfig 2 n → ℂ)
    (u : Fin (dyadicVerifierSamplingBits zs) → Bool) (x : SpinConfig 2 n) (b : Bool) :
    pairCircuitVector (trialPreparationGates zs n) (trialInitializedSpinState zs ψ)
      (trialBasisRow zs (trialProgrammedCoin zs u) x b) =
      if b=false then uniformCoinAmplitude (2^dyadicVerifierSamplingBits zs) * ψ x else 0 := by
  let t (j : Fin (n+1)) : Bool := Fin.addCases (fun q => finTwoEquiv (x q)) (fun _ => b) j
  have ht : t (Fin.last n)=b := by
    change Fin.addCases (motive := fun _ => Bool) _ _ (Fin.natAdd n (0 : Fin 1))=_
    simp only [Fin.addCases_right]
  have hx : (fun j => finTwoEquiv.symm (t (Fin.castAdd 1 j)))=x := by
    funext j
    simp only [t,Fin.addCases_left,Equiv.symm_apply_apply]
  have he := trialPreparation_programmed zs (fun q => ψ (fun j => finTwoEquiv.symm (q j))) u t
  change pairCircuitVector (trialPreparationGates zs n) (trialInitializedSpinState zs ψ) (trialBasisRow zs
    (trialProgrammedCoin zs u) x b)=_ at he
  simpa only [ht,hx] using he

theorem coherentTrial_amplitude_term (zs : List ℤ) {n : ℕ} (term : Fin zs.length → XYZPauliTerm n)
    (ψ : SpinConfig 2 n → ℂ) (u : Fin (dyadicVerifierSamplingBits zs) → Bool)
    (i : Fin zs.length) (hu : trialSelected zs u=some i.val) (x : SpinConfig 2 n) (b : Bool) :
    let neg := decide (zs[i.val]<0)
    let o := xor neg (xyzTermReadoutParity (term i) x)
    pairCircuitVector (coherentTrialCircuit zs term) (trialInitializedSpinState zs ψ)
      (trialBasisRow zs (trialProgrammedCoin zs u) x b) =
      if b=o then uniformCoinAmplitude (2^dyadicVerifierSamplingBits zs) *
        (xyzSingleReadoutCircuit (xyzTermReadoutGates (term i)) *ᵥ ψ) x else 0 := by
  intro neg o
  let t (j : Fin (n+1)) : Bool := Fin.addCases (fun q => finTwoEquiv (x q)) (fun _ => b) j
  let V := pairCircuitVector (trialPreparationGates zs n) (trialInitializedSpinState zs ψ)
  rw [coherentTrialCircuit_append,pairCircuitVector_append]
  have h := trialReadout_selected zs term i u t hu V
  change pairCircuitVector (trialReadoutGates zs term) V (trialBasisRow zs (trialProgrammedCoin zs u) x b)=_ at h
  have h' : (trialBranch zs term i).activeAmplitude V
      (trialBasisRow zs (trialProgrammedCoin zs u) x b)=_ := trialBranch_activeAmplitude zs term i V _ x b
  exact h.trans (h'.trans (by
    change (_ *ᵥ fun y => V (trialBasisRow zs (trialProgrammedCoin zs u) y (xor o b))) x=_
    have hb : (xor o b=false)↔b=o := by cases b <;> cases o <;> decide
    simp only [trialPrepared_basis,V,hb]
    by_cases he : b=o
    · simp only [if_pos he,Matrix.mulVec,dotProduct,Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    · simp only [if_neg he]
      change (_ *ᵥ (0 : SpinConfig 2 n → ℂ)) x=0
      rw [Matrix.mulVec_zero]
      rfl))

theorem coherentTrial_amplitude_fair (zs : List ℤ) {n : ℕ} (term : Fin zs.length → XYZPauliTerm n)
    (ψ : SpinConfig 2 n → ℂ) (u : Fin (dyadicVerifierSamplingBits zs) → Bool)
    (hu : trialSelected zs u=none) (x : SpinConfig 2 n) (b : Bool) :
    pairCircuitVector (coherentTrialCircuit zs term) (trialInitializedSpinState zs ψ)
      (trialBasisRow zs (trialProgrammedCoin zs u) x b) =
        uniformCoinAmplitude (2^dyadicVerifierSamplingBits zs)*uniformCoinAmplitude 2*ψ x := by
  let t (j : Fin (n+1)) : Bool := Fin.addCases (fun q => finTwoEquiv (x q)) (fun _ => b) j
  let V := pairCircuitVector (trialPreparationGates zs n) (trialInitializedSpinState zs ψ)
  let Z := trialBasisRow zs (trialProgrammedCoin zs u) x b
  let F := trialFlagGlobal zs n (Fin.last zs.length)
  obtain ⟨hf,he⟩ := trialReadout_fallback zs term u t hu V
  have he' : pairCircuitVector (trialReadoutGates zs term) V Z =
      (circuitPairTransform (hadamardInstruction (trialOutput zs n) F hf.symm) *ᵥ V) Z := he
  have h := wirePairMatrix_left_mulVec (circuitSingleGate .hadamard) (trialOutput zs n) F hf.symm V Z
  change (circuitPairTransform (hadamardInstruction (trialOutput zs n) F hf.symm) *ᵥ V) Z =_ at h
  change _ =_ at h
  rw [coherentTrialCircuit_append,pairCircuitVector_append,he',h]
  change circuitSingleGate .hadamard ⟨(Z (trialOutput zs n)).toNat,_⟩ 0*V (Function.update Z (trialOutput zs n) false)+
    circuitSingleGate .hadamard ⟨(Z (trialOutput zs n)).toNat,_⟩ 1*V (Function.update Z (trialOutput zs n) true)=_
  have hz : Z (trialOutput zs n)=b := trialBasisRow_out zs _ _ _
  have hV (c : Bool) : V (Function.update Z (trialOutput zs n) c) =
      if c=false then uniformCoinAmplitude (2^dyadicVerifierSamplingBits zs)*ψ x else 0 :=
    (congrArg V (trialBasisRow_updateOut zs _ x b c)).trans (trialPrepared_basis zs ψ u x c)
  simp only [hV,ite_true,Bool.true_eq_false,ite_false,mul_zero,add_zero]
  have hH : circuitSingleGate .hadamard ⟨(Z (trialOutput zs n)).toNat,by cases Z (trialOutput zs n) <;> decide⟩ 0=
      uniformCoinAmplitude 2 := by cases Z (trialOutput zs n) <;> rfl
  rw [hH]
  ring

theorem coherentTrial_amplitude_outside (zs : List ℤ) {n : ℕ} (term : Fin zs.length → XYZPauliTerm n)
    (ψ : SpinConfig 2 n → ℂ) (z : Fin (trialWidth zs n) → Bool)
    (h : ¬∃ u, trialProgrammedCoin zs u=(trialWireSplit zs n z).1) :
    pairCircuitVector (coherentTrialCircuit zs term) (trialInitializedSpinState zs ψ) z=0 := by
  rw [coherentTrialCircuit_append,pairCircuitVector_append]
  apply trialReadoutTracksHeader term (trialWireSplit zs n z).1 _ _ z rfl
  intro y hy
  have h' : ¬∃ u, trialProgrammedCoin zs u=(trialWireSplit zs n y).1 := by rw [hy]; exact h
  let s := trialWireSplit zs n
  exact (congrArg _ (s.symm_apply_apply y).symm).trans
    (trialPreparation_outside zs (fun q => ψ (fun j => finTwoEquiv.symm (q j))) (s y).1 (s y).2 h')

end QMA1D

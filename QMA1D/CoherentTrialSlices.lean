import QMA1D.CoherentTrialDispatch

/-! No gates in the readout change the programmed coin register. -/

namespace QMA1D

open Matrix

private theorem pairCircuitVector_zero {w : ℕ} (g : List (CircuitPairInstruction w)) :
    pairCircuitVector g 0=0 := by
  induction g with
  | nil => rfl
  | cons g gs ih =>
    change pairCircuitVector gs (circuitPairTransform g *ᵥ 0)=0
    simpa only [Matrix.mulVec_zero] using ih

private theorem trialLeft_update {zs : List ℤ} {n : ℕ} (z : Fin (trialWidth zs n) → Bool)
    (i : Fin (n+1)) (b : Bool) :
    (trialWireSplit zs n (Function.update z (Fin.natAdd (trialSelectorWidth zs) i) b)).1 =
      (trialWireSplit zs n z).1 := by
  funext j
  change Function.update z (Fin.natAdd (trialSelectorWidth zs) i) b (Fin.castAdd (n+1) j) = _
  apply Function.update_of_ne
  intro he
  have h := congrArg (fun q : Fin (trialWidth zs n) => q.val) he
  change j.val=trialSelectorWidth zs+i.val at h
  have hj := j.isLt
  omega

theorem trialReadoutTracksHeader {zs : List ℤ} {n : ℕ}
    (term : Fin zs.length → XYZPauliTerm n) (header : Fin (trialSelectorWidth zs) → Bool)
    (X : (Fin (trialWidth zs n) → Bool) → ℂ)
    (hx : ∀ z, (trialWireSplit zs n z).1=header → X z=0) :
    ∀ z, (trialWireSplit zs n z).1=header → pairCircuitVector (trialReadoutGates zs term) X z=0 := by
  let p (z : Fin (trialWidth zs n) → Bool) := (trialWireSplit zs n z).1=header
  let L := List.ofFn (trialBranch zs term)
  have hlo (z : Fin (trialWidth zs n) → Bool) (hz : p z) (v : Bool) :
      p (Function.update z (trialOutput zs n) v) := (trialLeft_update z (Fin.last n) v).trans hz
  have hpre (l : List (CoherentPauliBranch (trialOutput zs n))) (hl : ∀ a∈l, a∈L)
      (V : (Fin (trialWidth zs n) → Bool) → ℂ) (hV : ∀ z, p z → V z=0) :
      ∀ z, p z → pairCircuitVector (l.flatMap CoherentPauliBranch.circuit) V z=0 := by
    induction l generalizing V with
    | nil => exact hV
    | cons a l ih =>
      have ha := hl a (List.mem_cons_self ..)
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
      intro z hz
      rw [List.flatMap_cons,pairCircuitVector_append]
      apply ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)) _ _ z hz
      intro y hy
      rw [CoherentPauliBranch.circuit_exact]
      by_cases h : y (trialBranch zs term i).flag=true
      · rw [if_pos h]
        have hStep (s : ControlledPauliSite (trialBranch zs term i).flag)
            (hs : s∈(trialBranch zs term i).sites) (z : Fin (trialWidth zs n) → Bool) (hz : p z) (v : Bool) :
            p (Function.update z s.wire v) := by
          change s∈(xyzTermReadoutSites (term i)).map _ at hs
          obtain ⟨⟨j,a⟩,_,rfl⟩ := List.mem_map.mp hs
          exact (trialLeft_update z (Fin.castAdd 1 j) v).trans hz
        exact ((trialBranch zs term i).activeAmplitude_slice p hStep hlo V 0 hV y hy).trans (by
          simp only [CoherentPauliBranch.activeAmplitude,pairCircuitVector_zero,Pi.zero_apply])
      · exact (ite_eq_right h).trans (hV y hy)
  intro z hz
  unfold trialReadoutGates coherentSamplerReadoutCircuit
  rw [pairCircuitVector_append,controlledHadamardCircuit_exact]
  let V := pairCircuitVector (L.flatMap CoherentPauliBranch.circuit) X
  have hv (y : Fin (trialWidth zs n) → Bool) (hy : p y) : V y=0 := hpre L (fun _ h => h) X hx y hy
  by_cases h : z (trialFlagGlobal zs n (Fin.last zs.length))=true
  · rw [if_pos h]
    have he := wirePairMatrix_left_mulVec (circuitSingleGate .hadamard) (trialOutput zs n)
      (trialFlagGlobal zs n (Fin.last zs.length)) (trialFlagGlobal_ne_output zs n _).symm V z
    change (circuitPairTransform (hadamardInstruction (trialOutput zs n)
      (trialFlagGlobal zs n (Fin.last zs.length)) (trialFlagGlobal_ne_output zs n _).symm) *ᵥ V) z=_ at he
    rw [he,hv _ (hlo z hz false),hv _ (hlo z hz true),mul_zero,mul_zero,add_zero]
  · exact (if_neg h).trans (hv z hz)

end QMA1D

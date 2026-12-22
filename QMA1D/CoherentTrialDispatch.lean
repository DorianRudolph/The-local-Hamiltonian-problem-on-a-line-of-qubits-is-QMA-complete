import QMA1D.CoherentTrialPreparation

/-! On each programmed coin slice, the compiled readout acts on precisely the selected term. -/

namespace QMA1D

open Matrix

def trialSelected (zs : List ℤ) (u : Fin (dyadicVerifierSamplingBits zs) → Bool) : Option ℕ :=
  sampleIntegerWeights (zs.map Int.natAbs) (coinRegisterNumber u).val

private theorem trialGlobalFlag_programmed (zs : List ℤ) {n : ℕ}
    (u : Fin (dyadicVerifierSamplingBits zs) → Bool) (t : Fin (n+1) → Bool) (i : Fin (zs.length+1)) :
    (trialWireSplit zs n).symm (trialProgrammedCoin zs u,t) (trialFlagGlobal zs n i)=
      decide ((trialSelected zs u).getD zs.length=i.val) := by
  change Fin.addCases (motive := fun _ => Bool) (trialProgrammedCoin zs u) t (Fin.castAdd (n+1) (trialFlag zs i))=_
  rw [Fin.addCases_left]
  exact trialProgrammedCoin_flag zs u i

private theorem trialBranch_flag (zs : List ℤ) {n : ℕ}
    (term : Fin zs.length → XYZPauliTerm n) (i : Fin zs.length)
    (u : Fin (dyadicVerifierSamplingBits zs) → Bool) (t : Fin (n+1) → Bool) :
    (trialWireSplit zs n).symm (trialProgrammedCoin zs u,t) (trialBranch zs term i).flag =
      decide ((trialSelected zs u).getD zs.length=i.val) :=
  trialGlobalFlag_programmed zs u t (Fin.castSucc i)

private theorem trialBranches_disjoint (zs : List ℤ) {n : ℕ}
    (term : Fin zs.length → XYZPauliTerm n) (i j : Fin zs.length)
    (s : ControlledPauliSite (trialBranch zs term i).flag)
    (hs : s ∈ (trialBranch zs term i).sites) : (trialBranch zs term j).flag ≠ s.wire := by
  change s ∈ (xyzTermReadoutSites (term i)).map _ at hs
  obtain ⟨⟨q,a⟩,_,rfl⟩ := List.mem_map.mp hs
  intro he
  have hh := congrArg (fun k : Fin (trialWidth zs n) => k.val) he
  change (trialFlag zs (Fin.castSucc j)).val=trialSelectorWidth zs+q.val at hh
  have h := (trialFlag zs (Fin.castSucc j)).isLt
  omega

theorem trialReadout_selected (zs : List ℤ) {n : ℕ}
    (term : Fin zs.length → XYZPauliTerm n) (i : Fin zs.length)
    (u : Fin (dyadicVerifierSamplingBits zs) → Bool) (t : Fin (n+1) → Bool)
    (hu : trialSelected zs u=some i.val) (x : (Fin (trialWidth zs n) → Bool) → ℂ) :
    let z := (trialWireSplit zs n).symm (trialProgrammedCoin zs u,t)
    pairCircuitVector (trialReadoutGates zs term) x z=(trialBranch zs term i).activeAmplitude x z := by
  intro z
  let bs := List.ofFn (trialBranch zs term)
  have hi : i.val<bs.length := by simpa only [bs,List.length_ofFn] using i.isLt
  have hs : bs.take i.val ++ trialBranch zs term i :: bs.drop (i.val+1)=bs := by
    have h := List.getElem_cons_drop (as := bs) hi
    rw [show bs[i.val]=trialBranch zs term i from List.getElem_ofFn ..] at h
    rw [h,List.take_append_drop]
  have hFlag (j : Fin zs.length) : z (trialBranch zs term j).flag=decide (i.val=j.val) := by
    simpa only [hu,Option.getD_some] using trialBranch_flag zs term j u t
  have hf : z (trialFlagGlobal zs n (Fin.last zs.length))=false := by
    have h := trialGlobalFlag_programmed zs u t (Fin.last zs.length)
    simpa only [hu,Option.getD_some,Fin.val_last,decide_eq_false i.isLt.ne] using h
  have hOn : z (trialBranch zs term i).flag=true := by simp only [hFlag,decide_true]
  have hOff (b : CoherentPauliBranch (trialOutput zs n)) (hb : b∈bs.take i.val ++ bs.drop (i.val+1)) :
      z b.flag=false := by
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨j,hj,hjE⟩ := List.mem_take_iff_getElem.mp hb
      have hj' : j<zs.length := by simpa only [bs,List.length_ofFn] using (lt_min_iff.mp hj).2
      have he : b=trialBranch zs term ⟨j,hj'⟩ := hjE.symm.trans (List.getElem_ofFn ..)
      rw [he,hFlag]
      exact decide_eq_false (Ne.symm (lt_min_iff.mp hj).1.ne)
    · obtain ⟨j,hj,hjE⟩ := List.mem_drop_iff_getElem.mp hb
      have hj' : i.val+1+j<zs.length := by
        simpa only [bs,List.length_ofFn,Nat.add_comm] using hj
      have he : b=trialBranch zs term ⟨i.val+1+j,hj'⟩ := hjE.symm.trans (List.getElem_ofFn ..)
      rw [he,hFlag]
      exact decide_eq_false (by change i.val≠i.val+1+j; omega)
  have hDisjoint (b : CoherentPauliBranch (trialOutput zs n)) (hb : b∈bs.take i.val)
      (s : ControlledPauliSite (trialBranch zs term i).flag)
      (hs : s∈(trialBranch zs term i).sites) : b.flag≠s.wire := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take hb)
    exact trialBranches_disjoint zs term i j s hs
  unfold trialReadoutGates
  change pairCircuitVector (coherentSamplerReadoutCircuit bs _ _) x z=_
  rw [← hs]
  exact coherentSamplerReadoutCircuit_selected _ _ _ _ _ _ _ hf hOn hOff hDisjoint

theorem trialReadout_fallback (zs : List ℤ) {n : ℕ}
    (term : Fin zs.length → XYZPauliTerm n)
    (u : Fin (dyadicVerifierSamplingBits zs) → Bool) (t : Fin (n+1) → Bool)
    (hu : trialSelected zs u=none) (x : (Fin (trialWidth zs n) → Bool) → ℂ) :
    let z := (trialWireSplit zs n).symm (trialProgrammedCoin zs u,t)
    let f := trialFlagGlobal zs n (Fin.last zs.length)
    ∃ h : f≠trialOutput zs n,
      pairCircuitVector (trialReadoutGates zs term) x z =
        (circuitPairTransform (hadamardInstruction (trialOutput zs n) f h.symm) *ᵥ x) z := by
  intro z f
  refine ⟨trialFlagGlobal_ne_output zs n _,?_⟩
  apply coherentSamplerReadoutCircuit_fair
  · have h := trialGlobalFlag_programmed zs u t (Fin.last zs.length)
    simpa only [hu,Option.getD_none,Fin.val_last,decide_true] using h
  · intro b hb
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
    have h := trialBranch_flag zs term j u t
    simpa only [hu,Option.getD_none,decide_eq_false j.isLt.ne.symm] using h

end QMA1D

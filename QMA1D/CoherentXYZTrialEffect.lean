import QMA1D.CoherentTrialCoordinates
import QMA1D.CoherentCoinDilation

/-! The exact acceptance effect of the emitted coherent XYZ trial. -/

namespace QMA1D

open Matrix

def DyadicXYZChain.coherentTrialTerms {n : ℕ} (H : DyadicXYZChain n) :
    Fin H.coefficientList.length → XYZPauliTerm n :=
  fun i => (xyzPauliTermIndex n).symm (Fin.cast List.length_ofFn i)

private theorem sampleIntegerWeights_bound (l : List ℕ) (u i : ℕ)
    (h : sampleIntegerWeights l u=some i) : i<l.length := by
  induction l generalizing u i with
  | nil => simp [sampleIntegerWeights] at h
  | cons a l ih =>
    by_cases hlt : u<a
    · simp [sampleIntegerWeights,hlt] at h
      simp [← h]
    · cases hs : sampleIntegerWeights l (u-a) with
      | none => simp [sampleIntegerWeights,hlt,hs] at h
      | some j =>
        simp only [sampleIntegerWeights,if_neg hlt,hs,Option.map_some,Option.some.injEq] at h
        rw [← h,List.length_cons]
        exact Nat.succ_lt_succ (ih _ _ hs)

private theorem coherentTrialTerms_selected {n : ℕ} (H : DyadicXYZChain n)
    (u : Fin (dyadicVerifierSamplingBits H.coefficientList) → Bool) (i : Fin H.coefficientList.length)
    (h : trialSelected H.coefficientList u=some i.val) :
    H.measurementCommand (coinRegisterNumber u)=
      .measure (H.coherentTrialTerms i) (decide (H.coefficientList[i.val]<0)) := by
  have hi : i.val<xyzPauliTermCount n := (List.length_ofFn (f := fun j : Fin (xyzPauliTermCount n) =>
    H.coefficient ((xyzPauliTermIndex n).symm j))) ▸ i.isLt
  have h' : sampleIntegerWeights (H.coefficientList.map Int.natAbs) (coinRegisterNumber u).val = some i.val := h
  simp only [DyadicXYZChain.measurementCommand,DyadicXYZChain.selectedTerm,dyadicVerifierSelect,h',
    Option.map_some,Option.bind_some,dif_pos hi,List.getElem?_eq_getElem i.isLt,Option.getD_some,
    DyadicXYZChain.coherentTrialTerms] <;> rfl

private theorem coherentTrialTerms_fair {n : ℕ} (H : DyadicXYZChain n)
    (u : Fin (dyadicVerifierSamplingBits H.coefficientList) → Bool) (h : trialSelected H.coefficientList u=none) :
    H.measurementCommand (coinRegisterNumber u)=.fairBit := by
  have h' : sampleIntegerWeights (H.coefficientList.map Int.natAbs) (coinRegisterNumber u).val = none := h
  simp only [DyadicXYZChain.measurementCommand,DyadicXYZChain.selectedTerm,dyadicVerifierSelect,h',
    Option.map_none,Option.bind_none]

noncomputable def DyadicXYZChain.coherentTrialMap {n : ℕ} (H : DyadicXYZChain n) :
    Matrix (Fin (trialWidth H.coefficientList n) → Bool) (SpinConfig 2 n) ℂ :=
  pairCircuitMatrix (coherentTrialCircuit H.coefficientList H.coherentTrialTerms) * trialInputMatrix H.coefficientList n

private def trialMappedRows (zs : List ℤ) (n : ℕ) :
    Fin (2^dyadicVerifierSamplingBits zs) × SpinConfig 2 n × Bool ↪ (Fin (trialWidth zs n) → Bool) :=
  ((Equiv.prodCongr (coinRegisterEquiv _).symm (Equiv.refl _)).toEmbedding.trans (trialValidRows zs n))

private theorem trialMappedRows_range (zs : List ℤ) (n : ℕ) :
    Set.range (trialMappedRows zs n)=Set.range (trialValidRows zs n) := by
  ext q
  constructor
  · rintro ⟨⟨c,x,b⟩,rfl⟩
    exact ⟨((coinRegisterEquiv _).symm c,x,b),rfl⟩
  · rintro ⟨⟨c,x,b⟩,rfl⟩
    refine ⟨((coinRegisterEquiv _) c,x,b),?_⟩
    change trialValidRows zs n ((coinRegisterEquiv _).symm ((coinRegisterEquiv _) c),x,b)=_
    rw [Equiv.symm_apply_apply]

private theorem coherentTrialMap_vec {n : ℕ} (H : DyadicXYZChain n) (x : SpinConfig 2 n → ℂ) :
    H.coherentTrialMap *ᵥ x =
      pairCircuitVector (coherentTrialCircuit H.coefficientList H.coherentTrialTerms)
        (trialInitializedSpinState H.coefficientList x) := by
  rw [DyadicXYZChain.coherentTrialMap,← Matrix.mulVec_mulVec,trialInputMatrix_mulVec,pairCircuitMatrix_mulVec]

private theorem coherentTrialMap_onRows {n : ℕ} (H : DyadicXYZChain n) (c x)
    (b : Bool) (y : SpinConfig 2 n) :
    H.coherentTrialMap (trialMappedRows H.coefficientList n (c,x,b)) y =
      coinDilation (fun c => (H.measurementCommand c).dilation) (c,x,b) y := by
  let z := H.coefficientList
  let u := (coinRegisterEquiv (dyadicVerifierSamplingBits z)).symm c
  have hc : coinRegisterNumber u=c := (coinRegisterEquiv _).apply_symm_apply _
  let Y := trialBasisRow z (trialProgrammedCoin z u) x b
  have hVec := congrFun (coherentTrialMap_vec H (Pi.single y 1)) Y
  rw [Matrix.mulVec_single_one,Matrix.col_apply] at hVec
  change H.coherentTrialMap Y y=_
  rw [hVec]
  cases h : trialSelected z u with
  | none =>
    have hcmd := coherentTrialTerms_fair H u h
    rw [hc] at hcmd
    have hAmp := coherentTrial_amplitude_fair z H.coherentTrialTerms (Pi.single y 1) u h x b
    change _ = _ at hAmp
    rw [hAmp]
    simp only [coinDilation,Matrix.of_apply,hcmd,XYZMeasurementCommand.dilation,fairReadout,mul_assoc]
    simp [Matrix.one_apply,Pi.single_apply,z]
  | some j =>
    have hj0 := sampleIntegerWeights_bound (z.map Int.natAbs) (coinRegisterNumber u).val j h
    have hj : j<z.length := by simpa only [List.length_map] using hj0
    let i : Fin z.length := ⟨j,hj⟩
    have hcmd := coherentTrialTerms_selected H u i h
    rw [hc] at hcmd
    have hAmp := coherentTrial_amplitude_term z H.coherentTrialTerms (Pi.single y 1) u i h x b
    rw [hAmp,Matrix.mulVec_single_one,Matrix.col_apply]
    simp only [coinDilation,Matrix.of_apply,hcmd,XYZMeasurementCommand.dilation,recordReadout,mul_ite,mul_zero,z]

private theorem coherentTrialMap_outside {n : ℕ} (H : DyadicXYZChain n) (z : Fin (trialWidth H.coefficientList n) → Bool)
    (hz : z∉Set.range (trialMappedRows H.coefficientList n)) (y : SpinConfig 2 n) : H.coherentTrialMap z y=0 := by
  have h : ¬∃ u, trialProgrammedCoin H.coefficientList u=(trialWireSplit H.coefficientList n z).1 := by
    intro he
    exact hz (trialMappedRows_range H.coefficientList n ▸ (trialValidRows_mem H.coefficientList z).mpr he)
  have he := congrFun (coherentTrialMap_vec H (Pi.single y 1)) z
  rw [Matrix.mulVec_single_one,Matrix.col_apply] at he
  exact he.trans (coherentTrial_amplitude_outside _ _ _ _ h)

theorem DyadicXYZChain.coherentTrialEffect {n : ℕ} (H : DyadicXYZChain n) :
    matrixPullback H.coherentTrialMap (basisReadout (fun z => z (trialOutput H.coefficientList n))) =
      H.measurementEffect := by
  let W := coinDilation (fun c => (H.measurementCommand c).dilation)
  have h := pushCoinDilation_pullback (trialMappedRows H.coefficientList n) H.coherentTrialMap W
    (fun z => z (trialOutput H.coefficientList n)) (fun ⟨c,x,b⟩ y => coherentTrialMap_onRows H c x b y)
    (coherentTrialMap_outside H)
  have ho : (fun z => z (trialOutput H.coefficientList n)) ∘ trialMappedRows H.coefficientList n =
      (fun z => z.2.2) := by
    funext z
    exact trialBasisRow_out _ _ _ _
  rw [ho,coinDilation_effect] at h
  simpa only [XYZMeasurementCommand.dilation_effect,DyadicXYZChain.measurementEffect,one_div] using h

theorem DyadicXYZChain.coherentTrialIsometry {n : ℕ} (H : DyadicXYZChain n) :
    H.coherentTrialMapᴴ*H.coherentTrialMap=1 := by
  let W := coinDilation (fun c => (H.measurementCommand c).dilation)
  have h := pushCoinDilation_pullback (trialMappedRows H.coefficientList n) H.coherentTrialMap W
    (fun _ => true) (fun ⟨c,x,b⟩ y => coherentTrialMap_onRows H c x b y) (coherentTrialMap_outside H)
  have h₁ : basisReadout (fun _ : Fin (trialWidth H.coefficientList n) → Bool => true)=1 := by
    simp [basisReadout,Matrix.diagonal_one]
  have h₂ : basisReadout (fun _ : Fin (2^dyadicVerifierSamplingBits H.coefficientList) × SpinConfig 2 n × Bool => true)=1 := by
    simp [basisReadout,Matrix.diagonal_one]
  simp only [Function.comp_def,h₁,h₂] at h
  change H.coherentTrialMapᴴ*(1 : Matrix _ _ ℂ)*H.coherentTrialMap = Wᴴ*(1 : Matrix _ _ ℂ)*W at h
  rw [Matrix.mul_one,Matrix.mul_one] at h
  exact h.trans (coinDilation_isometry (by positivity) _ (fun c => (H.measurementCommand c).dilation_isometry))

end QMA1D

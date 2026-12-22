import QMA1D.CoherentTrialCompiler

/-! The selector of the trial circuit writes exactly one enabled flag on each coin branch. -/

namespace QMA1D

open Matrix

def trialCoinSeed (zs : List ℤ) (x : Fin (dyadicVerifierSamplingBits zs) → Bool) :
    Fin (trialSelectorWidth zs) → Bool :=
  fun i => if h : i.val<dyadicVerifierSamplingBits zs then x ⟨i.val,h⟩ else false

def trialProgrammedCoin (zs : List ℤ) (x : Fin (dyadicVerifierSamplingBits zs) → Bool) :
    Fin (trialSelectorWidth zs) → Bool :=
  reversibleRegisterRun (trialSelector zs).gates (trialCoinSeed zs x)

private theorem indexedBoolWord_getElem (x : ℕ → Bool) (n i : ℕ) :
    ∃ h : (indexedBoolWord x n i).length=n,
      ∀ j (hj : j<(indexedBoolWord x n i).length), (indexedBoolWord x n i)[j]=x (i+j) := by
  induction n generalizing i with
  | zero => exact ⟨rfl,by simp [indexedBoolWord]⟩
  | succ n ih =>
    obtain ⟨hl,hh⟩ := ih (i+1)
    refine ⟨by simp only [indexedBoolWord,List.length_cons,hl],?_⟩
    intro j hj
    cases j with
    | zero => simp [indexedBoolWord]
    | succ j =>
      simpa only [indexedBoolWord,List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm 1] using
        hh j (Nat.lt_of_succ_lt_succ hj)

private theorem trialSeed_lengthBound (zs : List ℤ) (i : ℕ) (hi : i≤dyadicVerifierSamplingBits zs) :
    i<trialSelectorWidth zs := by
  unfold trialSelectorWidth
  rw [(trialSelector_size zs).1]
  omega

private theorem trialCoinSeed_apply (zs : List ℤ) (x : Fin (dyadicVerifierSamplingBits zs) → Bool)
    (i : ℕ) :
    zeroExtendBitRegister (trialCoinSeed zs x) i=
      if h : i<dyadicVerifierSamplingBits zs then x ⟨i,h⟩ else false := by
  by_cases h : i<dyadicVerifierSamplingBits zs
  · simp only [zeroExtendBitRegister,dif_pos (trialSeed_lengthBound zs i h.le),trialCoinSeed,dif_pos h]
  · unfold zeroExtendBitRegister
    split <;> simp only [trialCoinSeed,h,dite_false]

private theorem binaryValueLE_trailingFalse (xs : List Bool) :
    binaryValueLE (xs++[false])=binaryValueLE xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,binaryValueLE,ih]

theorem trialCoinSeed_index (zs : List ℤ) (x : Fin (dyadicVerifierSamplingBits zs) → Bool) :
    binaryValueLE (indexedBoolWord (zeroExtendBitRegister (trialCoinSeed zs x))
      (dyadicVerifierSamplingBits zs+1) 0)=(coinRegisterNumber x).val := by
  let p := dyadicVerifierSamplingBits zs
  let f := zeroExtendBitRegister (trialCoinSeed zs x)
  obtain ⟨hl,hg⟩ := indexedBoolWord_getElem f (p+1) 0
  have he : indexedBoolWord f (p+1) 0=List.ofFn x++[false] := by
    apply List.ext_getElem
    · simpa only [List.length_append,List.length_ofFn,List.length_singleton] using hl
    · intro i hi _
      rw [hg i hi,zero_add]
      change zeroExtendBitRegister (trialCoinSeed zs x) i=_
      rw [trialCoinSeed_apply]
      by_cases h : i<p
      · change i<dyadicVerifierSamplingBits zs at h
        simp only [dif_pos h,List.getElem_append_left (show i<(List.ofFn x).length by simpa using h),List.getElem_ofFn]
      · have heq : i=p := by rw [hl] at hi; omega
        subst i
        have hn : ¬p<dyadicVerifierSamplingBits zs := Nat.lt_irrefl p
        simp only [dif_neg hn,List.getElem_append_right (by simp [p] : (List.ofFn x).length≤p),
          List.length_ofFn,Nat.sub_self,List.getElem_singleton]
  rw [he,binaryValueLE_trailingFalse]
  rfl

theorem trialProgrammedCoin_flag (zs : List ℤ) (x : Fin (dyadicVerifierSamplingBits zs) → Bool)
    (i : Fin (zs.length+1)) :
    trialProgrammedCoin zs x (trialFlag zs i)=
      decide ((sampleIntegerWeights (zs.map Int.natAbs) (coinRegisterNumber x).val).getD zs.length=i.val) := by
  let p := dyadicVerifierSamplingBits zs
  let R := trialSelector zs
  let f := zeroExtendBitRegister (trialCoinSeed zs x)
  have hc : ∀ j≥p+1, f j=false := by
    intro j hj
    change zeroExtendBitRegister (trialCoinSeed zs x) j=false
    rw [trialCoinSeed_apply,dif_neg (by omega)]
  have he : binaryValueLE (indexedBoolWord f (p+1) 0)=(coinRegisterNumber x).val := trialCoinSeed_index zs x
  have ht := (compileSamplerFlags_withFallback (zs.map Int.natAbs) p (p+1) le_rfl
    (dyadicVerifierSamplingBits_spec zs)).2.2.2.2 f hc (he.symm ▸ (coinRegisterNumber x).isLt)
  have hR : compileSamplerFlags (completeSamplerWeights (zs.map Int.natAbs) (2^p)) p (p+1)=R := rfl
  simp only [List.length_map,he,hR] at ht
  have hi : i.val<R.outputs.length := (trialSelector_size zs).2.2.symm ▸ i.isLt
  have hl : i.val<(R.outputs.map (reversibleBitCircuitRun R.gates f)).length := by simpa using hi
  have h := List.getElem_of_eq ht hl
  simpa only [List.getElem_map,List.getElem_range,trialProgrammedCoin,trialFlag,reversibleRegisterRun] using h

theorem trialSelector_amplitude (zs : List ℤ)
    (x : (Fin (trialSelectorWidth zs) → Bool) → ℂ) (u : Fin (dyadicVerifierSamplingBits zs) → Bool) :
    pairCircuitVector (trialSelectorGates zs) x (trialProgrammedCoin zs u) = x (trialCoinSeed zs u) :=
  pairedControlProgram_onForward _ _ _ _

end QMA1D

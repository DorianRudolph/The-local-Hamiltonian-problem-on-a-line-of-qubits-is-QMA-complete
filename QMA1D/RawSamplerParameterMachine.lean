import QMA1D.RawVerifierArithmeticMachine

/-! Compute the sampling work from the coefficient and threshold tapes. -/

namespace QMA1D

open Turing

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure RawSamplerBounds where
  scale : BinaryRational
  lower : BinaryRational
  upper : BinaryRational
  scaleCanonical : scale.Canonical
  lowerCanonical : lower.Canonical
  upperCanonical : upper.Canonical

abbrev RawSamplerBoundsLetter := RationalWordLetter ⊕ RationalOperandLetter

def rawSamplerBoundsTape (p : RawSamplerBounds) : List RawSamplerBoundsLetter :=
  (binaryRationalWord p.scale).map Sum.inl++(rationalOperandWords p.lower p.upper).map Sum.inr

private def samplerBlank : RawSamplerBoundsLetter := .inl (.inr false)

private def samplerBoundCell (upper : Bool) : RawSamplerBoundsLetter → Option RationalWordLetter
  | .inr (.inl a) => if upper then none else some a
  | .inr (.inr a) => if upper then some a else none
  | .inl _ => none

private theorem samplerBoundCell_exact (p : RawSamplerBounds) (upper : Bool) :
    (rawSamplerBoundsTape p).filterMap (samplerBoundCell upper)=
      binaryRationalWord (if upper then p.upper else p.lower) := by
  cases upper <;> simp only [rawSamplerBoundsTape,rationalOperandWords,List.map_append,List.map_map,List.filterMap_append,
    List.filterMap_map,Function.comp_def,samplerBoundCell,ite_true,ite_false,Bool.false_eq_true,List.filterMap_none,
    List.filterMap_some,List.nil_append,List.append_nil]

private noncomputable def samplerScale : RationalTapeArithmetic rawSamplerBoundsTape :=
  RationalTapeArithmetic.ofFilter RawSamplerBounds.scale RawSamplerBounds.scaleCanonical
    (Sum.elim some (fun _ => none))
    (fun p => taggedLeft_concat _ _)

private noncomputable def samplerLo : RationalTapeArithmetic rawSamplerBoundsTape :=
  RationalTapeArithmetic.ofFilter RawSamplerBounds.lower RawSamplerBounds.lowerCanonical
    (samplerBoundCell false) (fun p => samplerBoundCell_exact p false)

private noncomputable def samplerHi : RationalTapeArithmetic rawSamplerBoundsTape :=
  RationalTapeArithmetic.ofFilter RawSamplerBounds.upper RawSamplerBounds.upperCanonical
    (samplerBoundCell true) (fun p => samplerBoundCell_exact p true)

private noncomputable def twiceScale : RationalTapeArithmetic rawSamplerBoundsTape :=
  (RationalTapeArithmetic.constant 2).mul samplerBlank samplerScale

private noncomputable def samplerRoundsRoutine : RationalTapeArithmetic rawSamplerBoundsTape :=
  let d := (samplerHi.sub samplerBlank samplerLo).div samplerBlank twiceScale
  let c := (RationalTapeArithmetic.constant 3).div samplerBlank (d.mul samplerBlank d)
  c.ceilValue.add samplerBlank (RationalTapeArithmetic.constant 1)

private noncomputable def samplerCutoffRoutine : RationalTapeArithmetic rawSamplerBoundsTape :=
  let h : RationalTapeArithmetic rawSamplerBoundsTape := RationalTapeArithmetic.constant (1/2)
  let lo := h.sub samplerBlank (samplerHi.div samplerBlank twiceScale)
  let hi := h.sub samplerBlank (samplerLo.div samplerBlank twiceScale)
  let s := samplerRoundsRoutine.mul samplerBlank (lo.add samplerBlank hi)
  (s.div samplerBlank (RationalTapeArithmetic.constant 2)).ceilValue

def rawSamplerRoundCutoff (p : RawSamplerBounds) : BinaryRational × BinaryRational :=
  let m := (binaryVerifierRounds p.scale p.lower p.upper).1
  (m,(verifierThresholdExpression m p.scale p.lower p.upper).runCeil.1)

theorem rawSamplerRoundCutoff_canonical (p : RawSamplerBounds) :
    (rawSamplerRoundCutoff p).1.Canonical ∧ (rawSamplerRoundCutoff p).2.Canonical :=
  ⟨samplerRoundsRoutine.canonical p,samplerCutoffRoutine.canonical p⟩

/-- Compute the number of repeated trials and the acceptance cutoff directly
from the three rational words, including both ceiling operations. -/
noncomputable def rawSamplerRoundCutoff_polytime :
    TM2ComputableInPolyTime rawSamplerBoundsTape
      (fun p : BinaryRational × BinaryRational => rationalOperandWords p.1 p.2) rawSamplerRoundCutoff := by
  let F := machineEncodedFanout_polytime samplerRoundsRoutine.machine samplerCutoffRoutine.machine
    samplerBlank (.inr false) (.inr false)
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  exact F.outputsFun p

structure RawSamplerTapeInput where
  grid : ℕ
  numerators : List BinaryInteger
  lower : BinaryRational
  upper : BinaryRational
  lowerCanonical : lower.Canonical
  upperCanonical : upper.Canonical

abbrev RawSamplerScaleLetter := Option (Bool ⊕ Bool) ⊕ Unit
abbrev RawSamplerLetter := RawSamplerScaleLetter ⊕ RationalOperandLetter

private def rawSamplerScaleTape (p : RawSamplerTapeInput) : List RawSamplerScaleLetter :=
  (encodedRows signedWord p.numerators).map Sum.inl++(unaryRationalWord p.grid).map Sum.inr

def rawSamplerTape (p : RawSamplerTapeInput) : List RawSamplerLetter :=
  (rawSamplerScaleTape p).map Sum.inl++(rationalOperandWords p.lower p.upper).map Sum.inr

private def rawSamplerCoinBits (p : RawSamplerTapeInput) : ℕ := (binarySamplerCount p.numerators).1

private def rawSamplerScaleData (p : RawSamplerTapeInput) : ℕ × ℕ := (rawSamplerCoinBits p,p.grid)

private noncomputable def rawSamplerScaleData_polytime :
    TM2ComputableInPolyTime rawSamplerScaleTape samplerNormalizationUnaryEncoding rawSamplerScaleData := by
  let F := machineMapOutputLetters_polytime binarySamplerCount_polytime
    (Sum.inl : Unit → Unit ⊕ Unit) () (.inl ())
  let A : TM2ComputableInPolyTime (fun p : RawSamplerTapeInput => encodedRows signedWord p.numerators)
      (fun n => (unaryRationalWord n).map (Sum.inl : Unit → Unit ⊕ Unit)) rawSamplerCoinBits :=
    {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=fun p => F.outputsFun p.numerators}
  let G := wordFilterMap_polytime (fun a : Unit => some (Sum.inr a : Unit ⊕ Unit)) (.inr ())
  let B : TM2ComputableInPolyTime (fun p : RawSamplerTapeInput => unaryRationalWord p.grid)
      (fun n => (unaryRationalWord n).map (Sum.inr : Unit → Unit ⊕ Unit)) RawSamplerTapeInput.grid := by
    refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
    intro p
    simpa only [List.filterMap_eq_map'] using G.outputsFun (unaryRationalWord p.grid)
  let C := machineEncodedAppend_polytime A B none () (.inl ())
  refine {toTM2ComputableAux:=C.toTM2ComputableAux,time:=C.time,outputsFun:=?_}
  intro p
  exact C.outputsFun p

private def rawSamplerRatio (p : RawSamplerTapeInput) : BinaryRational :=
  (binarySamplerNormalization (rawSamplerCoinBits p) p.grid).1

private def rawSamplerBounds (p : RawSamplerTapeInput) : RawSamplerBounds :=
  ⟨rawSamplerRatio p,p.lower,p.upper,(binarySamplerNormalization_spec ..).1,p.lowerCanonical,p.upperCanonical⟩

private noncomputable def rawSamplerBounds_polytime :
    TM2ComputableInPolyTime rawSamplerTape rawSamplerBoundsTape rawSamplerBounds := by
  let F := machineComposition_polytime rawSamplerScaleData_polytime binarySamplerNormalizationUnary_polytime (.inl ())
  let A := machineMapOutputLetters_polytime F (Sum.inl : RationalWordLetter → RawSamplerBoundsLetter)
    (.inr false) samplerBlank
  let G := wordFilterMap_polytime (fun a : RationalOperandLetter => some (Sum.inr a : RawSamplerBoundsLetter)) samplerBlank
  let B : TM2ComputableInPolyTime (fun p : RawSamplerTapeInput => rationalOperandWords p.lower p.upper)
      (fun xs => xs) (fun p => (rationalOperandWords p.lower p.upper).map
        (Sum.inr : RationalOperandLetter → RawSamplerBoundsLetter)) := by
    refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
    intro p
    simpa only [List.filterMap_eq_map'] using G.outputsFun (rationalOperandWords p.lower p.upper)
  let C := machineEncodedAppend_polytime A B (.inl none) (.inl (.inr false)) samplerBlank
  refine {toTM2ComputableAux:=C.toTM2ComputableAux,time:=C.time,outputsFun:=?_}
  intro p
  exact C.outputsFun p

/-- Obtain the two binary counts from a unary grid, signed coefficient
words and adjusted bounds. The sampler scale is computed on tape. -/
noncomputable def rawSamplerParameters_polytime :
    TM2ComputableInPolyTime rawSamplerTape (fun p : BinaryRational × BinaryRational => rationalOperandWords p.1 p.2)
      (fun p => rawSamplerRoundCutoff (rawSamplerBounds p)) := by
  let G := machineComposition_polytime rawSamplerBounds_polytime rawSamplerRoundCutoff_polytime samplerBlank
  exact G

private def samplerInputFromVerifier (p : RawVerifierInstance) : RawSamplerTapeInput :=
  ⟨rawVerifierGrid p.bounds,rawVerifierNumerators p,(rawVerifierAdjustedBounds p.bounds).1,
    (rawVerifierAdjustedBounds p.bounds).2,(rawVerifierAdjustedBounds_canonical p.bounds).1,
    (rawVerifierAdjustedBounds_canonical p.bounds).2⟩

private noncomputable def verifierBoundsView_polytime :
    TM2ComputableInPolyTime rawVerifierInputTape rawVerifierBoundsTape RawVerifierInstance.bounds := by
  let F := wordFilterMap_polytime (Sum.elim (some : RawVerifierBoundsLetter → Option RawVerifierBoundsLetter)
    (fun _ : Option RawVerifierCoefficientLetter => none)) (.inl ())
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have h := F.outputsFun (rawVerifierInputTape p)
  change TM2OutputsInTime F.tm _ (some ((taggedLeft (rawVerifierInputTape p)).map _)) _ at h
  have he : taggedLeft (rawVerifierInputTape p)=rawVerifierBoundsTape p.bounds := taggedLeft_concat _ _
  rw [he] at h
  exact h

private noncomputable def verifierSamplerInput_polytime :
    TM2ComputableInPolyTime rawVerifierInputTape rawSamplerTape samplerInputFromVerifier := by
  let W := verifierBoundsView_polytime
  let G := machineComposition_polytime W rawVerifierGrid_polytime (.inl ())
  let N := machineEncodedFanout_polytime rawVerifierNumerators_polytime G (.inl (.inl ())) none ()
  let A := machineComposition_polytime W rawVerifierAdjustedBounds_polytime (.inl ())
  let F := machineEncodedFanout_polytime N A (.inl (.inl ())) (.inl none) (.inl (.inr false))
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  exact F.outputsFun p

def rawVerifierRoundCutoff (p : RawVerifierInstance) : BinaryRational × BinaryRational :=
  rawSamplerRoundCutoff (rawSamplerBounds (samplerInputFromVerifier p))

/-- The verifier arithmetic machine starts at the original Hamiltonian and
original promise bounds and emits the two counts used by the coherent gate
compiler. All intermediate numerical records are generated on the tape. -/
noncomputable def rawVerifierRoundCutoff_polytime :
    TM2ComputableInPolyTime rawVerifierInputTape
      (fun p : BinaryRational × BinaryRational => rationalOperandWords p.1 p.2) rawVerifierRoundCutoff := by
  let F := machineComposition_polytime verifierSamplerInput_polytime rawSamplerParameters_polytime (.inl (.inl none))
  exact F

attribute [local irreducible] binaryRoundVerifierFields binarySamplerCoefficients binarySamplerCount
  binaryVerifierRounds binarySamplerNormalization binaryVerifierInputThresholdExpression binaryVerifierPrecisionExpression

theorem rawVerifierRoundCutoff_counts (p : RawVerifierInstance) :
    let R := (binaryRationalVerifier p.chain p.bounds.lower p.bounds.upper).1.sampler
    binaryReadNatural (rawVerifierRoundCutoff p).1=R.rounds ∧
      binaryReadNatural (rawVerifierRoundCutoff p).2=R.threshold :=
  ⟨rfl,rfl⟩

theorem rawVerifierNumerators_exact (p : RawVerifierInstance) :
    rawVerifierNumerators p=(binaryRationalVerifier p.chain p.bounds.lower p.bounds.upper).1.sampler.numerators := rfl

theorem rawVerifierRoundCutoff_canonical (p : RawVerifierInstance) :
    (rawVerifierRoundCutoff p).1.Canonical ∧ (rawVerifierRoundCutoff p).2.Canonical :=
  rawSamplerRoundCutoff_canonical (rawSamplerBounds (samplerInputFromVerifier p))

def rawVerifierCoinCount (p : RawVerifierInstance) : ℕ := (binarySamplerCount (rawVerifierNumerators p)).1

theorem rawVerifierCoinCount_exact (p : RawVerifierInstance) :
    rawVerifierCoinCount p=(binaryRationalVerifier p.chain p.bounds.lower p.bounds.upper).1.sampler.coinBits := rfl

/-- Carry the signed mesh numerator tape and the coin count alongside the
binary repetition count and cutoff. -/
noncomputable def rawVerifierSamplerData_polytime :
    TM2ComputableInPolyTime rawVerifierInputTape
      (fun xs : List ((Option (Bool ⊕ Bool) ⊕ Unit) ⊕ RationalOperandLetter) => xs)
      (fun p =>
        ((encodedRows signedWord (rawVerifierNumerators p)).map Sum.inl++
          (unaryRationalWord (rawVerifierCoinCount p)).map Sum.inr).map Sum.inl++
        (rationalOperandWords (rawVerifierRoundCutoff p).1 (rawVerifierRoundCutoff p).2).map Sum.inr) := by
  let G := machineComposition_polytime rawVerifierNumerators_polytime binarySamplerCount_polytime none
  let F := machineEncodedFanout_polytime rawVerifierNumerators_polytime G (.inl (.inl ())) none ()
  exact machineEncodedFanout_polytime F rawVerifierRoundCutoff_polytime (.inl (.inl ())) (.inl none) (.inl (.inr false))

theorem rawSamplerRoundCutoff_values (p : RawSamplerBounds) :
    (rawSamplerRoundCutoff p).1.value=(binaryReadNatural (rawSamplerRoundCutoff p).1 : ℚ) ∧
      (rawSamplerRoundCutoff p).2.value=(binaryReadNatural (rawSamplerRoundCutoff p).2 : ℚ) := by
  let m := (binaryVerifierRounds p.scale p.lower p.upper).1
  let k := dyadicVerifierRounds p.scale.value p.lower.value p.upper.value
  let r : Fin 4 → ℚ := ![p.scale.value,p.lower.value,p.upper.value,m.value]
  obtain ⟨d,h⟩ := finiteRatEntryBits r
  let w := d+2
  have hc : 2≤w := by dsimp [w]; omega
  have ha : p.scale.Canonical ∧ RatFitsBits w p.scale.value :=
    ⟨p.scaleCanonical,ratFitsBits_mono (Nat.le_add_right ..) (h 0)⟩
  have hb : p.lower.Canonical ∧ RatFitsBits w p.lower.value :=
    ⟨p.lowerCanonical,ratFitsBits_mono (Nat.le_add_right ..) (h 1)⟩
  have hd : p.upper.Canonical ∧ RatFitsBits w p.upper.value :=
    ⟨p.upperCanonical,ratFitsBits_mono (Nat.le_add_right ..) (h 2)⟩
  obtain ⟨hm,hk⟩ := binaryVerifierRounds_exact p.scale p.lower p.upper w hc ha hb hd
  have hm' : m.Canonical ∧ RatFitsBits w m.value :=
    ⟨hm,ratFitsBits_mono (Nat.le_add_right ..) (h 3)⟩
  obtain ⟨ht,he⟩ := binaryVerifierThreshold_exact m p.scale p.lower p.upper k w hc hm' hk ha hb hd
  change m.value=(binaryReadNatural m : ℚ) ∧ _
  refine ⟨?_,?_⟩
  · rw [binaryReadNatural_exact m k hm hk]
    exact hk
  · let t := (verifierThresholdExpression m p.scale p.lower p.upper).runCeil.1
    change t.value=(binaryReadNatural t : ℚ)
    rw [binaryReadNatural_exact t _ ht he]
    exact he

theorem rawVerifierRoundCutoff_values (p : RawVerifierInstance) :
    (rawVerifierRoundCutoff p).1.value=(binaryReadNatural (rawVerifierRoundCutoff p).1 : ℚ) ∧
      (rawVerifierRoundCutoff p).2.value=(binaryReadNatural (rawVerifierRoundCutoff p).2 : ℚ) :=
  rawSamplerRoundCutoff_values (rawSamplerBounds (samplerInputFromVerifier p))

end QMA1D

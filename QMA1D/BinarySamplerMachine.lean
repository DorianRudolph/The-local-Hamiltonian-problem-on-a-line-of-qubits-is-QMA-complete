import QMA1D.BinarySamplerSetup
import QMA1D.BinaryNaturalCeilingMachine

/-! Integer mesh numerators and the sampler's rational parameter calculations. -/

namespace QMA1D

open Turing BinaryRationalExpression

set_option maxHeartbeats 1500000

private def numeratorLetter : RationalWordLetter → Option (Bool ⊕ Bool)
  | .inr s => some (.inr s)
  | .inl (.inl b) => some (.inl b)
  | .inl (.inr _) => none

private theorem numeratorLetter_exact (q : BinaryRational) :
    (binaryRationalWord q).filterMap numeratorLetter=signedWord q.numerator := by
  simp only [binaryRationalWord,signedWord,List.filterMap_cons,List.filterMap_append,List.filterMap_map,
    Function.comp_def,numeratorLetter,List.filterMap_eq_map',List.filterMap_none,List.append_nil]

private noncomputable def rationalNumerator_polytime :
    TM2ComputableInPolyTime binaryRationalWord signedWord BinaryRational.numerator := by
  let G := wordFilterMap_polytime numeratorLetter (.inr false)
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  simpa only [id,numeratorLetter_exact] using G.outputsFun (binaryRationalWord p)

structure SamplerCoefficientsMachineInput where
  sites : ℕ
  chain : BinaryXYZChain sites
  precision : ℕ
  width : ℕ
  scalarFits : chain.scalar.Canonical ∧ RatFitsBits width chain.scalar.value
  coefficientsFit : chain.coefficientsFit width

private theorem samplerCoefficientFits (p : SamplerCoefficientsMachineInput) (t : XYZPauliTerm p.sites) :
    (p.chain.binaryCoefficient t).Canonical ∧ RatFitsBits p.width (p.chain.binaryCoefficient t).value := by
  rcases t with _ | ⟨e,a⟩ | ⟨i,a⟩
  · exact p.scalarFits
  · exact p.coefficientsFit.1 e a
  · exact p.coefficientsFit.2 i a

private def meshRecord (p : SamplerCoefficientsMachineInput) (t : XYZPauliTerm p.sites) : RationalExpressionTapeInput 3 :=
  let W := p.width+p.precision+1
  let b := binaryTwoPower p.precision
  let E : BinaryRationalExpression := .floor ((word b).mul (word (p.chain.binaryCoefficient t)))
  have hb : b.Canonical ∧ RatFitsBits W b.value := ⟨binaryTwoPower_canonical _,by
    rw [show b.value=(2 : ℚ)^p.precision from binaryTwoPower_exact _]
    exact ratFitsBits_mono (by dsimp only [W]; omega) (ratFitsBits_two_pow _)⟩
  have ht := samplerCoefficientFits p t
  have hL : E.literalsBounded W := ⟨hb,ht.1,ratFitsBits_mono (by dsimp only [W]; omega) ht.2⟩
  ⟨E,W,hL,le_rfl⟩

private def samplerCoefficientRows (p : SamplerCoefficientsMachineInput) : List (RationalExpressionTapeInput 3) :=
  List.ofFn (meshRecord p ∘ (xyzPauliTermIndex p.sites).symm)

def samplerCoefficientEncoding (p : SamplerCoefficientsMachineInput) : List (Option (Option RationalProgramLetter)) :=
  encodedRows rationalExpressionProgramEncoding (samplerCoefficientRows p)

private noncomputable def samplerSingleCoefficient_polytime :
    TM2ComputableInPolyTime (rationalExpressionProgramEncoding (r := 3)) signedWord
      (fun p => p.expression.run.1.numerator) :=
  machineComposition_polytime (rationalExpressionProgram_polytime 3) rationalNumerator_polytime (.inr false)

/-- Read every signed integer coefficient of the mesh Hamiltonian on tape. -/
noncomputable def binarySamplerCoefficients_polytime :
    TM2ComputableInPolyTime samplerCoefficientEncoding (encodedRows signedWord)
      (fun p => (binarySamplerCoefficients p.chain p.precision).1) := by
  let G := machineMapRows_polytime samplerSingleCoefficient_polytime none
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  have he : (samplerCoefficientRows p).map (fun q => q.expression.run.1.numerator)=
      (binarySamplerCoefficients p.chain p.precision).1 := by
    simp only [samplerCoefficientRows,binarySamplerCoefficients,List.map_ofFn,Function.comp_def,meshRecord,
      binaryMeshNumerator]
  have h := G.outputsFun (samplerCoefficientRows p)
  rw [he] at h
  exact h

private def normalizationRecord (kp : ℕ × ℕ) : RationalExpressionTapeInput 3 :=
  let W := kp.1+kp.2+1
  let E := (word (binaryTwoPower kp.1)).div (word (binaryTwoPower kp.2))
  have liftFits (n : ℕ) (h : n+1 ≤ W) : (binaryTwoPower n).Canonical ∧ RatFitsBits W (binaryTwoPower n).value := by
    refine ⟨binaryTwoPower_canonical n,?_⟩
    rw [binaryTwoPower_exact]
    exact ratFitsBits_mono h (ratFitsBits_two_pow _)
  ⟨E,W,⟨liftFits _ (by dsimp only [W]; omega),liftFits _ (by dsimp only [W]; omega)⟩,le_rfl⟩

def samplerNormalizationEncoding (p : ℕ × ℕ) : List (Option RationalProgramLetter) :=
  rationalExpressionProgramEncoding (normalizationRecord p)

/-- Compute the sampler's normalization from the two dyadic powers. -/
noncomputable def binarySamplerNormalization_polytime :
    TM2ComputableInPolyTime samplerNormalizationEncoding binaryRationalWord
      (fun p => (binarySamplerNormalization p.1 p.2).1) := by
  let G := rationalExpressionProgram_polytime 3
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  exact G.outputsFun (normalizationRecord p)

structure VerifierRoundsMachineInput where
  scale : BinaryRational
  lower : BinaryRational
  upper : BinaryRational
  width : ℕ
  widthValid : 2 ≤ width
  scaleFits : scale.Canonical ∧ RatFitsBits width scale.value
  lowerFits : lower.Canonical ∧ RatFitsBits width lower.value
  upperFits : upper.Canonical ∧ RatFitsBits width upper.value

private theorem verifierParamConstants (p : VerifierRoundsMachineInput) :
    (inputConstant 2).literalsBounded p.width ∧ (inputConstant 3).literalsBounded p.width ∧
      (inputConstant (1/2)).literalsBounded p.width := by
  refine ⟨inputConstant_bound _ _ (ratFitsBits_mono p.widthValid ?_),
    inputConstant_bound _ _ (ratFitsBits_mono p.widthValid ?_),
    inputConstant_bound _ _ (ratFitsBits_mono p.widthValid ?_)⟩
  all_goals norm_num [RatFitsBits]

private def roundsRecord (p : VerifierRoundsMachineInput) : RationalExpressionTapeInput 21 :=
  let E := verifierRoundsExpression p.scale p.lower p.upper
  let ⟨hTwo,hThree,_⟩ := verifierParamConstants p
  let guard := And.intro (And.intro p.upperFits p.lowerFits) (And.intro hTwo p.scaleFits)
  ⟨E,p.width,⟨hThree,guard,guard⟩,le_rfl⟩

def verifierRoundsEncoding (p : VerifierRoundsMachineInput) : List (Option RationalProgramLetter) :=
  rationalExpressionProgramEncoding (roundsRecord p)

private noncomputable def addOneRationalWord_polytime :
    TM2ComputableInPolyTime (fun q : PositiveRationalTape => binaryRationalWord q.val)
      binaryRationalWord (fun q => (q.val.add (binaryEncodeRational 1)).1) := by
  let A := wordFilterMap_polytime (fun a : RationalWordLetter => some (Sum.inl a : RationalOperandLetter)) (.inl (.inr false))
  let B := machineComposition_polytime A (wordAppendOne_polytime (.inr (.inr false) : RationalOperandLetter)) (.inl (.inr false))
  let C := machineComposition_polytime B (wordAppendOne_polytime (.inr (.inl (.inl true)) : RationalOperandLetter)) (.inl (.inr false))
  let D := machineComposition_polytime C (wordAppendOne_polytime (.inr (.inl (.inr true)) : RationalOperandLetter)) (.inl (.inr false))
  let lift (q : PositiveRationalTape) : PositiveRationalOperands :=
    ⟨(q.val,binaryEncodeRational 1),q.property,(binaryEncodeRational_canonical 1).2.2.1⟩
  let E : TM2ComputableInPolyTime (fun q : PositiveRationalTape => binaryRationalWord q.val)
      (fun q : PositiveRationalOperands => rationalOperandWords q.val.1 q.val.2) lift := by
    refine {toTM2ComputableAux:=D.toTM2ComputableAux,time:=D.time,outputsFun:=?_}
    intro q
    have hOne : binaryRationalWord (binaryEncodeRational 1)=[.inr false,.inl (.inl true),.inl (.inr true)] := rfl
    simpa only [Function.comp_def,id,List.filterMap_eq_map',lift,rationalOperandWords,hOne,List.map_cons,List.map_nil,
      List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using D.outputsFun (binaryRationalWord q.val)
  let G := machineComposition_polytime E rationalRegisterAdd_polytime (Sum.inl (.inr false) : RationalOperandLetter)
  exact G

/-- Compute the sampler's repeat count, using an actual natural ceiling
followed by increment. -/
noncomputable def binaryVerifierRounds_polytime :
    TM2ComputableInPolyTime verifierRoundsEncoding binaryRationalWord
      (fun p => (binaryVerifierRounds p.scale p.lower p.upper).1) := by
  let G := rationalExpressionRunCeil_polytime 21
  let F : TM2ComputableInPolyTime (rationalExpressionProgramEncoding (r := 21))
      (fun q : PositiveRationalTape => binaryRationalWord q.val)
      (fun p => ⟨p.expression.runCeil.1,by
        change 0 < binaryValueLE [true]
        decide⟩) := by
    exact {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=G.outputsFun}
  let H := machineComposition_polytime F addOneRationalWord_polytime (.inr false)
  refine {toTM2ComputableAux:=H.toTM2ComputableAux,time:=H.time,outputsFun:=?_}
  intro p
  exact H.outputsFun (roundsRecord p)

structure VerifierSamplerThresholdMachineInput extends VerifierRoundsMachineInput where
  rounds : BinaryRational
  roundsFit : rounds.Canonical ∧ RatFitsBits width rounds.value

private def samplerThresholdRecord (p : VerifierSamplerThresholdMachineInput) : RationalExpressionTapeInput 23 :=
  let E := verifierThresholdExpression p.rounds p.scale p.lower p.upper
  let ⟨hTwo,_,hHalf⟩ := verifierParamConstants p.toVerifierRoundsMachineInput
  have h : E.literalsBounded p.width :=
    ⟨⟨p.roundsFit,⟨⟨hHalf,p.upperFits,hTwo,p.scaleFits⟩,⟨hHalf,p.lowerFits,hTwo,p.scaleFits⟩⟩⟩,hTwo⟩
  ⟨E,p.width,h,le_rfl⟩

def verifierSamplerThresholdEncoding (p : VerifierSamplerThresholdMachineInput) : List (Option RationalProgramLetter) :=
  rationalExpressionProgramEncoding (samplerThresholdRecord p)

/-- Compute the acceptance-count threshold using the same tape interpreter. -/
noncomputable def binaryVerifierSamplerThreshold_polytime :
    TM2ComputableInPolyTime verifierSamplerThresholdEncoding binaryRationalWord
      (fun p => (verifierThresholdExpression p.rounds p.scale p.lower p.upper).runCeil.1) := by
  let G := rationalExpressionRunCeil_polytime 23
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  exact G.outputsFun (samplerThresholdRecord p)

end QMA1D

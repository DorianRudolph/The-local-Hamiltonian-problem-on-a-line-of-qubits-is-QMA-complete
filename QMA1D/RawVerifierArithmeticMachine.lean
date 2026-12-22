import QMA1D.RationalTapeArithmetic
import QMA1D.UnaryNumericalMachine
import QMA1D.BinaryRationalVerifier
import QMA1D.BinarySamplerUnaryNormalizationMachine

/-! Initial verifier arithmetic on raw rational words. The input contains
the site count and two promise bounds. It contains no register program,
grid exponent or adjusted threshold. -/

namespace QMA1D

open Turing

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure RawVerifierBounds where
  sites : ℕ
  lower : BinaryRational
  upper : BinaryRational
  lowerCanonical : lower.Canonical
  upperCanonical : upper.Canonical

abbrev RawVerifierBoundsLetter := Unit ⊕ RationalOperandLetter

def rawVerifierBoundsTape (p : RawVerifierBounds) : List RawVerifierBoundsLetter :=
  (unaryRationalWord p.sites).map Sum.inl++(rationalOperandWords p.lower p.upper).map Sum.inr

private def rawBoundsBlank : RawVerifierBoundsLetter := .inl ()

private def boundPick (upper : Bool) : RawVerifierBoundsLetter → Option RationalWordLetter
  | .inr (.inl a) => if upper then none else some a
  | .inr (.inr a) => if upper then some a else none
  | _ => none

private theorem boundPick_exact (p : RawVerifierBounds) (upper : Bool) :
    (rawVerifierBoundsTape p).filterMap (boundPick upper)=binaryRationalWord (if upper then p.upper else p.lower) := by
  cases upper <;> simp only [rawVerifierBoundsTape,unaryRationalWord,rationalOperandWords,List.map_append,List.map_replicate,
    List.map_map,List.filterMap_append,List.filterMap_map,Function.comp_def,boundPick,List.filterMap_replicate,
    Bool.false_eq_true,ite_true,ite_false,List.filterMap_none,List.filterMap_some,List.nil_append,List.append_nil]

private noncomputable def lowerBoundRoutine : RationalTapeArithmetic rawVerifierBoundsTape :=
  RationalTapeArithmetic.ofFilter RawVerifierBounds.lower RawVerifierBounds.lowerCanonical (boundPick false)
    (fun p => boundPick_exact p false)

private noncomputable def upperBoundRoutine : RationalTapeArithmetic rawVerifierBoundsTape :=
  RationalTapeArithmetic.ofFilter RawVerifierBounds.upper RawVerifierBounds.upperCanonical (boundPick true)
    (fun p => boundPick_exact p true)

private def siteTick : RawVerifierBoundsLetter → Option Unit
  | .inl _ => some ()
  | .inr _ => none

private noncomputable def siteCountPlusOne_polytime :
    TM2ComputableInPolyTime rawVerifierBoundsTape unaryRationalWord (fun p => p.sites+1) := by
  let F := wordFilterMap_polytime siteTick ()
  let G := machineComposition_polytime F (wordAppendOne_polytime ()) ()
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,rawVerifierBoundsTape,unaryRationalWord,List.map_replicate,List.filterMap_append,
    List.filterMap_map,siteTick,Function.comp_def,List.filterMap_replicate,List.filterMap_none,List.append_nil,
    List.replicate_succ'] using G.outputsFun (rawVerifierBoundsTape p)

private noncomputable def verifierSizeRoutine : RationalTapeArithmetic rawVerifierBoundsTape where
  value := fun p => binaryEncodeRational (p.sites+1 : ℚ)
  canonical := fun _ => binaryEncodeRational_canonical _
  machine := by
    let F := machineComposition_polytime siteCountPlusOne_polytime unaryCountRational_polytime ()
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    have h := unaryCountRational_encode (p.sites+1) (Nat.succ_pos _)
    have h' : (↑(p.sites+1) : ℚ)=p.sites+1 := Nat.cast_add_one _
    simpa only [Function.comp_def,h,h'] using F.outputsFun p

private noncomputable def verifierGapRoutine : RationalTapeArithmetic rawVerifierBoundsTape :=
  upperBoundRoutine.sub rawBoundsBlank lowerBoundRoutine

private noncomputable def verifierGridRatioRoutine : RationalTapeArithmetic rawVerifierBoundsTape :=
  verifierGapRoutine.div rawBoundsBlank
    ((RationalTapeArithmetic.constant 24).mul rawBoundsBlank verifierSizeRoutine)

def rawVerifierGrid (p : RawVerifierBounds) : ℕ :=
  (binaryVerifierPrecisionExpression p.lower p.upper (binaryEncodeRational (p.sites+1 : ℚ))).runSufficientBits.1

/-- Compute the input grid directly from the raw bounds and site count. -/
noncomputable def rawVerifierGrid_polytime :
    TM2ComputableInPolyTime rawVerifierBoundsTape unaryRationalWord rawVerifierGrid :=
  verifierGridRatioRoutine.sufficientBits

private noncomputable def adjustedBoundRoutine (upper : Bool) : RationalTapeArithmetic rawVerifierBoundsTape :=
  let δ := verifierGapRoutine.div rawBoundsBlank (RationalTapeArithmetic.constant 8)
  if upper then upperBoundRoutine.sub rawBoundsBlank δ else lowerBoundRoutine.add rawBoundsBlank δ

private theorem adjustedBoundRoutine_exact (p : RawVerifierBounds) (upper : Bool) :
    (adjustedBoundRoutine upper).value p=(binaryVerifierInputThresholdExpression p.lower p.upper upper).run.1 := by
  cases upper <;> rfl

def rawVerifierAdjustedBounds (p : RawVerifierBounds) : BinaryRational × BinaryRational :=
  ((binaryVerifierInputThresholdExpression p.lower p.upper false).run.1,
    (binaryVerifierInputThresholdExpression p.lower p.upper true).run.1)

theorem rawVerifierAdjustedBounds_canonical (p : RawVerifierBounds) :
    (rawVerifierAdjustedBounds p).1.Canonical ∧ (rawVerifierAdjustedBounds p).2.Canonical := by
  constructor
  · have h := (adjustedBoundRoutine false).canonical p
    rw [adjustedBoundRoutine_exact] at h
    exact h
  · have h := (adjustedBoundRoutine true).canonical p
    rw [adjustedBoundRoutine_exact] at h
    exact h

/-- Adjust both thresholds on the tape, using the original binary operations. -/
noncomputable def rawVerifierAdjustedBounds_polytime :
    TM2ComputableInPolyTime rawVerifierBoundsTape (fun p : BinaryRational × BinaryRational =>
      rationalOperandWords p.1 p.2) rawVerifierAdjustedBounds := by
  let F := machineEncodedFanout_polytime (adjustedBoundRoutine false).machine (adjustedBoundRoutine true).machine
    rawBoundsBlank (.inr false) (.inr false)
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  simpa only [adjustedBoundRoutine_exact,rawVerifierAdjustedBounds,rationalOperandWords] using F.outputsFun p

abbrev VerifierGridBoundsLetter := Unit ⊕ RationalOperandLetter

/-- Compute and preserve the unary grid and both adjusted bounds for the
subsequent sampler stages. -/
noncomputable def rawVerifierGridBounds_polytime :
    TM2ComputableInPolyTime rawVerifierBoundsTape (fun xs : List VerifierGridBoundsLetter => xs)
      (fun p => (unaryRationalWord (rawVerifierGrid p)).map Sum.inl++
        (rationalOperandWords (rawVerifierAdjustedBounds p).1 (rawVerifierAdjustedBounds p).2).map Sum.inr) := by
  let F := machineEncodedFanout_polytime rawVerifierGrid_polytime rawVerifierAdjustedBounds_polytime
    rawBoundsBlank () (.inl (.inr false))
  exact F

/-- The arithmetic result at one site, with an explicit input grid. -/
structure RawVerifierRoundWord where
  grid : ℕ
  coefficient : BinaryRational
  canonical : coefficient.Canonical

abbrev RawVerifierRoundLetter := RationalWordLetter ⊕ Unit

def rawVerifierRoundWord (p : RawVerifierRoundWord) : List RawVerifierRoundLetter :=
  (binaryRationalWord p.coefficient).map Sum.inl++(unaryRationalWord p.grid).map Sum.inr

private def roundWordBlank : RawVerifierRoundLetter := .inr ()

private noncomputable def rawRoundCoefficient : RationalTapeArithmetic rawVerifierRoundWord :=
  RationalTapeArithmetic.ofFilter RawVerifierRoundWord.coefficient RawVerifierRoundWord.canonical
    (Sum.elim some (fun _ => none))
    (fun p => taggedLeft_concat (binaryRationalWord p.coefficient) (unaryRationalWord p.grid))

private noncomputable def rawRoundPower : RationalTapeArithmetic rawVerifierRoundWord where
  value := fun p => binaryTwoPower p.grid
  canonical := fun p => binaryTwoPower_canonical p.grid
  machine := by
    let F := wordFilterMap_polytime (Sum.elim (fun _ : RationalWordLetter => none) some) ()
    let G : TM2ComputableInPolyTime rawVerifierRoundWord unaryRationalWord RawVerifierRoundWord.grid := by
      refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
      intro p
      have h := F.outputsFun (rawVerifierRoundWord p)
      change TM2OutputsInTime F.tm _ (some ((taggedRight (rawVerifierRoundWord p)).map _)) _ at h
      rw [show taggedRight (rawVerifierRoundWord p)=unaryRationalWord p.grid from taggedRight_concat _ _] at h
      exact h
    let H := machineComposition_polytime G binaryTwoPower_polytime ()
    exact H

private noncomputable def rawRoundTrial : RationalTapeArithmetic rawVerifierRoundWord :=
  let x := rawRoundCoefficient
  let q := rawRoundPower
  let a := RationalTapeArithmetic.selectNegative roundWordBlank x x.neg x
  let y := ((a.mul roundWordBlank q).floor).mul roundWordBlank q.inv
  RationalTapeArithmetic.selectNegative roundWordBlank x y.neg y

private theorem rawRoundTrial_exact (p : RawVerifierRoundWord) :
    rawRoundTrial.value p=(binaryRoundTowardZero p.grid p.coefficient).1 := by
  let x := p.coefficient
  let q := binaryTwoPower p.grid
  let a := if x.isNegative then x.negate else x
  let y := ((a.multiply q).1.floorRational.1.multiply q.reciprocal.1).1
  change (if x.isNegative then y.negate else y)=(binaryRoundTowardZero p.grid x).1
  simp only [y,a,q,binaryRoundTowardZero,binaryDyadicRound,binaryDyadicRoundInstructions,
    rationalProgramRunBinary,List.foldl_cons,List.foldl_nil,RationalInstruction.runBinary,
    Matrix.cons_val_zero,Matrix.cons_val_one,Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 2)≠1),Function.update_of_ne (by decide : (1 : Fin 2)≠0)]

/-- Round a raw rational coefficient, deriving the dyadic power and the
branch choice on tape. -/
noncomputable def rawRoundTowardZero_polytime :
    TM2ComputableInPolyTime rawVerifierRoundWord binaryRationalWord
      (fun p => (binaryRoundTowardZero p.grid p.coefficient).1) := by
  let F := rawRoundTrial.machine
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  simpa only [rawRoundTrial_exact] using F.outputsFun p

/-- The extra bit is the input coefficient's kind, so the machine knows
which entries the verifier rounds before reading mesh numerators. -/
structure RawVerifierMeshWord where
  input : RawVerifierRoundWord
  field : Bool

abbrev RawVerifierCoefficientLetter := Bool ⊕ RationalWordLetter
abbrev RawVerifierMeshLetter := RawVerifierCoefficientLetter ⊕ Unit

private def rawVerifierCoefficientWord (p : RawVerifierMeshWord) : List RawVerifierCoefficientLetter :=
  .inl p.field::(binaryRationalWord p.input.coefficient).map Sum.inr

def rawVerifierMeshWord (p : RawVerifierMeshWord) : List RawVerifierMeshLetter :=
  framedRow (unaryRationalWord p.input.grid) (rawVerifierCoefficientWord p)

private def meshCoefficientCell : RawVerifierMeshLetter → Option RawVerifierRoundLetter
  | .inl (.inr a) => some (.inl a)
  | .inr a => some (.inr a)
  | .inl (.inl _) => none

private theorem meshCoefficientCell_exact (p : RawVerifierMeshWord) :
    (rawVerifierMeshWord p).filterMap meshCoefficientCell=rawVerifierRoundWord p.input := by
  simp only [rawVerifierMeshWord,framedRow,rawVerifierCoefficientWord,rawVerifierRoundWord,List.map_cons,List.map_append,
    List.map_map,List.filterMap_append,List.filterMap_cons,List.filterMap_map,Function.comp_def,meshCoefficientCell,
    List.nil_append,List.filterMap_eq_map']

private noncomputable def meshCoefficientInput_polytime :
    TM2ComputableInPolyTime rawVerifierMeshWord rawVerifierRoundWord RawVerifierMeshWord.input := by
  let F := wordFilterMap_polytime meshCoefficientCell (.inr ())
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  simpa only [meshCoefficientCell_exact] using F.outputsFun (rawVerifierMeshWord p)

private noncomputable def meshLift (r : RationalTapeArithmetic rawVerifierRoundWord) :
    RationalTapeArithmetic rawVerifierMeshWord where
  value := r.value ∘ RawVerifierMeshWord.input
  canonical := fun p => r.canonical p.input
  machine := machineComposition_polytime meshCoefficientInput_polytime r.machine (.inr ())

private def meshFlagCell : RawVerifierMeshLetter → Option RationalWordLetter
  | .inl (.inl flag) => some (.inr flag)
  | _ => none

private noncomputable def rawMeshIsField : RationalTapeArithmetic rawVerifierMeshWord where
  value := fun p => binaryEncodeRational (if p.field then -1 else 1)
  canonical := fun p => binaryEncodeRational_canonical _
  machine := by
    let F := wordFilterMap_polytime meshFlagCell (.inr false)
    let G := machineComposition_polytime F
      (RationalTapeArithmetic.appendWord (.inr false : RationalWordLetter) [.inl (.inl true),.inl (.inr true)])
      (.inr false)
    refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
    intro p
    have hu : (rawVerifierMeshWord p).filterMap meshFlagCell=[.inr p.field] := by
      simp only [rawVerifierMeshWord,framedRow,rawVerifierCoefficientWord,List.map_cons,List.map_append,List.map_map,
        List.filterMap_append,List.filterMap_cons,List.filterMap_map,Function.comp_def,meshFlagCell,List.filterMap_none,
        List.append_nil]
    have hv : binaryRationalWord (binaryEncodeRational (if p.field then -1 else 1))=
        [.inr p.field,.inl (.inl true),.inl (.inr true)] := by cases p.field <;> rfl
    simpa only [Function.comp_def,hu,hv,List.singleton_append] using G.outputsFun (rawVerifierMeshWord p)

private noncomputable def rawVerifierMeshRational : RationalTapeArithmetic rawVerifierMeshWord :=
  let word := RationalTapeArithmetic.selectNegative (.inr ()) rawMeshIsField
    (meshLift rawRoundTrial) (meshLift rawRoundCoefficient)
  ((meshLift rawRoundPower).mul (.inr ()) word).floor

private def rawVerifierMeshNumerator (p : RawVerifierMeshWord) : BinaryInteger :=
  (binaryMeshNumerator p.input.grid (if p.field then (binaryRoundTowardZero p.input.grid p.input.coefficient).1
    else p.input.coefficient)).1

private theorem rawVerifierMeshRational_exact (p : RawVerifierMeshWord) :
    (rawVerifierMeshRational.value p).numerator=rawVerifierMeshNumerator p := by
  have hf : (rawMeshIsField.value p).isNegative=p.field := by
    change (binaryEncodeRational (if p.field then -1 else 1)).isNegative=p.field
    cases p.field <;> rfl
  change (((binaryTwoPower p.input.grid).multiply
    (if (rawMeshIsField.value p).isNegative then rawRoundTrial.value p.input
      else p.input.coefficient)).1.floorRational.1).numerator=_
  rw [hf,rawRoundTrial_exact]
  rfl

private def meshNumeratorLetter : RationalWordLetter → Option (Bool ⊕ Bool)
  | .inr b => some (.inr b)
  | .inl (.inl b) => some (.inl b)
  | .inl (.inr _) => none

private noncomputable def meshRationalNumerator_polytime :
    TM2ComputableInPolyTime binaryRationalWord signedWord BinaryRational.numerator := by
  let F := wordFilterMap_polytime meshNumeratorLetter (.inr false)
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro q
  have he : (binaryRationalWord q).filterMap meshNumeratorLetter=signedWord q.numerator := by
    simp only [binaryRationalWord,signedWord,List.filterMap_cons,List.filterMap_append,List.filterMap_map,
      Function.comp_def,meshNumeratorLetter,List.filterMap_eq_map',List.filterMap_none,List.append_nil]
  simpa only [id,he] using F.outputsFun (binaryRationalWord q)

/-- Obtain the exact signed mesh numerator from the original coefficient,
its kind and the grid. -/
noncomputable def rawMeshNumerator_polytime :
    TM2ComputableInPolyTime rawVerifierMeshWord signedWord rawVerifierMeshNumerator := by
  let F := machineComposition_polytime rawVerifierMeshRational.machine meshRationalNumerator_polytime (.inr false)
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,rawVerifierMeshRational_exact] using F.outputsFun p

structure RawVerifierInstance where
  bounds : RawVerifierBounds
  chain : BinaryXYZChain bounds.sites
  width : ℕ
  scalarFits : chain.scalar.Canonical ∧ RatFitsBits width chain.scalar.value
  coefficientsFit : chain.coefficientsFit width

private def isFieldTerm {n : ℕ} : XYZPauliTerm n → Bool
  | .inr (.inr _) => true
  | _ => false

private theorem rawVerifierInput_canonical (p : RawVerifierInstance) (t : XYZPauliTerm p.bounds.sites) :
    (p.chain.binaryCoefficient t).Canonical := by
  rcases t with _ | ⟨e,a⟩ | ⟨q,a⟩
  · exact p.scalarFits.1
  · exact (p.coefficientsFit.1 e a).1
  · exact (p.coefficientsFit.2 q a).1

private def rawVerifierTermRecord (p : RawVerifierInstance) (t : XYZPauliTerm p.bounds.sites) : RawVerifierMeshWord :=
  ⟨⟨rawVerifierGrid p.bounds,p.chain.binaryCoefficient t,rawVerifierInput_canonical p t⟩,isFieldTerm t⟩

private def rawVerifierTermRecords (p : RawVerifierInstance) : List RawVerifierMeshWord :=
  List.ofFn fun i => rawVerifierTermRecord p ((xyzPauliTermIndex p.bounds.sites).symm i)

private def rawVerifierCoefficientRows (p : RawVerifierInstance) : List (Option RawVerifierCoefficientLetter) :=
  encodedRows rawVerifierCoefficientWord (rawVerifierTermRecords p)

def rawVerifierInputTape (p : RawVerifierInstance) : List (RawVerifierBoundsLetter ⊕ Option RawVerifierCoefficientLetter) :=
  (rawVerifierBoundsTape p.bounds).map Sum.inl++(rawVerifierCoefficientRows p).map Sum.inr

private def rawVerifierFramingData (p : RawVerifierInstance) : List Unit × List (List RawVerifierCoefficientLetter) :=
  (unaryRationalWord (rawVerifierGrid p.bounds),(rawVerifierTermRecords p).map rawVerifierCoefficientWord)

private noncomputable def rawVerifierFramingData_polytime :
    TM2ComputableInPolyTime rawVerifierInputTape rowFrameTaggedEncoding rawVerifierFramingData := by
  let F := machineMapOutputLetters_polytime rawVerifierGrid_polytime
    (Sum.inl : Unit → Unit ⊕ Option RawVerifierCoefficientLetter) () (.inl ())
  let A : TM2ComputableInPolyTime (rawVerifierBoundsTape ∘ RawVerifierInstance.bounds)
      (fun p => (unaryRationalWord (rawVerifierGrid p.bounds)).map
        (Sum.inl : Unit → Unit ⊕ Option RawVerifierCoefficientLetter)) id :=
    {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=fun p => F.outputsFun p.bounds}
  let G := wordFilterMap_polytime (fun a : Option RawVerifierCoefficientLetter =>
    some (Sum.inr a : Unit ⊕ Option RawVerifierCoefficientLetter)) (.inl ())
  let B : TM2ComputableInPolyTime rawVerifierCoefficientRows (fun xs => xs)
      (fun p => (rawVerifierCoefficientRows p).map (Sum.inr : Option RawVerifierCoefficientLetter → Unit ⊕ Option RawVerifierCoefficientLetter)) := by
    refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
    intro p
    simpa only [List.filterMap_eq_map'] using G.outputsFun (rawVerifierCoefficientRows p)
  let C := machineEncodedAppend_polytime A B rawBoundsBlank none (.inl ())
  refine {toTM2ComputableAux:=C.toTM2ComputableAux,time:=C.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,id,rawVerifierInputTape,rowFrameTaggedEncoding,rawVerifierFramingData,
    rawVerifierCoefficientRows,encodedRows,List.flatMap_map] using C.outputsFun p

private noncomputable def rawVerifierFramedRows_polytime :
    TM2ComputableInPolyTime rawVerifierInputTape (encodedRows rawVerifierMeshWord) rawVerifierTermRecords := by
  let F := machineComposition_polytime rawVerifierFramingData_polytime (machineRowFrameTagged_polytime ()) (.inl ())
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have he : encodedRows id ((rawVerifierFramingData p).2.map (framedRow (rawVerifierFramingData p).1))=
      encodedRows rawVerifierMeshWord (rawVerifierTermRecords p) := by
    simp only [rawVerifierFramingData,List.map_map,encodedRows,List.flatMap_map,Function.comp_def,id]
    apply List.flatMap_congr
    intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    rfl
  simpa only [Function.comp_def,he] using F.outputsFun p

def rawVerifierNumerators (p : RawVerifierInstance) : List BinaryInteger :=
  let g := rawVerifierGrid p.bounds
  (binarySamplerCoefficients (binaryRoundVerifierFields p.chain g).1 g).1

private theorem rawVerifierTermMesh_exact (p : RawVerifierInstance) (t : XYZPauliTerm p.bounds.sites) :
    rawVerifierMeshNumerator (rawVerifierTermRecord p t)=
      (binaryMeshNumerator (rawVerifierGrid p.bounds)
        ((binaryRoundVerifierFields p.chain (rawVerifierGrid p.bounds)).1.binaryCoefficient t)).1 := by
  rcases t with _ | ⟨e,a⟩ | ⟨q,a⟩
  · rfl
  · rfl
  · simp only [rawVerifierMeshNumerator,rawVerifierTermRecord,isFieldTerm,ite_true,binaryRoundVerifierFields,
      BinaryXYZChain.binaryCoefficient,eagerFiniteMatrix_apply,Matrix.of_apply,Equiv.symm_apply_apply]

private theorem rawVerifierTermRecords_exact (p : RawVerifierInstance) :
    (rawVerifierTermRecords p).map rawVerifierMeshNumerator=rawVerifierNumerators p := by
  simp only [rawVerifierNumerators,rawVerifierTermRecords,binarySamplerCoefficients,List.map_ofFn,Function.comp_def,
    rawVerifierTermMesh_exact]

/-- From the unrounded Hamiltonian and original bounds, compute the exact
list of signed mesh numerators. The common grid is generated once and is
copied onto each input coefficient row by the machine. -/
noncomputable def rawVerifierNumerators_polytime :
    TM2ComputableInPolyTime rawVerifierInputTape (encodedRows signedWord) rawVerifierNumerators := by
  let F := machineComposition_polytime rawVerifierFramedRows_polytime
    (machineMapRows_polytime rawMeshNumerator_polytime (.inr ())) none
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,rawVerifierTermRecords_exact] using F.outputsFun p

end QMA1D

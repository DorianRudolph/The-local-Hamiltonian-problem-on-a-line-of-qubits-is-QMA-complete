import QMA1D.BinaryPartISetup
import QMA1D.BinarySiteInputs
import QMA1D.RationalTapeArithmetic
import QMA1D.UnaryNumericalMachine
import QMA1D.BinaryDyadicExponentMachine

/-! Compute every Part I setup field directly from the chain length and
the input promise gap. -/

namespace QMA1D

open Turing BinaryRationalExpression

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure RawPartISetupInput where
  length : ℕ
  lengthValid : 2≤length
  gap : BinaryRational
  gapCanonical : gap.Canonical

abbrev RawPartISetupInputLetter := Unit ⊕ RationalWordLetter
private def setupBlank : RawPartISetupInputLetter := .inl ()

def rawPartISetupInputTape (p : RawPartISetupInput) : List RawPartISetupInputLetter :=
  (unaryRationalWord p.length).map Sum.inl++(binaryRationalWord p.gap).map Sum.inr

private abbrev SetupRoutine := RationalTapeArithmetic rawPartISetupInputTape

private noncomputable def partIAdd (a b : SetupRoutine) := a.add setupBlank b
private noncomputable def partIMul (a b : SetupRoutine) := a.mul setupBlank b
private noncomputable def partIDiv (a b : SetupRoutine) := a.div setupBlank b
private noncomputable def partIConstant (q : ℚ) : SetupRoutine := RationalTapeArithmetic.constant q

private noncomputable def partIMax (a b : SetupRoutine) : SetupRoutine :=
  (a.sub setupBlank b).selectNegative setupBlank b a

private theorem partIMax_value (a b : SetupRoutine) (x : RawPartISetupInput) :
    (partIMax a b).value x=
      if ((a.value x).add (b.value x).negate).1.isNegative then b.value x else a.value x := rfl

private theorem runMaxPartI (a b : BinaryRationalExpression) :
    (a.max b).run.1=if (a.run.1.add b.run.1.negate).1.isNegative then b.run.1 else a.run.1 := by
  simp only [BinaryRationalExpression.max,BinaryRationalExpression.sub,BinaryRationalExpression.add,
    BinaryRationalExpression.run,BinaryRationalFoldOp.applyBinary]
  by_cases h : (a.run.1.add b.run.1.negate).1.isNegative = true <;> simp only [h,ite_true,ite_false,Bool.false_eq_true]

private theorem runPowPartI (a : BinaryRationalExpression) (n : ℕ) :
    (a.pow n).run.1=((word a.run.1).pow n).run.1 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [BinaryRationalExpression.pow,BinaryRationalExpression.mul,
      BinaryRationalExpression.run,BinaryRationalFoldOp.applyBinary,ih]

private noncomputable def partIPow (a : SetupRoutine) : ℕ → SetupRoutine
  | 0 => partIConstant 1
  | i+1 => partIMul (partIPow a i) a

private theorem partIPow_value (a : SetupRoutine) (i : ℕ) (x : RawPartISetupInput) :
    (partIPow a i).value x=((word (a.value x)).pow i).run.1 := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [partIPow,partIMul,RationalTapeArithmetic.mul_value,BinaryRationalExpression.pow,
      BinaryRationalExpression.mul,BinaryRationalExpression.run,BinaryRationalFoldOp.applyBinary,ih]

private noncomputable def partICeilExponent (a : SetupRoutine) :
    TM2ComputableInPolyTime rawPartISetupInputTape unaryRationalWord (fun p => (binaryCeilDyadicExponent (a.value p)).1) := by
  let A : TM2ComputableInPolyTime rawPartISetupInputTape (fun q : PositiveRationalTape => binaryRationalWord q.val)
      (fun p => ⟨a.value p,(a.canonical p).2.2.1⟩) :=
    {toTM2ComputableAux:=a.machine.toTM2ComputableAux,time:=a.machine.time,outputsFun:=a.machine.outputsFun}
  let F := machineComposition_polytime A binaryCeilDyadicExponent_polytime (.inr false)
  exact F

private noncomputable def partIPowerCeil (a : SetupRoutine) : SetupRoutine where
  value := fun p => binaryTwoPower (binaryCeilDyadicExponent (a.value p)).1
  canonical := fun _ => binaryTwoPower_canonical _
  machine := machineComposition_polytime (partICeilExponent a) binaryTwoPower_polytime ()

private noncomputable def partIFloorDyadic (a : SetupRoutine) : SetupRoutine :=
  (partIPowerCeil a.inv).inv

private theorem partIFloorDyadic_value (a : SetupRoutine) (x : RawPartISetupInput) :
    (partIFloorDyadic a).value x=(binaryFloorDyadicScale (a.value x)).1 := rfl

private theorem partIPowerCeil_value (a : SetupRoutine) (x : RawPartISetupInput) :
    (partIPowerCeil a).value x=binaryTwoPower (binaryCeilDyadicExponent (a.value x)).1 := rfl

private noncomputable def partISize_polytime :
    TM2ComputableInPolyTime rawPartISetupInputTape unaryRationalWord RawPartISetupInput.length := by
  let F := wordFilterMap_polytime (Sum.elim (some : Unit → Option Unit) (fun _ : RationalWordLetter => none)) ()
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have h := F.outputsFun (rawPartISetupInputTape p)
  change TM2OutputsInTime F.tm _ (some ((taggedLeft (rawPartISetupInputTape p)).map _)) _ at h
  rw [rawPartISetupInputTape,taggedLeft_concat] at h
  exact h

private noncomputable def partIGapRoutine : SetupRoutine :=
  RationalTapeArithmetic.ofFilter RawPartISetupInput.gap RawPartISetupInput.gapCanonical
    (Sum.elim (fun _ => none) some) (fun p => taggedRight_concat _ _)

private noncomputable def partIEncodeCount (f : RawPartISetupInput → ℕ)
    (F : TM2ComputableInPolyTime rawPartISetupInputTape unaryRationalWord f)
    (h : ∀ p, 0<f p) : SetupRoutine where
  value := fun p => binaryEncodeRational (f p : ℚ)
  canonical := fun _ => binaryEncodeRational_canonical _
  machine := by
    let G := machineComposition_polytime F unaryCountRational_polytime ()
    refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
    intro p
    have he := unaryCountRational_encode (f p) (h p)
    simpa only [Function.comp_def,he] using G.outputsFun p

private noncomputable def partILengthRoutine : SetupRoutine :=
  partIEncodeCount RawPartISetupInput.length partISize_polytime (fun p => by have := p.lengthValid; omega)

private noncomputable def partIBondCount_polytime :
    TM2ComputableInPolyTime rawPartISetupInputTape unaryRationalWord (fun p => p.length-1) := by
  let F := machineComposition_polytime partISize_polytime unaryPred_polytime ()
  exact F

private noncomputable def partIBondCountRoutine : SetupRoutine :=
  partIEncodeCount (fun p => p.length-1) partIBondCount_polytime (fun p => by have := p.lengthValid; omega)

private noncomputable def partICoefficientCountRoutine : SetupRoutine := by
  let F := machineComposition_polytime partIBondCount_polytime
    (unaryArithmetic_polytime (.add (.mul (.constant 25374) .input) (.constant 40))) ()
  let A : TM2ComputableInPolyTime rawPartISetupInputTape unaryRationalWord
      (fun p => xyzCoefficientCount (nPath p.length)) := by
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    have h := p.lengthValid
    have he : 25374*(p.length-1)+40=xyzCoefficientCount (nPath p.length) := by
      unfold xyzCoefficientCount nPath
      omega
    simpa only [Function.comp_def,UnaryArithmetic.eval,he,unaryArithmeticWord,unaryRationalWord] using F.outputsFun p
  exact partIEncodeCount _ A (fun p => by unfold xyzCoefficientCount; omega)

private noncomputable def partIEta : SetupRoutine :=
  partIDiv partIGapRoutine (partIConstant 64)

private noncomputable def partIEvenDrive (p : PartIRationalParameters) : SetupRoutine :=
  partIFloorDyadic (partIDiv (partIMul (partIConstant p.siteDrive) partIEta) (partIPow partILengthRoutine 2))

private noncomputable def partIOddDrive (p : PartIRationalParameters) : SetupRoutine :=
  partIPow (partIEvenDrive p) 253

private noncomputable def partIDriveDenom (p : PartIRationalParameters) : SetupRoutine :=
  partIMul (partIPow (partIOddDrive p) 126) (partIPow (partIEvenDrive p) 126)

private noncomputable def partIMediatorDrive (p : PartIRationalParameters) : SetupRoutine :=
  let g := partIDiv (partIConstant p.tableBound) (partIDriveDenom p)
  let R := partIMul partILengthRoutine (partIDiv (partIConstant p.siteNorm) (partIPow (partIOddDrive p) 127))
  let r := partIAdd (partIAdd (partIConstant 1) R) (partIMul partILengthRoutine (partIMax (partIConstant 1) g))
  partIFloorDyadic (partIDiv (partIMul (partIConstant p.mediatorDrive) partIEta) (partIPow r 2))

private noncomputable def partIPerturbation (p : PartIRationalParameters) : SetupRoutine :=
  let g := partIDiv (partIConstant p.tableBound) (partIDriveDenom p)
  let a := partIMul partIBondCountRoutine
    (partIDiv (partIConstant p.mediatorSquareNorm) (partIPow (partIMediatorDrive p) 8191))
  let b := partIMul partILengthRoutine (partIDiv (partIConstant p.siteNorm) (partIPow (partIOddDrive p) 127))
  let c := partIMul partIBondCountRoutine
    (partIDiv (partIMul (partIConstant p.mediatorReadNorm) g) (partIPow (partIMediatorDrive p) mStar))
  partIAdd (partIAdd a b) c

private noncomputable def partIParentPenalty (p : PartIRationalParameters) : SetupRoutine :=
  let M := partIPerturbation p
  (partIDiv (partIAdd (partIAdd (partIMul (partIConstant 2) M) (partIDiv (partIPow M 2) partIEta))
    (partIConstant 1)) (partIConstant p.parentGap)).ceilValue

private noncomputable def partINormalizer (p : PartIRationalParameters) : SetupRoutine :=
  let z := partIAdd (partIMul (partIMul (partIParentPenalty p) partILengthRoutine) (partIConstant p.parentNorm))
    (partIPerturbation p)
  partIPowerCeil (partIAdd (partIConstant 1) (partIMax (partIConstant 0) z))

private noncomputable def partISitePrecisionRatio (p : PartIRationalParameters) : SetupRoutine :=
  partIDiv (partIMul partIEta (partIDriveDenom p)) (partIMul (partIConstant p.sitePrecision) partILengthRoutine)

private noncomputable def partIOutputPrecisionRatio : SetupRoutine :=
  partIDiv partIEta partICoefficientCountRoutine

private def partISetupRationals (p : BinaryPartISetup) : List BinaryRational :=
  [p.oddDrive,p.evenDrive,p.mediatorDrive,p.parentPenalty,p.normalizer]

abbrev RawPartISetupLetter := Option RationalWordLetter ⊕ (Unit ⊕ Unit)

def rawPartISetupWord (p : BinaryPartISetup) : List RawPartISetupLetter :=
  (encodedRows binaryRationalWord (partISetupRationals p)).map Sum.inl++
    ((unaryRationalWord p.sitePrecision).map Sum.inl++(unaryRationalWord p.outputPrecision).map Sum.inr).map Sum.inr

private noncomputable def partISetupRoutineRows (p : PartIRationalParameters) : List SetupRoutine :=
  [partIOddDrive p,partIEvenDrive p,partIMediatorDrive p,partIParentPenalty p,partINormalizer p]

private noncomputable def partIRoutineRows_polytime (rows : List SetupRoutine) :
    TM2ComputableInPolyTime rawPartISetupInputTape (encodedRows binaryRationalWord) (fun p => rows.map (fun r => r.value p)) := by
  induction rows with
  | nil =>
    let F := wordFilterMap_polytime (fun _ : RawPartISetupInputLetter => (none : Option (Option RationalWordLetter))) none
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    simpa only [encodedRows,List.map_nil,List.flatMap_nil,List.filterMap_none] using F.outputsFun (rawPartISetupInputTape p)
  | cons r rs ih =>
    let F := machineMapOutputLetters_polytime r.machine some (.inr false) none
    let J := wordAppendOne_polytime (none : Option RationalWordLetter)
    let A : TM2ComputableInPolyTime (fun q => (binaryRationalWord q).map some) id
        (fun q => (binaryRationalWord q).map some++[none]) :=
      {toTM2ComputableAux:=J.toTM2ComputableAux,time:=J.time,
        outputsFun:=fun q => J.outputsFun ((binaryRationalWord q).map some)}
    let B := machineComposition_polytime F A none
    let G := machineCollect_polytime B ih setupBlank none
    refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
    intro p
    simpa only [Function.comp_def,id,List.map_cons,encodedRows,List.flatMap_cons,List.append_assoc] using G.outputsFun p

private theorem partISetupRoutineRows_exact (p : PartIRationalParameters) (q : RawPartISetupInput) :
    (partISetupRoutineRows p).map (fun r => r.value q)=partISetupRationals (binaryPartISetup p q.length q.gap).1 := by
  simp only [partISetupRoutineRows,List.map_cons,List.map_nil,partISetupRationals,partIOddDrive,partIEvenDrive,partIEta,
    partIMediatorDrive,partIDriveDenom,partIPerturbation,partIParentPenalty,partINormalizer,partIAdd,partIMul,partIDiv,
    partIConstant,partIPow_value,partIFloorDyadic_value,partIPowerCeil_value,partIMax_value,runMaxPartI,runPowPartI,RationalTapeArithmetic.add_value,
    RationalTapeArithmetic.mul_value,RationalTapeArithmetic.div_value,RationalTapeArithmetic.ceil_value,
    RationalTapeArithmetic.constant_value,partILengthRoutine,partIBondCountRoutine,partIEncodeCount,
    partIGapRoutine,RationalTapeArithmetic.ofFilter,binaryPartISetup,binaryPathSiteScales,binaryPathSmallDriveExpression,
    binaryPathMediatorDrive,binaryPathMediatorDriveExpression,binaryPathPerturbationExpression,binaryPathParentPenaltyExpression,
    binaryPathNormalizer,binaryPathNormalizerExpression,BinaryRationalExpression.runFloorDyadic,
    BinaryRationalExpression.runCeil,BinaryRationalExpression.run,BinaryRationalExpression.inputConstant,
    BinaryRationalExpression.add,BinaryRationalExpression.mul,BinaryRationalExpression.div,BinaryRationalFoldOp.applyBinary]

/-- Every length, drive, precision, penalty and normalizer in the binary
Part I setup is produced from the unprocessed length and gap tape. -/
noncomputable def rawPartISetup_polytime (p : PartIRationalParameters) :
    TM2ComputableInPolyTime rawPartISetupInputTape rawPartISetupWord (fun q => (binaryPartISetup p q.length q.gap).1) := by
  let L := partIRoutineRows_polytime (partISetupRoutineRows p)
  let R := machineEncodedFanout_polytime (partISitePrecisionRatio p).sufficientBits
    partIOutputPrecisionRatio.sufficientBits setupBlank () ()
  let F := machineEncodedFanout_polytime L R setupBlank none (.inl ())
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro q
  have hs : binarySufficientDyadicBits 0 ((partISitePrecisionRatio p).value q)=(binaryPartISetup p q.length q.gap).1.sitePrecision := by
    simp only [partISitePrecisionRatio,partIDriveDenom,partIOddDrive,partIEvenDrive,partIEta,partIAdd,partIMul,partIDiv,
      partIConstant,partIPow_value,partIFloorDyadic_value,RationalTapeArithmetic.mul_value,RationalTapeArithmetic.div_value,
      RationalTapeArithmetic.constant_value,partILengthRoutine,partIEncodeCount,partIGapRoutine,RationalTapeArithmetic.ofFilter,
      binaryPartISetup,binaryPathSiteScales,binaryPathSmallDriveExpression,binaryPathSitePrecision,binaryPathSitePrecisionExpression,
      BinaryRationalExpression.runSufficientBits,BinaryRationalExpression.runFloorDyadic,BinaryRationalExpression.run,
      BinaryRationalExpression.inputConstant,BinaryRationalExpression.mul,BinaryRationalExpression.div,BinaryRationalFoldOp.applyBinary]
  have hr : binarySufficientDyadicBits 0 (partIOutputPrecisionRatio.value q)=(binaryPartISetup p q.length q.gap).1.outputPrecision := by
    simp only [partIOutputPrecisionRatio,partIEta,partIDiv,partIConstant,RationalTapeArithmetic.div_value,
      RationalTapeArithmetic.constant_value,partICoefficientCountRoutine,partIEncodeCount,partIGapRoutine,
      RationalTapeArithmetic.ofFilter,binaryPartISetup,BinaryRationalExpression.runSufficientBits,BinaryRationalExpression.run,
      BinaryRationalExpression.inputConstant,BinaryRationalExpression.div,BinaryRationalFoldOp.applyBinary]
    rfl
  simpa only [partISetupRoutineRows_exact,hs,hr,rawPartISetupWord,unaryRationalWord] using F.outputsFun q

private noncomputable def occupationWeightRoutine (t : SetupRoutine) (k : Fin 64) : SetupRoutine :=
  partIDiv (partIPow (partIPow t 2) k.val) (partIConstant (auxSiteProductRat k))

private theorem occupationWeightRoutine_exact (t : SetupRoutine) (k : Fin 64) (q : RawPartISetupInput) :
    (occupationWeightRoutine t k).value q=(binaryOccupationWeights (t.value q)).1 k := by
  have hp : (partIPow (partIPow t 2) k.val).value q=(((word (t.value q)).pow 2).pow k.val).run.1 := by
    rw [partIPow_value,partIPow_value,← runPowPartI]
  simp only [occupationWeightRoutine,partIDiv,RationalTapeArithmetic.div_value,hp,
    partIConstant,RationalTapeArithmetic.constant_value,binaryOccupationWeights,eagerFiniteVector_eq,
    binaryOccupationWeightExpression,BinaryRationalExpression.div,BinaryRationalExpression.mul,
    BinaryRationalExpression.run,BinaryRationalExpression.inputConstant,BinaryRationalFoldOp.applyBinary]

/-- Emit the two occupation-weight vectors used in all Part I site
tables from the same setup input that supplies their odd and even drives. -/
noncomputable def partIOccupationWeights_polytime (params : PartIRationalParameters) :
    TM2ComputableInPolyTime rawPartISetupInputTape (encodedRows binaryRationalWord) (fun q =>
      let S := (binaryPartISetup params q.length q.gap).1
      List.ofFn (binaryOccupationWeights S.oddDrive).1 ++ List.ofFn (binaryOccupationWeights S.evenDrive).1) := by
  let L : List SetupRoutine := List.ofFn (occupationWeightRoutine (partIOddDrive params))
  let R : List SetupRoutine := List.ofFn (occupationWeightRoutine (partIEvenDrive params))
  let F := partIRoutineRows_polytime (L++R)
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have he := partISetupRoutineRows_exact params p
  simp only [partISetupRoutineRows,partISetupRationals,List.map_cons,List.map_nil,List.cons.injEq] at he
  simpa only [L,R,List.map_append,List.map_ofFn,Function.comp_def,occupationWeightRoutine_exact,he.1,he.2.1]
    using F.outputsFun p

/-- Read the odd or even occupation weight generated by the Part I setup program. -/
noncomputable def partISetupWeight (params : PartIRationalParameters) (odd : Bool) (k : Fin 64) :
    RationalTapeArithmetic rawPartISetupInputTape :=
  occupationWeightRoutine (if odd then partIOddDrive params else partIEvenDrive params) k

theorem partISetupWeight_exact (params : PartIRationalParameters) (odd : Bool) (k : Fin 64)
    (q : RawPartISetupInput) :
    (partISetupWeight params odd k).value q =
      let S := (binaryPartISetup params q.length q.gap).1
      (binaryOccupationWeights (if odd then S.oddDrive else S.evenDrive)).1 k := by
  have he := partISetupRoutineRows_exact params q
  simp only [partISetupRoutineRows,partISetupRationals,List.map_cons,List.map_nil,List.cons.injEq] at he
  cases odd <;> simp only [partISetupWeight, Bool.false_eq_true, ite_false, ite_true,
    occupationWeightRoutine_exact, he.1, he.2.1]

theorem partISetupWeight_rat (params : PartIRationalParameters) (odd : Bool) (k : Fin 64)
    (q : RawPartISetupInput) :
    ((partISetupWeight params odd k).value q).value =
      let S := (binaryPartISetup params q.length q.gap).1
      auxSiteOccupationWeightRat (if odd then S.oddDrive.value else S.evenDrive.value) k := by
  let t := if odd then partIOddDrive params else partIEvenDrive params
  obtain ⟨w, hw⟩ := finiteRatEntryBits (fun _ : Unit => (t.value q).value)
  obtain ⟨c, hc⟩ := binaryOccupationWeights_spec
  have he := ((hc w (t.value q) (t.canonical q) (hw ())).1 k).2.1
  rw [← occupationWeightRoutine_exact] at he
  have hd := partISetupRoutineRows_exact params q
  simp only [partISetupRoutineRows,partISetupRationals,List.map_cons,List.map_nil,List.cons.injEq] at hd
  cases odd <;>
    simpa only [partISetupWeight,t,Bool.false_eq_true,ite_true,ite_false,hd.1,hd.2.1] using he

/-- Supply the mediator drive without retaining the other setup entries. -/
noncomputable def partISetupMediatorDrive (params : PartIRationalParameters) :
    RationalTapeArithmetic rawPartISetupInputTape :=
  partIMediatorDrive params

theorem partISetupMediatorDrive_exact (params : PartIRationalParameters) (q : RawPartISetupInput) :
    (partISetupMediatorDrive params).value q = (binaryPartISetup params q.length q.gap).1.mediatorDrive := by
  have he := partISetupRoutineRows_exact params q
  simp only [partISetupRoutineRows,partISetupRationals,List.map_cons,List.map_nil,List.cons.injEq] at he
  exact he.2.2.1

/-- The order of the five rational records in the generated Part I header. -/
def partIHeaderOperands (s : BinaryPartISetup) : Fin 5 → BinaryRational :=
  ![s.oddDrive,s.evenDrive,s.mediatorDrive,s.parentPenalty,s.normalizer]

noncomputable def partIHeaderRoutine (p : PartIRationalParameters) (i : Fin 5) :
    RationalTapeArithmetic rawPartISetupInputTape :=
  (![partIOddDrive p,partIEvenDrive p,partIMediatorDrive p,partIParentPenalty p,partINormalizer p] :
    Fin 5 → SetupRoutine) i

theorem partIHeaderRoutine_exact (p : PartIRationalParameters) (q : RawPartISetupInput) (i : Fin 5) :
    (partIHeaderRoutine p i).value q = partIHeaderOperands (binaryPartISetup p q.length q.gap).1 i := by
  have he := partISetupRoutineRows_exact p q
  simp only [partISetupRoutineRows,partISetupRationals,List.map_cons,List.map_nil,List.cons.injEq] at he
  fin_cases i
  · exact he.1
  · exact he.2.1
  · exact he.2.2.1
  · exact he.2.2.2.1
  · exact he.2.2.2.2.1

theorem partIParentPenalty_nat (p : PartIRationalParameters) (q : RawPartISetupInput) :
    ∃ n : ℕ, (binaryPartISetup p q.length q.gap).1.parentPenalty.value = n := by
  have h := partIHeaderRoutine_exact p q (3 : Fin 5)
  let r := partIDiv (partIAdd (partIAdd (partIMul (partIConstant 2) (partIPerturbation p))
    (partIDiv (partIPow (partIPerturbation p) 2) partIEta)) (partIConstant 1)) (partIConstant p.parentGap)
  exact ⟨⌈(r.value q).value⌉₊, (congrArg BinaryRational.value h).symm.trans
    (binaryNatCeilRational_exact _ (r.canonical q)).2⟩

theorem partINormalizer_power (p : PartIRationalParameters) (q : RawPartISetupInput) :
    ∃ k : ℕ, (binaryPartISetup p q.length q.gap).1.normalizer.value = (2 : ℚ)^k := by
  have h := partIHeaderRoutine_exact p q (4 : Fin 5)
  exact ⟨_,(congrArg BinaryRational.value h).symm.trans (binaryTwoPower_exact _)⟩

end QMA1D

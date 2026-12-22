import QMA1D.RawHNNBondGeometryMachine
import QMA1D.TuringMachineSelectRecord
import QMA1D.BinaryHNNCompiler

/-! Attach the generated setup and numerical gate matrix to each geometric
bond record. -/

namespace QMA1D

open Turing

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private abbrev BondHeaderLetter := RawHNNSetupLetter ⊕ RationalWordLetter
private abbrev BondRowLetter (Tag : Type) := Tag ⊕ BondHeaderLetter
private abbrev BondOperandLetter (Tag : Type) := Tag ⊕ (RawHNNSetupLetter ⊕ Option RationalWordLetter)

def hnnPairSetupRecord (p : HNNPairScheduleInput) : BinaryHNNSetup :=
  (binaryHNNSetup (pairClockNumbers p).length (pairClockNumbers p).history).1

private def hnnBondHeaderWord (S : BinaryHNNSetup) (r : BinaryRational) : List BondHeaderLetter :=
  (rawHNNSetupWord S).map Sum.inl++(binaryRationalWord r).map Sum.inr

private def bondTagDelimiter {Tag : Type} (tag : Tag) : Option (Option Tag) × Option (Option Tag) :=
  (some (some tag),some none)

private theorem bondTagDelimiter_exact {Tag : Type} (xs : List Tag) :
    xs.flatMap (fun x => (bondTagDelimiter x).1.toList++(bondTagDelimiter x).2.toList)=
      encodedRows id (xs.map (fun h => [h])) := by
  induction xs with
  | nil => rfl
  | cons h hs ih => exact congrArg (fun ys => some h::none::ys) ih

private noncomputable def bondSingletonRows_polytime {Tag : Type} [Fintype Tag] :
    TM2ComputableInPolyTime (id : List Tag → _) (encodedRows (id : List Tag → _))
      (fun xs => xs.map (fun h => [h])) := by
  let R := wordExpandTwo_polytime (bondTagDelimiter (Tag := Tag)) none
  refine {toTM2ComputableAux:=R.toTM2ComputableAux,time:=R.time,outputsFun:=?_}
  intro xs
  simpa only [bondTagDelimiter_exact,id] using R.outputsFun xs

private structure RawHNNBondOperandInput (Tag : Type) where
  tag : Tag
  setup : BinaryHNNSetup
  factor : BinaryRational

private def rawBondRow {Tag : Type} (p : RawHNNBondOperandInput Tag) : List (BondRowLetter Tag) :=
  framedRow (hnnBondHeaderWord p.setup p.factor) [p.tag]

private def localGateInput {Tag : Type} (gate : Tag → Option CircuitAdjacentGate)
    (p : RawHNNBondOperandInput Tag) : RawHNNGateMatrixInput :=
  ⟨gate p.tag,p.factor⟩

private def keepGateInput {Tag : Type} (gate : Tag → Option CircuitAdjacentGate) :
    BondRowLetter Tag → Option RawHNNGateMatrixLetter
  | .inl t => some (.inl (gate t))
  | .inr (.inr w) => some (.inr w)
  | _ => none

private theorem keepGateInput_exact {Tag : Type} (gate : Tag → Option CircuitAdjacentGate)
    (p : RawHNNBondOperandInput Tag) :
    (rawBondRow p).filterMap (keepGateInput gate)=rawHNNGateMatrixTape (localGateInput gate p) := by
  simp only [rawBondRow,framedRow,List.map_cons,List.map_nil,List.singleton_append,List.map_map,List.map_append,
    List.filterMap_cons,List.filterMap_append,List.filterMap_map,Function.comp_def,keepGateInput,hnnBondHeaderWord,
    List.filterMap_none,List.filterMap_eq_map',List.nil_append,rawHNNGateMatrixTape,localGateInput]

private def keepBondHeader {Tag : Type} : BondRowLetter Tag → Option (BondOperandLetter Tag)
  | .inl tag => some (.inl tag)
  | .inr (.inl w) => some (.inr (.inl w))
  | .inr (.inr _) => none

private def bondHeaderOutput {Tag : Type} (p : RawHNNBondOperandInput Tag) : List (BondOperandLetter Tag) :=
  .inl p.tag::(rawHNNSetupWord p.setup).map (fun x => .inr (.inl x))

private theorem keepBondHeader_exact {Tag : Type} (p : RawHNNBondOperandInput Tag) :
    (rawBondRow p).filterMap keepBondHeader=bondHeaderOutput p := by
  simp only [rawBondRow,framedRow,List.map_cons,List.map_nil,List.singleton_append,List.map_map,List.map_append,
    List.filterMap_cons,List.filterMap_append,List.filterMap_map,Function.comp_def,keepBondHeader,hnnBondHeaderWord,
    List.filterMap_none,List.filterMap_eq_map',List.append_nil,bondHeaderOutput]

private def bondOperandWord {Tag : Type} (gate : Tag → Option CircuitAdjacentGate)
    (p : RawHNNBondOperandInput Tag) : List (BondOperandLetter Tag) :=
  bondHeaderOutput p++(encodedRows binaryRationalWord (rawHNNGateMatrixWords (localGateInput gate p))).map
    (fun x => .inr (.inr x))

private noncomputable def bondOperandRow_polytime {Tag : Type} [Fintype Tag] (blank : Tag)
    (gate : Tag → Option CircuitAdjacentGate) :
    TM2ComputableInPolyTime rawBondRow (bondOperandWord gate) id := by
  let L := wordFilterMap_polytime keepBondHeader (.inl blank)
  let R := wordFilterMap_polytime (keepGateInput gate) (.inl none)
  let A : TM2ComputableInPolyTime rawBondRow id (bondHeaderOutput (Tag := Tag)) := by
    refine {toTM2ComputableAux:=L.toTM2ComputableAux,time:=L.time,outputsFun:=?_}
    intro p
    have h := L.outputsFun (rawBondRow p)
    rw [keepBondHeader_exact] at h
    exact h
  let B : TM2ComputableInPolyTime rawBondRow rawHNNGateMatrixTape (localGateInput gate) := by
    refine {toTM2ComputableAux:=R.toTM2ComputableAux,time:=R.time,outputsFun:=?_}
    intro p
    have h := R.outputsFun (rawBondRow p)
    rw [keepGateInput_exact] at h
    exact h
  let C := machineComposition_polytime B rawHNNGateMatrix_polytime (.inl none)
  let D := machineMapOutputLetters_polytime C (fun w : Option RationalWordLetter => (.inr (.inr w) : BondOperandLetter Tag))
    none (.inl blank)
  let F := machineCollect_polytime A D (.inl blank) (.inl blank)
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  exact F.outputsFun p

private noncomputable def bondOperandsOn {X A Tag : Type} [Fintype A] [Fintype Tag] {enc : X → List A}
    {setup : X → BinaryHNNSetup} {factor : X → BinaryRational} {tags : X → List Tag}
    (a : A) (tag : Tag) (gate : Tag → Option CircuitAdjacentGate)
    (S : TM2ComputableInPolyTime enc rawHNNSetupWord setup)
    (R : TM2ComputableInPolyTime enc binaryRationalWord factor)
    (T : TM2ComputableInPolyTime enc id tags) :
    TM2ComputableInPolyTime enc
      (fun p => encodedRows (bondOperandWord gate) ((tags p).map (fun t => ⟨t,setup p,factor p⟩))) id := by
  let L := machineEncodedFanout_polytime S R a (.inl none) (.inr false)
  let H := machineMapOutputLetters_polytime L
    (Sum.inl : BondHeaderLetter → BondHeaderLetter ⊕ Option Tag) (.inl (.inl none)) (.inr none)
  let B := machineComposition_polytime T bondSingletonRows_polytime tag
  let C := machineMapOutputLetters_polytime B (Sum.inr : Option Tag → BondHeaderLetter ⊕ Option Tag)
    none (.inr none)
  let D := machineCollect_polytime H C a (.inr none)
  let P : TM2ComputableInPolyTime enc rowFrameTaggedEncoding
      (fun p => (hnnBondHeaderWord (setup p) (factor p),(tags p).map (fun t => [t]))) := by
    refine {toTM2ComputableAux:=D.toTM2ComputableAux,time:=D.time,outputsFun:=?_}
    intro p
    exact D.outputsFun p
  let F := machineComposition_polytime P
    (machineRowFrameTagged_polytime (.inl (.inl none) : BondHeaderLetter)) (.inr none)
  let G : TM2ComputableInPolyTime enc (encodedRows rawBondRow)
      (fun p => (tags p).map (fun t => ⟨t,setup p,factor p⟩)) := by
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    simpa only [Function.comp_def,rawBondRow,encodedRows,List.flatMap_map,id] using F.outputsFun p
  let J := machineComposition_polytime G (machineMapRows_polytime (bondOperandRow_polytime tag gate) (.inl tag)) none
  refine {toTM2ComputableAux:=J.toTM2ComputableAux,time:=J.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,List.map_id_fun,id] using J.outputsFun p

def hnnPairBondOperandTape (p : HNNPairScheduleInput) : List (Option (BondOperandLetter HNNPhysicalGateTag)) :=
  encodedRows (bondOperandWord Prod.snd)
    ((hnnPairPositionGateRows p).map (fun t => ⟨t,hnnPairSetupRecord p,gateHeader p⟩))

/-- The original pair-circuit tape generates the normalized setup, geometry
tag and all 32 rational gate words for each physical HNN bond. -/
noncomputable def hnnPairBondOperands_polytime :
    TM2ComputableInPolyTime hnnPairScheduleEncoding hnnPairBondOperandTape id :=
  bondOperandsOn (.inl ()) (.firstPair,none) Prod.snd hnnPairSetup_polytime hnnPairGateFactor_polytime
    hnnPairPositionGateRows_polytime

private def rawHNNInputCircuitCell : Unit ⊕ (Unit ⊕ Option CircuitPairLetter) → Option (Unit ⊕ Option CircuitPairLetter)
  | .inl _ => none
  | .inr a => some a

noncomputable def rawHNNInputCircuit_polytime :
    TM2ComputableInPolyTime rawHNNHardnessTape hnnPairScheduleEncoding RawHNNHardnessInput.circuit := by
  let F := wordFilterMap_polytime rawHNNInputCircuitCell (.inl ())
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  simpa only [rawHNNHardnessTape,List.filterMap_append,List.filterMap_map,Function.comp_def,rawHNNInputCircuitCell,
    List.filterMap_none,List.nil_append,List.filterMap_some] using F.outputsFun (rawHNNHardnessTape p)

def rawHNNBondOperandTape (p : RawHNNHardnessInput) : List (Option (BondOperandLetter HNNBondGeometryTag)) :=
  encodedRows (bondOperandWord HNNBondGeometryTag.gate)
    ((rawHNNBondGeometry p).map (fun t => ⟨t,hnnPairSetupRecord p.circuit,gateHeader p.circuit⟩))

/-- Starting with the original circuit and ancilla count, generate each
local matrix's position, boundary flags, initialization flag, normalized
setup values and dyadic gate entries in a single delimited word. -/
noncomputable def rawHNNBondOperands_polytime :
    TM2ComputableInPolyTime rawHNNHardnessTape rawHNNBondOperandTape id := by
  let S := machineComposition_polytime rawHNNInputCircuit_polytime hnnPairSetup_polytime (.inl ())
  let R := machineComposition_polytime rawHNNInputCircuit_polytime hnnPairGateFactor_polytime (.inl ())
  let z : HNNBondGeometryTag := ⟨.firstPair,none,true,true,false⟩
  let F := bondOperandsOn (.inl ()) z HNNBondGeometryTag.gate S R rawHNNBondGeometry_polytime
  exact F

structure LocalHNNInputs where
  row : RawHNNBondOperandInput HNNBondGeometryTag
  setupCanonical : ∀ q ∈ hnnSetupRationalValues row.setup, q.Canonical
  factorCanonical : row.factor.Canonical

def localHNNTape (p : LocalHNNInputs) : List (BondOperandLetter HNNBondGeometryTag) :=
  bondOperandWord HNNBondGeometryTag.gate p.row

private def localHNNGate (p : LocalHNNInputs) : RawHNNGateMatrixInput :=
  localGateInput HNNBondGeometryTag.gate p.row

private def localHNNRationals (matrix : Bool) (p : LocalHNNInputs) : List BinaryRational :=
  if matrix then rawHNNGateMatrixWords (localHNNGate p) else hnnSetupRationalValues p.row.setup

private def pickLocalHNNRow (matrix : Bool) :
    BondOperandLetter HNNBondGeometryTag → Option (Option RationalWordLetter)
  | .inr (.inl (.inl a)) => if matrix then none else some a
  | .inr (.inr a) => if matrix then some a else none
  | _ => none

private theorem pickLocalHNNRow_exact (matrix : Bool) (p : LocalHNNInputs) :
    (localHNNTape p).filterMap (pickLocalHNNRow matrix)=encodedRows binaryRationalWord (localHNNRationals matrix p) := by
  cases matrix <;> simp only [localHNNTape,bondOperandWord,bondHeaderOutput,localGateInput,localHNNGate,localHNNRationals,
    rawHNNSetupWord,List.map_append,List.map_map,List.cons_append,List.filterMap_cons,List.filterMap_append,List.filterMap_map,
    Function.comp_def,pickLocalHNNRow,List.filterMap_none,List.filterMap_some,List.nil_append,List.append_nil,
    Bool.false_eq_true,ite_true,ite_false,List.filterMap_eq_map']

private noncomputable def localHNNRationals_polytime (matrix : Bool) :
    TM2ComputableInPolyTime localHNNTape (encodedRows binaryRationalWord) (localHNNRationals matrix) := by
  let F := wordFilterMap_polytime (pickLocalHNNRow matrix) none
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have h := F.outputsFun (localHNNTape p)
  rw [pickLocalHNNRow_exact] at h
  exact h

private abbrev LocalHNNRoutine := RationalTapeArithmetic localHNNTape

private noncomputable def localHNNRead (matrix : Bool) (i : ℕ)
    (existsWord : ∀ p : LocalHNNInputs, i < (localHNNRationals matrix p).length) :
    LocalHNNRoutine where
  value := fun p => (localHNNRationals matrix p)[i]'(existsWord p)
  canonical := fun p => by
    have h := List.getElem_mem (existsWord p)
    cases matrix
    · exact p.setupCanonical _ h
    · exact rawHNNGateMatrixWords_canonical _ p.factorCanonical _ h
  machine := by
    let F := machineComposition_polytime (localHNNRationals_polytime matrix)
      (machineSelectRecord_polytime binaryRationalWord i (.inr false)) none
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    have he : (localHNNRationals matrix p)[i]?.map binaryRationalWord =
        some (binaryRationalWord ((localHNNRationals matrix p)[i]'(existsWord p))) := by
      rw [List.getElem?_eq_getElem (existsWord p),Option.map_some]
    simpa only [Function.comp_def,he,Option.getD_some,id] using F.outputsFun p

private noncomputable def localHNNReadSetup (i : Fin 6) : LocalHNNRoutine :=
  localHNNRead false i.val (fun _ => i.isLt)

private theorem localHNNGateInRange (p : LocalHNNInputs) (i j : Fin 4) (b : Bool) :
    hnnGateWordIndex i j b < (localHNNRationals true p).length := by
  have h := rawHNNGateMatrixWords_at (localHNNGate p) i j b
  by_contra! hNot
  rw [List.getElem?_eq_none (by exact hNot)] at h
  contradiction

private noncomputable def localHNNReadGate (i j : Fin 4) (b : Bool) : LocalHNNRoutine :=
  localHNNRead true (hnnGateWordIndex i j b) (fun p => localHNNGateInRange p i j b)

private theorem localHNNReadGate_exact (p : LocalHNNInputs) (i j : Fin 4) (b : Bool) :
    (localHNNReadGate i j b).value p=
      if b then (rawScheduledGateMatrix p.row.factor p.row.tag.gate i j).im else
        (rawScheduledGateMatrix p.row.factor p.row.tag.gate i j).re := by
  have h := rawHNNGateMatrixWords_at (localHNNGate p) i j b
  change (localHNNRationals true p)[hnnGateWordIndex i j b]?=_ at h
  rw [List.getElem?_eq_getElem (localHNNGateInRange p i j b),Option.some.injEq] at h
  exact h

def localHNNBlank : BondOperandLetter HNNBondGeometryTag := .inl ⟨.firstPair,none,false,false,false⟩

private def signedCondition (condition : HNNBondGeometryTag → Bool) (p : LocalHNNInputs) : BinaryRational :=
  binaryEncodeRational (if condition p.row.tag then -1 else 1)

private noncomputable def localHNNCondition (condition : HNNBondGeometryTag → Bool) : LocalHNNRoutine where
  value := signedCondition condition
  canonical := fun _ => binaryEncodeRational_canonical _
  machine := by
    let pick : BondOperandLetter HNNBondGeometryTag → Option RationalWordLetter :=
      fun x => match x with | .inl t => some (.inr (condition t)) | _ => none
    let F := wordFilterMap_polytime pick (.inr false)
    let G := machineComposition_polytime F
      (RationalTapeArithmetic.appendWord (.inr false) [.inl (.inl true),.inl (.inr true)]) (.inr false)
    refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
    intro p
    have he : (localHNNTape p).filterMap pick=[.inr (condition p.row.tag)] := by
      simp only [localHNNTape,bondOperandWord,bondHeaderOutput,List.cons_append,List.filterMap_cons,List.filterMap_append,
        List.filterMap_map,Function.comp_def,pick,List.filterMap_none,List.nil_append,List.filterMap_nil]
    have hv : binaryRationalWord (signedCondition condition p)=
        [.inr (condition p.row.tag),.inl (.inl true),.inl (.inr true)] := by
      cases h : condition p.row.tag <;> simp only [signedCondition,h,Bool.false_eq_true,ite_false,ite_true] <;> rfl
    simpa only [hv,Function.comp_def,he,id,List.singleton_append] using G.outputsFun (localHNNTape p)

private theorem signedCondition_sign (condition : HNNBondGeometryTag → Bool) (p : LocalHNNInputs) :
    ((localHNNCondition condition).value p).isNegative=condition p.row.tag := by
  change (signedCondition condition p).isNegative=_
  cases h : condition p.row.tag <;> simp only [signedCondition,h,Bool.false_eq_true,ite_false,ite_true] <;> rfl

private noncomputable def localHNNChoose (condition : HNNBondGeometryTag → Bool) (a b : LocalHNNRoutine) : LocalHNNRoutine :=
  (localHNNCondition condition).selectNegative localHNNBlank a b

private theorem localHNNChoose_value (condition : HNNBondGeometryTag → Bool) (a b : LocalHNNRoutine) (p : LocalHNNInputs) :
    (localHNNChoose condition a b).value p=if condition p.row.tag then a.value p else b.value p := by
  change (if ((localHNNCondition condition).value p).isNegative then a.value p else b.value p)=_
  rw [signedCondition_sign]

private abbrev LocalHNNGaussian := LocalHNNRoutine × LocalHNNRoutine

private def LocalHNNGaussian.read (G : LocalHNNGaussian) (p : LocalHNNInputs) : BinaryGaussianRat :=
  ⟨G.1.value p,G.2.value p⟩

private noncomputable def localHNNReal (a : LocalHNNRoutine) : LocalHNNGaussian :=
  (a,RationalTapeArithmetic.constant 0)

private noncomputable def localHNNZero : LocalHNNGaussian :=
  localHNNReal (RationalTapeArithmetic.constant 0)

private noncomputable def localHNNProjector (f : HNNBondGeometryTag → Bool) : LocalHNNGaussian :=
  localHNNReal (localHNNChoose f (RationalTapeArithmetic.constant 1) (RationalTapeArithmetic.constant 0))

private noncomputable def localHNNAdd (a b : LocalHNNGaussian) : LocalHNNGaussian :=
  (a.1.add localHNNBlank b.1,a.2.add localHNNBlank b.2)

private noncomputable def localHNNScale (a : LocalHNNRoutine) (b : LocalHNNGaussian) : LocalHNNGaussian :=
  (a.mul localHNNBlank b.1,a.mul localHNNBlank b.2)

private noncomputable def localHNNConj (a : LocalHNNGaussian) : LocalHNNGaussian :=
  (a.1,a.2.neg)

private noncomputable def localHNNNeg (a : LocalHNNGaussian) : LocalHNNGaussian :=
  (a.1.neg,a.2.neg)

private noncomputable def localHNNGuard (f : HNNBondGeometryTag → Bool) (a : LocalHNNGaussian) : LocalHNNGaussian :=
  (localHNNChoose f a.1 localHNNZero.1,localHNNChoose f a.2 localHNNZero.2)

private noncomputable def localHNNGateEntry (i j : Fin 4) : LocalHNNGaussian :=
  (localHNNReadGate i j false,localHNNReadGate i j true)

private theorem localHNNReal_exact (a : LocalHNNRoutine) (p : LocalHNNInputs) :
    ((localHNNReal a).read p).value=gaussianRatScale (a.value p).value 1 := by
  apply QuadraticAlgebra.ext <;>
    simp [localHNNReal,LocalHNNGaussian.read,BinaryGaussianRat.value,gaussianRatScale,binaryEncodeRational_exact,
      QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]

private theorem localHNNScale_one_mul (a : ℚ) (z : GaussianRat) :
    gaussianRatScale a 1*z=gaussianRatScale a z := by
  apply QuadraticAlgebra.ext <;> simp [gaussianRatScale,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]

private theorem localHNNZero_exact (p : LocalHNNInputs) : (localHNNZero.read p).value=0 := by
  simp only [localHNNZero,localHNNReal_exact,RationalTapeArithmetic.constant_value,binaryEncodeRational_exact]
  apply QuadraticAlgebra.ext <;> simp [gaussianRatScale,QuadraticAlgebra.re_zero,QuadraticAlgebra.im_zero]

private theorem localHNNProjector_exact (f : HNNBondGeometryTag → Bool) (p : LocalHNNInputs) :
    ((localHNNProjector f).read p).value=(if f p.row.tag then 1 else 0) := by
  simp only [localHNNProjector,localHNNReal_exact,localHNNChoose_value]
  cases f p.row.tag <;> simp only [Bool.false_eq_true,ite_true,ite_false,
    RationalTapeArithmetic.constant_value,binaryEncodeRational_exact] <;>
      (apply QuadraticAlgebra.ext <;> simp [gaussianRatScale,QuadraticAlgebra.re_zero,QuadraticAlgebra.im_zero])

private theorem localHNNAdd_exact (a b : LocalHNNGaussian) (p : LocalHNNInputs) :
    ((localHNNAdd a b).read p).value=(a.read p).value+(b.read p).value := by
  apply QuadraticAlgebra.ext
  · exact BinaryRational.add_exact _ _ (a.1.canonical p).2.2.1 (b.1.canonical p).2.2.1
  · exact BinaryRational.add_exact _ _ (a.2.canonical p).2.2.1 (b.2.canonical p).2.2.1

private theorem localHNNScale_exact (a : LocalHNNRoutine) (b : LocalHNNGaussian) (p : LocalHNNInputs) :
    ((localHNNScale a b).read p).value=gaussianRatScale (a.value p).value (b.read p).value := by
  apply QuadraticAlgebra.ext
  · exact BinaryRational.multiply_exact _ _ (a.canonical p).2.2.1 (b.1.canonical p).2.2.1
  · exact BinaryRational.multiply_exact _ _ (a.canonical p).2.2.1 (b.2.canonical p).2.2.1

private theorem localHNNConj_exact (a : LocalHNNGaussian) (p : LocalHNNInputs) :
    ((localHNNConj a).read p).value=star (a.read p).value := by
  apply QuadraticAlgebra.ext
  · simp only [LocalHNNGaussian.read,localHNNConj,BinaryGaussianRat.value,QuadraticAlgebra.re_star,zero_mul,add_zero]
  · exact BinaryRational.negate_exact ..

private theorem localHNNNeg_exact (a : LocalHNNGaussian) (p : LocalHNNInputs) :
    ((localHNNNeg a).read p).value=-(a.read p).value := by
  apply QuadraticAlgebra.ext <;> exact BinaryRational.negate_exact ..

private theorem localHNNGuard_exact (f : HNNBondGeometryTag → Bool) (a : LocalHNNGaussian) (p : LocalHNNInputs) :
    ((localHNNGuard f a).read p).value=if f p.row.tag then (a.read p).value else 0 := by
  have he : (localHNNGuard f a).read p=if f p.row.tag then a.read p else localHNNZero.read p := by
    unfold LocalHNNGaussian.read localHNNGuard
    rw [localHNNChoose_value,localHNNChoose_value]
    split <;> simp_all only [ite_true,ite_false]
  rw [he]
  split <;> first | rfl | exact localHNNZero_exact p

private theorem localHNNGateEntry_exact (p : LocalHNNInputs) (i j : Fin 4) :
    (localHNNGateEntry i j).read p=rawScheduledGateMatrix p.row.factor p.row.tag.gate i j := by
  have hr := localHNNReadGate_exact p i j false
  have hi := localHNNReadGate_exact p i j true
  unfold LocalHNNGaussian.read localHNNGateEntry
  change BinaryGaussianRat.mk ((localHNNReadGate i j false).value p) ((localHNNReadGate i j true).value p)=_
  rw [hr,hi]
  rfl

private noncomputable def localHNNTransition (r : HNNRule) (y x : HNNPairBasis) : LocalHNNGaussian :=
  if hnnPairLabel x = r.rewrite.fromPair ∧ hnnPairLabel y = r.rewrite.toPair then
    if r=.gate then localHNNGateEntry (hnnPairGateIndex y) (hnnPairGateIndex x)
    else localHNNProjector (fun _ => decide (hnnPairContent y=hnnPairContent x))
  else localHNNZero

private theorem localHNNTransition_exact (p : LocalHNNInputs) (r : HNNRule) (y x : HNNPairBasis) :
    ((localHNNTransition r y x).read p).value=
      (binaryHNNTransitionExpression (rawScheduledGateMatrix p.row.factor p.row.tag.gate) r y x).value := by
  simp only [localHNNTransition,binaryHNNTransitionExpression]
  split_ifs <;> simp only [localHNNZero_exact,localHNNGateEntry_exact,localHNNProjector_exact,
    BinaryGaussianExpression.word_value,BinaryGaussianExpression.projector,BinaryGaussianExpression.constant_value,
    Bool.false_eq_true,ite_false]

private noncomputable def localHNNRuleTerm (r : HNNRule) (y x : HNNPairBasis) : LocalHNNGaussian :=
  localHNNGuard (fun g => hnnRuleAtPosition r g.position)
    (localHNNNeg (localHNNAdd (localHNNTransition r y x) (localHNNConj (localHNNTransition r x y))))

private noncomputable def localHNNSum (xs : List LocalHNNGaussian) : LocalHNNGaussian :=
  xs.foldr localHNNAdd localHNNZero

private theorem localHNNSum_exact (xs : List LocalHNNGaussian) (p : LocalHNNInputs) :
    ((localHNNSum xs).read p).value=(xs.map (fun x => (x.read p).value)).sum := by
  induction xs with
  | nil => exact localHNNZero_exact p
  | cons x xs ih =>
    simp only [localHNNSum,List.foldr_cons,localHNNAdd_exact,List.map_cons,List.sum_cons]
    rw [show (List.foldr localHNNAdd localHNNZero xs)=localHNNSum xs from rfl,ih]

private noncomputable def localHNNPropagation (y x : HNNPairBasis) : LocalHNNGaussian :=
  let f := localHNNProjector (fun g => decide (y=x) && hnnForwardDiagonalAt g.position (hnnPairLabel y))
  let b := localHNNProjector (fun g => decide (y=x) && hnnBackwardDiagonalAt g.position (hnnPairLabel y))
  localHNNAdd (localHNNAdd f b) (localHNNSum (List.ofFn (fun r => localHNNRuleTerm (hnnRuleByIndex r) y x)))

private noncomputable def localHNNPhysical (y x : HNNPairBasis) : LocalHNNGaussian :=
  let D := localHNNReadSetup 1
  let J := localHNNReadSetup 0
  let L := localHNNProjector (fun g => decide (y=x) && !hnnAllowedPair g.position (hnnPairLabel y))
  localHNNAdd (localHNNScale D L) (localHNNScale J (localHNNPropagation y x))

private theorem localHNNPhysical_exact (p : LocalHNNInputs) (w i : ℕ)
    (hg : p.row.tag.position=hnnBondPosition w i) (y x : HNNPairBasis) :
    ((localHNNPhysical y x).read p).value=
      (binaryHNNPhysicalBondExpression w i p.row.setup.legality p.row.setup.propagation
        (rawScheduledGateMatrix p.row.factor p.row.tag.gate) y x).value := by
  have hD : (localHNNReadSetup 1).value p=p.row.setup.legality := rfl
  have hJ : (localHNNReadSetup 0).value p=p.row.setup.propagation := rfl
  have hRule (r : HNNRule) :
      ((localHNNRuleTerm r y x).read p).value=
        (binaryHNNRuleExpression w i (rawScheduledGateMatrix p.row.factor p.row.tag.gate) r y x).value := by
    simp only [localHNNRuleTerm,localHNNGuard_exact,localHNNNeg_exact,localHNNAdd_exact,localHNNConj_exact,
      localHNNTransition_exact,hg,hnnRule_atPosition,binaryHNNRuleExpression]
    split <;> simp only [BinaryGaussianExpression.neg_value,BinaryGaussianExpression.add_value,
      BinaryGaussianExpression.star_value,BinaryGaussianExpression.projector,BinaryGaussianExpression.constant_value,
      Bool.false_eq_true,ite_false]
  simp only [localHNNPhysical,localHNNPropagation,localHNNScale_exact,localHNNAdd_exact,localHNNProjector_exact,
    localHNNSum_exact,List.map_ofFn,List.sum_ofFn,Function.comp_def,hRule,hg,hD,hJ,binaryHNNPhysicalBondExpression,
    binaryHNNPropagationExpression,BinaryGaussianExpression.add_value,BinaryGaussianExpression.mul_value,
    BinaryGaussianExpression.real_value,BinaryRationalExpression.word_value,BinaryGaussianExpression.sumFin_value,
    BinaryGaussianExpression.projector,BinaryGaussianExpression.constant_value]
  simp only [localHNNScale_one_mul]

private noncomputable def localHNNLeftSite (y x : HNNBasis) : LocalHNNGaussian :=
  let endPenalty := localHNNGuard (fun g => g.first)
    (localHNNScale (localHNNReadSetup 1)
      (localHNNProjector (fun _ => decide (y=x) && !hnnLeftAllowed y.label)))
  let initialPenalty := localHNNGuard (fun g => g.sourceAncilla)
    (localHNNScale (localHNNReadSetup 0)
      (localHNNProjector (fun g => decide (y=x) && (y == (if g.first then .active true else .data true)))))
  localHNNAdd endPenalty initialPenalty

private noncomputable def localHNNRightSite (y x : HNNBasis) : LocalHNNGaussian :=
  let endPenalty := localHNNScale (localHNNReadSetup 1)
    (localHNNProjector (fun _ => decide (y=x) && !hnnRightAllowed y.label))
  localHNNAdd endPenalty (localHNNProjector (fun _ => decide (y=x) && (y == .active false)))

private noncomputable def localHNNGrouped (y x : Fin 64) : LocalHNNGaussian :=
  let ys := (finProdFinEquiv (m := 8) (n := 8)).symm y
  let xs := (finProdFinEquiv (m := 8) (n := 8)).symm x
  let yb := (hnnBasisOfIndex ys.1,hnnBasisOfIndex ys.2)
  let xb := (hnnBasisOfIndex xs.1,hnnBasisOfIndex xs.2)
  let g := localHNNPhysical yb xb
  let l := localHNNGuard (fun _ => decide (ys.2=xs.2)) (localHNNLeftSite yb.1 xb.1)
  let r := localHNNGuard (fun tag => tag.last && decide (ys.1=xs.1)) (localHNNRightSite yb.2 xb.2)
  localHNNScale (localHNNReadSetup 2) (localHNNAdd (localHNNAdd g l) r)

private theorem localHNNLeftSite_exact (p : LocalHNNInputs) (n anc i : ℕ) (y x : HNNBasis)
    (hi : i<n+1) (hf : p.row.tag.first=decide (i=0))
    (ha : p.row.tag.sourceAncilla=decide (i%2=0 ∧ i/2<anc)) :
    ((localHNNLeftSite y x).read p).value=
      (binaryHNNSiteExpression (n+2) anc i p.row.setup.legality p.row.setup.propagation y x).value := by
  have hD : (localHNNReadSetup 1).value p=p.row.setup.legality := rfl
  have hJ : (localHNNReadSetup 0).value p=p.row.setup.propagation := rfl
  have hl : i+1≠n+2 := by omega
  simp only [localHNNLeftSite,localHNNAdd_exact,localHNNGuard_exact,localHNNScale_exact,localHNNProjector_exact,hD,hJ,hf,ha,
    binaryHNNSiteExpression,hl,ite_false,BinaryGaussianExpression.add_value,BinaryGaussianExpression.projector,
    BinaryGaussianExpression.constant_value,Bool.false_eq_true,add_zero]
  have hiFirst : (i == 0)=decide (i=0) := by
    by_cases h : i=0 <;> simp [h]
  simp only [hiFirst,decide_eq_true_eq]
  split_ifs <;> simp only [BinaryGaussianExpression.mul_value,BinaryGaussianExpression.real_value,
    BinaryGaussianExpression.constant_value,BinaryRationalExpression.word_value,localHNNScale_one_mul]

private theorem localHNNRightSite_exact (p : LocalHNNInputs) (n anc : ℕ) (y x : HNNBasis)
    (hn : (n+1)%2=1) :
    ((localHNNRightSite y x).read p).value=
      (binaryHNNSiteExpression (n+2) anc (n+1) p.row.setup.legality p.row.setup.propagation y x).value := by
  have hD : (localHNNReadSetup 1).value p=p.row.setup.legality := rfl
  simp only [localHNNRightSite,localHNNAdd_exact,localHNNScale_exact,localHNNProjector_exact,hD,binaryHNNSiteExpression,
    Nat.succ_ne_zero,ite_false,ite_true,hn,one_ne_zero,false_and,
    BinaryGaussianExpression.add_value,BinaryGaussianExpression.mul_value,BinaryGaussianExpression.real_value,
    BinaryGaussianExpression.projector,BinaryGaussianExpression.constant_value,BinaryRationalExpression.word_value,
    localHNNScale_one_mul,Bool.false_eq_true,zero_add,add_zero]

private theorem localHNNGrouped_exact (p : LocalHNNInputs) (w anc n : ℕ) (e : Fin (n+1)) (y x : Fin 64)
    (hp : p.row.tag.position=hnnBondPosition w e.val)
    (hf : p.row.tag.first=decide (e.val=0))
    (hl : p.row.tag.last=decide (e.val+1=n+1))
    (ha : p.row.tag.sourceAncilla=decide (e.val%2=0 ∧ e.val/2<anc))
    (hn : (n+1)%2=1) :
    ((localHNNGrouped y x).read p).value=
      (binaryHNNGroupedExpression w anc n p.row.setup.legality p.row.setup.propagation p.row.setup.scale
        (rawScheduledGateMatrix p.row.factor p.row.tag.gate) e y x).value := by
  have hS : (localHNNReadSetup 2).value p=p.row.setup.scale := rfl
  simp only [localHNNGrouped,localHNNScale_exact,localHNNAdd_exact,localHNNGuard_exact,localHNNPhysical_exact p w e.val hp,
    localHNNLeftSite_exact p n anc e.val _ _ e.isLt hf ha,localHNNRightSite_exact p n anc _ _ hn,hl,hS,
    binaryHNNGroupedExpression,BinaryGaussianExpression.mul_value,BinaryGaussianExpression.real_value,
    BinaryRationalExpression.word_value,BinaryGaussianExpression.add_value,BinaryGaussianExpression.projector,
    BinaryGaussianExpression.constant_value,Bool.false_eq_true,ite_false]
  have hLast : e.val+1=n+1 ↔ e=Fin.last n := by
    constructor
    · intro h
      apply Fin.ext
      change e.val=n
      omega
    · intro h
      rw [h]
      rfl
  simp only [hLast,Bool.and_eq_true,decide_eq_true_eq,localHNNScale_one_mul]
  split_ifs <;> simp only [BinaryGaussianExpression.constant_value]

def localHNNEntryIndices : List (Fin 64 × Fin 64 × Bool) :=
  (List.ofFn fun y : Fin 64 => (List.ofFn fun x : Fin 64 => [(y,x,false),(y,x,true)]).flatten).flatten

private noncomputable def localHNNEntryRoutine (idx : Fin 64 × Fin 64 × Bool) : LocalHNNRoutine :=
  let v := localHNNGrouped idx.1 idx.2.1
  if idx.2.2 then v.2 else v.1

private noncomputable def localHNNEntryValues (p : LocalHNNInputs) : List BinaryRational :=
  localHNNEntryIndices.map (fun k => (localHNNEntryRoutine k).value p)

private noncomputable def emitHNNLocalEntry_polytime (idx : Fin 64 × Fin 64 × Bool) :
    TM2ComputableInPolyTime localHNNTape (encodedRows binaryRationalWord)
      (fun p => [(localHNNEntryRoutine idx).value p]) := by
  let F := machineMapOutputLetters_polytime (localHNNEntryRoutine idx).machine some (.inr false) none
  let A := wordAppendOne_polytime (none : Option RationalWordLetter)
  let B : TM2ComputableInPolyTime (fun q => (binaryRationalWord q).map some) (encodedRows binaryRationalWord)
      (fun q => [q]) := by
    refine {toTM2ComputableAux:=A.toTM2ComputableAux,time:=A.time,outputsFun:=?_}
    intro q
    simpa only [encodedRows,List.flatMap_cons,List.flatMap_nil,List.append_nil] using A.outputsFun ((binaryRationalWord q).map some)
  let G := machineComposition_polytime F B none
  exact G

private noncomputable def emitHNNLocalEntries_polytime (indices : List (Fin 64 × Fin 64 × Bool)) :
    TM2ComputableInPolyTime localHNNTape (encodedRows binaryRationalWord)
      (fun p => indices.map (fun k => (localHNNEntryRoutine k).value p)) := by
  induction indices with
  | nil =>
    let F := wordFilterMap_polytime (fun _ : BondOperandLetter HNNBondGeometryTag => (none : Option (Option RationalWordLetter))) none
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    simpa only [List.filterMap_none,List.map_nil,encodedRows,List.flatMap_nil] using F.outputsFun (localHNNTape p)
  | cons i is ih =>
    let F := machineCollect_polytime (emitHNNLocalEntry_polytime i) ih localHNNBlank none
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    simpa only [encodedRows,List.map_cons,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc] using F.outputsFun p

private noncomputable def rawHNNLocalEntries_polytime :
    TM2ComputableInPolyTime localHNNTape (encodedRows binaryRationalWord) localHNNEntryValues :=
  emitHNNLocalEntries_polytime localHNNEntryIndices

section
attribute [local irreducible] binaryHNNSetup

private theorem allHNNSetupFieldsCanonical (L N : ℕ) (x : BinaryRational)
    (h : x ∈ hnnSetupRationalValues (binaryHNNSetup L N).1) : x.Canonical := by
  obtain ⟨hJ,hD,hS,_,ha,hb,hg,_⟩ := binaryHNNSetup_spec L N
  simp only [hnnSetupRationalValues,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact hJ.1
  · exact hD.1
  · exact hS.1
  · exact ha.1
  · exact hb.1
  · exact hg.1

end

private def rawLocalHNNRow (p : RawHNNHardnessInput) (tag : HNNBondGeometryTag) : LocalHNNInputs where
  row := ⟨tag,hnnPairSetupRecord p.circuit,gateHeader p.circuit⟩
  setupCanonical := allHNNSetupFieldsCanonical (pairClockNumbers p.circuit).length (pairClockNumbers p.circuit).history
  factorCanonical := gateHeader_canonical p.circuit

def rawLocalHNNRows (p : RawHNNHardnessInput) : List LocalHNNInputs :=
  (rawHNNBondGeometry p).map (rawLocalHNNRow p)

noncomputable def rawLocalHNNRows_polytime :
    TM2ComputableInPolyTime rawHNNHardnessTape (encodedRows localHNNTape) rawLocalHNNRows := by
  let F := rawHNNBondOperands_polytime
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  simpa only [rawHNNBondOperandTape,rawLocalHNNRows,rawLocalHNNRow,localHNNTape,encodedRows,List.flatMap_map,id]
    using F.outputsFun p

noncomputable def rawHNNGroupedEntryWords (p : RawHNNHardnessInput) : List (List BinaryRational) :=
  (rawLocalHNNRows p).map localHNNEntryValues

/-- Generate the full grouped HNN matrices from the original circuit and
ancilla count. Every bond record contains all 64 by 64 Gaussian entries. -/
noncomputable def rawHNNGroupedEntries_polytime :
    TM2ComputableInPolyTime rawHNNHardnessTape (encodedRows (encodedRows binaryRationalWord)) rawHNNGroupedEntryWords :=
  machineComposition_polytime rawLocalHNNRows_polytime
    (machineMapRows_polytime rawHNNLocalEntries_polytime localHNNBlank) none

def rawHNNPhysicalLength (p : RawHNNHardnessInput) : ℕ :=
  2*p.circuit.width*((routeCircuitWithWork p.circuit.gates).1.length+1)

private theorem rawHNNPhysicalLength_ge (p : RawHNNHardnessInput) : 2≤rawHNNPhysicalLength p := by
  have hw := p.circuit.widthValid
  exact (by omega : 2≤2*p.circuit.width).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

private theorem rawHNNLocalRows_length (p : RawHNNHardnessInput) :
    (rawLocalHNNRows p).length=(rawHNNPhysicalLength p-2)+1 := by
  simp only [rawLocalHNNRows,rawHNNBondGeometry_exact,List.length_map,List.length_range]
  have h := rawHNNPhysicalLength_ge p
  change rawHNNPhysicalLength p-1=_
  omega

def rawLocalHNNAt (p : RawHNNHardnessInput) (e : Fin ((rawHNNPhysicalLength p-2)+1)) : LocalHNNInputs :=
  (rawLocalHNNRows p)[e.val]'((rawHNNLocalRows_length p).symm ▸ e.isLt)

theorem rawLocalHNNAt_exact (p : RawHNNHardnessInput) (e : Fin ((rawHNNPhysicalLength p-2)+1)) :
    rawLocalHNNAt p e=rawLocalHNNRow p
      ⟨hnnBondPosition p.circuit.width e.val,hnnWireGateSlot p.circuit.width (routeCircuitWithWork p.circuit.gates).1 e.val,
        decide (e.val=0),decide (e.val+1=rawHNNPhysicalLength p-1),
        decide (e.val%2=0 ∧ e.val/2<p.ancillas)⟩ := by
  have he := rawHNNBondGeometry_exact p
  have hn := congrArg List.length he
  simp only [List.length_map,List.length_range] at hn
  change (rawHNNBondGeometry p).length=rawHNNPhysicalLength p-1 at hn
  have hL := rawHNNPhysicalLength_ge p
  have hi : e.val<rawHNNPhysicalLength p-1 := by have := e.isLt; omega
  have hb : e.val<((rawHNNBondGeometry p).map (rawLocalHNNRow p)).length := by
    simpa only [List.length_map,hn] using hi
  change ((rawHNNBondGeometry p).map (rawLocalHNNRow p))[e.val]'hb=_
  rw [List.getElem_map]
  apply congrArg (rawLocalHNNRow p)
  have h := congrArg (fun xs : List HNNBondGeometryTag => xs[e.val]?) he
  change (rawHNNBondGeometry p)[e.val]?=_ at h
  rw [List.getElem?_eq_getElem (hn.symm ▸ hi),List.getElem?_map,
    List.getElem?_eq_getElem (by rwa [List.length_range]),List.getElem_range,Option.map_some] at h
  exact Option.some.inj h

noncomputable def rawHNNGroupedMatrix (p : RawHNNHardnessInput) (e : Fin ((rawHNNPhysicalLength p-2)+1)) :
    Matrix (Fin 64) (Fin 64) BinaryGaussianRat :=
  Matrix.of (fun y x => (localHNNGrouped y x).read (rawLocalHNNAt p e))

theorem rawHNNGroupedEntryWords_exact (p : RawHNNHardnessInput) :
    rawHNNGroupedEntryWords p=List.ofFn (fun e : Fin ((rawHNNPhysicalLength p-2)+1) =>
      localHNNEntryIndices.map (fun k =>
        let z := rawHNNGroupedMatrix p e k.1 k.2.1
        if k.2.2 then z.im else z.re)) := by
  apply List.ext_getElem
  · simp only [rawHNNGroupedEntryWords,List.length_map,List.length_ofFn,rawHNNLocalRows_length]
  · intro j hj hk
    simp only [rawHNNGroupedEntryWords,List.getElem_map,List.getElem_ofFn,localHNNEntryValues]
    apply List.map_congr_left
    intro k _
    rcases k with ⟨a,b,c⟩
    cases c <;> rfl

theorem rawHNNGroupedMatrix_value (p : RawHNNHardnessInput) (e : Fin ((rawHNNPhysicalLength p-2)+1)) :
    (rawHNNGroupedMatrix p e).map BinaryGaussianRat.value=
      hnnCompileDyadicBond p.circuit.widthValid p.ancillas (routeCircuitWithWork p.circuit.gates).1 e := by
  let w := p.circuit.width
  let g := (routeCircuitWithWork p.circuit.gates).1
  let L := rawHNNPhysicalLength p
  let C := (hnnCompiledClockTrace w (g.length+1)).length+1
  let Q := pairClockNumbers p.circuit
  let S := (binaryHNNSetup Q.length Q.history).1
  let G := fun j : Fin ((L-2)+1) =>
    rawScheduledGateMatrix (gateHeader p.circuit) (hnnWireGateSlot w g j.val)
  have hL : 2≤L := rawHNNPhysicalLength_ge p
  have hEven : L%2=0 := by
    change (2*w*(g.length+1))%2=0
    rw [mul_assoc]
    simp
  have hOdd : ((L-2)+1)%2=1 := by omega
  have hCount : Q.history=C := (hnnCompiledClockCountWithWork_spec w (g.length+1)).1
  have hLen : Q.length=L := rfl
  have hS : S=(binaryHNNSetup L C).1 := by rw [show S=(binaryHNNSetup Q.length Q.history).1 from rfl,hLen,hCount]
  obtain ⟨hJ,hD,hScale,hPrec,_,_,_,_⟩ := binaryHNNSetup_spec L C
  have hG (j : Fin ((L-2)+1)) : (G j).map BinaryGaussianRat.value=
      hnnDyadicGateSchedule g (hnnCompileGatePrecision L C) (Fin.cast (by omega : L-2+1=L-1) j) := by
    let k : Fin (L-1) := Fin.cast (by omega : L-2+1=L-1) j
    have hg : G j=(binaryHNNGateTable g S.precision).1 k := by
      simp only [G,k,binaryHNNGateTable,eagerFiniteVector_eq,eagerFiniteMatrix_eq,rawScheduledGateMatrix,gateHeader,S,
        Fin.val_cast]
      cases hnnWireGateSlot w g j.val <;> rfl
    rw [hg,← show S.precision=hnnCompileGatePrecision L C from hS.symm ▸ hPrec.1]
    exact binaryHNNGateTable_exact g S.precision k
  ext y x : 1
  change ((localHNNGrouped y x).read (rawLocalHNNAt p e)).value=_
  let q := rawLocalHNNAt p e
  have hgeom := rawLocalHNNAt_exact p e
  have hp : q.row.tag.position=hnnBondPosition w e.val := by rw [show q=rawLocalHNNAt p e from rfl,hgeom]; rfl
  have hf : q.row.tag.first=decide (e.val=0) := by rw [show q=rawLocalHNNAt p e from rfl,hgeom]; rfl
  have hl : q.row.tag.last=decide (e.val+1=(L-2)+1) := by
    rw [show q=rawLocalHNNAt p e from rfl,hgeom]
    change decide (e.val+1=L-1)=_
    have he : L-1=(L-2)+1 := by omega
    simp only [he]
  have ha : q.row.tag.sourceAncilla=decide (e.val%2=0 ∧ e.val/2<p.ancillas) :=
    by rw [show q=rawLocalHNNAt p e from rfl,hgeom]; rfl
  have hsetup : q.row.setup=S := by rw [show q=rawLocalHNNAt p e from rfl,hgeom]; rfl
  have hGate : rawScheduledGateMatrix q.row.factor q.row.tag.gate=G e := by
    rw [show q=rawLocalHNNAt p e from rfl,hgeom]
    rfl
  rw [localHNNGrouped_exact q w p.ancillas (L-2) e y x hp hf hl ha hOdd,hsetup,hGate]
  rw [binaryHNNGroupedExpression_value,hS]
  rw [hScale.2.1,hD.2.1,hJ.2.1]
  change _=(hnnCompileDyadicBond p.circuit.widthValid p.ancillas g e) y x
  have hh := funext hG
  rw [hh]
  rfl

noncomputable def rawHNNInstanceEncoding (p : RawHNNHardnessInput) :
    List (RawHNNSetupLetter ⊕ Option (Option RationalWordLetter)) :=
  (rawHNNSetupWord (hnnPairSetupRecord p.circuit)).map Sum.inl++
    (encodedRows (encodedRows binaryRationalWord) (rawHNNGroupedEntryWords p)).map Sum.inr

/-- Starting with the original arbitrary-wire gate tape and ancilla count,
generate the HNN thresholds and every normalized grouped Hamiltonian entry. -/
noncomputable def rawHNNInstance_polytime :
    TM2ComputableInPolyTime rawHNNHardnessTape rawHNNInstanceEncoding id := by
  let S := machineComposition_polytime rawHNNInputCircuit_polytime hnnPairSetup_polytime (.inl ())
  let F := machineEncodedFanout_polytime S rawHNNGroupedEntries_polytime (.inl ()) (.inl none) none
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  exact F.outputsFun p

theorem rawHNNInstance_thresholds_exact (p : RawHNNHardnessInput) :
    let g := (routeCircuitWithWork p.circuit.gates).1
    let L := rawHNNPhysicalLength p
    let N := (hnnCompiledClockTrace p.circuit.width (g.length+1)).length+1
    let T := hnnCompileRationalThresholds L N
    let S := hnnPairSetupRecord p.circuit
    S.lower.value=T.1 ∧ S.upper.value=T.2 ∧ S.gap.value=T.2-T.1 := by
  intro g L N T S
  let q := pairClockNumbers p.circuit
  have hL : q.length=L := rfl
  have hN : q.history=N := (hnnCompiledClockCountWithWork_spec p.circuit.width (g.length+1)).1
  have he : S=(binaryHNNSetup L N).1 := by
    change (binaryHNNSetup q.length q.history).1=_
    rw [hL,hN]
  rw [he]
  obtain ⟨_,_,_,_,ha,hb,hg,_⟩ := binaryHNNSetup_spec L N
  exact ⟨ha.2.1,hb.2.1,hg.2.1⟩

/-- The selected component of a generated HNN matrix entry. -/
noncomputable def localHNNRationalEntry (i j : Fin 64) (imaginary : Bool) :
    RationalTapeArithmetic localHNNTape :=
  localHNNEntryRoutine (i,j,imaginary)

theorem localHNNRationalEntry_exact (p : RawHNNHardnessInput)
    (e : Fin ((rawHNNPhysicalLength p-2)+1)) (i j : Fin 64) (imaginary : Bool) :
    (localHNNRationalEntry i j imaginary).value (rawLocalHNNAt p e) =
      let z := rawHNNGroupedMatrix p e i j
      if imaginary then z.im else z.re := by
  cases imaginary <;> rfl

def localHNNTag (x : LocalHNNInputs) : HNNBondGeometryTag := x.row.tag

theorem rawLocalHNNTag_exact (p : RawHNNHardnessInput) (e : Fin ((rawHNNPhysicalLength p-2)+1)) :
    localHNNTag (rawLocalHNNAt p e) =
      ⟨hnnBondPosition p.circuit.width e.val,hnnWireGateSlot p.circuit.width (routeCircuitWithWork p.circuit.gates).1 e.val,
        decide (e.val=0),decide (e.val+1=rawHNNPhysicalLength p-1),
        decide (e.val%2=0 ∧ e.val/2<p.ancillas)⟩ := by
  rw [rawLocalHNNAt_exact]
  rfl

/-- Write a Boolean predicate of the geometry tag as a signed unit. -/
noncomputable def localHNNGeometryCondition (condition : HNNBondGeometryTag → Bool) :
    RationalTapeArithmetic localHNNTape :=
  localHNNCondition condition

theorem localHNNGeometryCondition_sign (condition : HNNBondGeometryTag → Bool) (x : LocalHNNInputs) :
    ((localHNNGeometryCondition condition).value x).isNegative = condition (localHNNTag x) :=
  signedCondition_sign condition x

theorem rawLocalHNNRows_exact (p : RawHNNHardnessInput) :
    rawLocalHNNRows p = List.ofFn (rawLocalHNNAt p) := by
  apply List.ext_getElem
  · rw [rawHNNLocalRows_length, List.length_ofFn]
  · intro j hj hk
    simp only [List.getElem_ofFn, rawLocalHNNAt]

end QMA1D

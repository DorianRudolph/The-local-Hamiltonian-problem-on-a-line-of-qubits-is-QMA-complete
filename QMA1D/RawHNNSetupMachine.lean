import QMA1D.BinaryHNNSetup
import QMA1D.RationalTapeArithmetic
import QMA1D.UnaryNumericalMachine
import QMA1D.BinaryDyadicExponentMachine
import QMA1D.BinaryRationalSquareRootMachine

/-! Generate the normalized HNN setup directly from the clock's two counts.
The output contains the propagation and legality weights, normalization,
promise thresholds, gap, and gate precision. -/

namespace QMA1D

open Turing

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure RawHNNClockNumbers where
  length : ℕ
  history : ℕ
  lengthPositive : 0 < length
  historyPositive : 0 < history

abbrev RawHNNClockNumberLetter := Unit ⊕ Unit

def rawHNNClockNumberTape (p : RawHNNClockNumbers) : List RawHNNClockNumberLetter :=
  (unaryRationalWord p.length).map Sum.inl++(unaryRationalWord p.history).map Sum.inr

private def hnnClockNumberBlank : RawHNNClockNumberLetter := .inl ()

private noncomputable def clockNumberRoutine (history : Bool) : RationalTapeArithmetic rawHNNClockNumberTape where
  value := fun p => binaryEncodeRational (if history then (p.history : ℚ) else (p.length : ℚ))
  canonical := fun _ => binaryEncodeRational_canonical _
  machine := by
    let pick : RawHNNClockNumberLetter → Option Unit :=
      Sum.elim (fun a => if history then none else some a) (fun a => if history then some a else none)
    let size (p : RawHNNClockNumbers) := if history then p.history else p.length
    let F := wordFilterMap_polytime pick ()
    let G : TM2ComputableInPolyTime rawHNNClockNumberTape unaryRationalWord size := by
      refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
      intro p
      have h := F.outputsFun (rawHNNClockNumberTape p)
      have he : (rawHNNClockNumberTape p).filterMap pick=unaryRationalWord (size p) := by
        cases history <;> simp only [rawHNNClockNumberTape,pick,size,List.filterMap_append,List.filterMap_map,
          Function.comp_def,Sum.elim_inl,Sum.elim_inr,ite_true,ite_false,Bool.false_eq_true,List.filterMap_some,
          List.filterMap_none,List.nil_append,List.append_nil]
      change TM2OutputsInTime F.tm _ (some (((rawHNNClockNumberTape p).filterMap pick).map _)) _ at h
      rw [he] at h
      exact h
    let H := machineComposition_polytime G unaryCountRational_polytime ()
    refine {toTM2ComputableAux:=H.toTM2ComputableAux,time:=H.time,outputsFun:=?_}
    intro p
    have hc : 0 < size p := by
      cases history
      · exact p.lengthPositive
      · exact p.historyPositive
    have hn := unaryCountRational_encode (size p) hc
    have h := H.outputsFun p
    have he : unaryCountRational (size p)=binaryEncodeRational (if history then p.history else p.length) := by
      rw [hn]
      cases history <;> rfl
    simpa only [Function.comp_def,he] using h

private theorem clockNumberRoutine_value (b : Bool) (p : RawHNNClockNumbers) :
    (clockNumberRoutine b).value p=binaryEncodeRational (if b then p.history else p.length) := rfl

private noncomputable def rawHNNConstant (q : ℚ) : RationalTapeArithmetic rawHNNClockNumberTape :=
  RationalTapeArithmetic.constant q

private noncomputable def rawHNNMul (a b : RationalTapeArithmetic rawHNNClockNumberTape) :
    RationalTapeArithmetic rawHNNClockNumberTape := a.mul hnnClockNumberBlank b

private noncomputable def rawHNNAdd (a b : RationalTapeArithmetic rawHNNClockNumberTape) :
    RationalTapeArithmetic rawHNNClockNumberTape := a.add hnnClockNumberBlank b

private noncomputable def rawHNNSquare (a : RationalTapeArithmetic rawHNNClockNumberTape) :
    RationalTapeArithmetic rawHNNClockNumberTape := rawHNNMul (rawHNNMul (rawHNNConstant 1) a) a

private noncomputable def rawHNNPropagation : RationalTapeArithmetic rawHNNClockNumberTape :=
  let L := clockNumberRoutine false
  let k := rawHNNAdd (rawHNNMul (rawHNNConstant 4) L) (rawHNNConstant 3)
  let r := rawHNNAdd (rawHNNAdd (rawHNNMul k (rawHNNSquare L))
    (rawHNNMul (rawHNNConstant 4) L)) (rawHNNConstant 3)
  rawHNNMul (rawHNNConstant 10000) (rawHNNSquare r)

private noncomputable def rawHNNLegality : RationalTapeArithmetic rawHNNClockNumberTape :=
  let L := clockNumberRoutine false
  let N := clockNumberRoutine true
  let M := rawHNNAdd (rawHNNMul (rawHNNMul (rawHNNConstant 114691) rawHNNPropagation) L) (rawHNNConstant 1)
  rawHNNAdd (rawHNNAdd (rawHNNMul (rawHNNConstant 2) M)
    (rawHNNMul (rawHNNMul (rawHNNConstant 24) (rawHNNSquare M)) N)) (rawHNNConstant 1)

private noncomputable def hnnBondBudgetRoutine : RationalTapeArithmetic rawHNNClockNumberTape :=
  rawHNNMul (rawHNNConstant 4096) (rawHNNAdd (rawHNNAdd (rawHNNMul (rawHNNConstant 5) rawHNNLegality)
    (rawHNNMul (rawHNNConstant 114692) rawHNNPropagation)) (rawHNNConstant 2))

private noncomputable def rawHNNPrecisionRatio : RationalTapeArithmetic rawHNNClockNumberTape :=
  let L := clockNumberRoutine false
  let N := clockNumberRoutine true
  let den := rawHNNMul (rawHNNMul (rawHNNMul (rawHNNMul (rawHNNMul (rawHNNConstant 48) N)
    (rawHNNConstant 114688)) rawHNNPropagation) L) (rawHNNConstant 2)
  (rawHNNConstant 1).div hnnClockNumberBlank den

private theorem hnnBondBudgetRoutine_value (p : RawHNNClockNumbers) :
    let L := binaryEncodeRational (p.length : ℚ)
    let N := binaryEncodeRational (p.history : ℚ)
    let J := (binaryHNNJExpression L).run.1
    let D := (binaryHNNDExpression L N J).run.1
    hnnBondBudgetRoutine.value p=(binaryHNNBExpression D J).run.1 := by
  simp only [hnnBondBudgetRoutine,rawHNNLegality,rawHNNPropagation,rawHNNMul,rawHNNAdd,rawHNNSquare,rawHNNConstant,
    clockNumberRoutine_value,ite_true,ite_false,Bool.false_eq_true,RationalTapeArithmetic.add_value,
    RationalTapeArithmetic.mul_value,RationalTapeArithmetic.constant_value,binaryHNNBExpression,binaryHNNDExpression,
    binaryHNNJExpression,BinaryRationalExpression.pow,BinaryRationalExpression.inputConstant,
    BinaryRationalExpression.mul,BinaryRationalExpression.add,BinaryRationalExpression.run,BinaryRationalFoldOp.applyBinary]

private def rawHNNBudgetExponent (p : RawHNNClockNumbers) : ℕ :=
  let L := binaryEncodeRational (p.length : ℚ)
  let N := binaryEncodeRational (p.history : ℚ)
  let J := (binaryHNNJExpression L).run.1
  let D := (binaryHNNDExpression L N J).run.1
  (binaryCeilDyadicExponent (binaryHNNBExpression D J).run.1).1+1

private noncomputable def rawHNNBudgetExponent_polytime :
    TM2ComputableInPolyTime rawHNNClockNumberTape unaryRationalWord rawHNNBudgetExponent := by
  let r := hnnBondBudgetRoutine
  let A : TM2ComputableInPolyTime rawHNNClockNumberTape (fun q : PositiveRationalTape => binaryRationalWord q.val)
      (fun p => ⟨r.value p,(r.canonical p).2.2.1⟩) :=
    {toTM2ComputableAux:=r.machine.toTM2ComputableAux,time:=r.machine.time,outputsFun:=r.machine.outputsFun}
  let B := machineComposition_polytime A binaryCeilDyadicExponent_polytime (.inr false)
  let U := wordAppendOne_polytime ()
  let D : TM2ComputableInPolyTime (fun n => List.replicate n ()) unaryRationalWord (fun n => n+1) := by
    refine {toTM2ComputableAux:=U.toTM2ComputableAux,time:=U.time,outputsFun:=?_}
    intro n
    simpa only [unaryRationalWord,List.replicate_succ'] using U.outputsFun (List.replicate n ())
  let F := machineComposition_polytime B D ()
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have he : (binaryCeilDyadicExponent (r.value p)).1+1=rawHNNBudgetExponent p := by
    rw [show r.value p=hnnBondBudgetRoutine.value p from rfl,hnnBondBudgetRoutine_value]
    rfl
  simpa only [Function.comp_def,he] using F.outputsFun p

private noncomputable def rawHNNNormalizer : RationalTapeArithmetic rawHNNClockNumberTape where
  value := fun p => binaryTwoPower (rawHNNBudgetExponent p)
  canonical := fun p => binaryTwoPower_canonical _
  machine := machineComposition_polytime rawHNNBudgetExponent_polytime binaryTwoPower_polytime ()

private noncomputable def rawHNNThreshold (upper : Bool) : RationalTapeArithmetic rawHNNClockNumberTape :=
  let N := clockNumberRoutine true
  let η := (rawHNNConstant 1).div hnnClockNumberBlank (rawHNNMul (rawHNNConstant 48) N)
  let a := (rawHNNConstant 1).div hnnClockNumberBlank (rawHNNMul (rawHNNConstant 3) N)
  let b := (rawHNNConstant 5).div hnnClockNumberBlank (rawHNNMul (rawHNNConstant 12) N)
  (if upper then b.sub hnnClockNumberBlank η else rawHNNAdd a η).div hnnClockNumberBlank rawHNNNormalizer

private noncomputable def rawHNNGap : RationalTapeArithmetic rawHNNClockNumberTape :=
  (rawHNNThreshold true).sub hnnClockNumberBlank (rawHNNThreshold false)

abbrev RawHNNSetupLetter := Option RationalWordLetter ⊕ Unit

def hnnSetupRationalValues (S : BinaryHNNSetup) : List BinaryRational :=
  [S.propagation,S.legality,S.scale,S.lower,S.upper,S.gap]

def rawHNNSetupWord (S : BinaryHNNSetup) : List RawHNNSetupLetter :=
  (encodedRows binaryRationalWord (hnnSetupRationalValues S)).map Sum.inl++
    (unaryRationalWord S.precision).map Sum.inr

private noncomputable def hnnSetupRow (r : RationalTapeArithmetic rawHNNClockNumberTape) :
    TM2ComputableInPolyTime rawHNNClockNumberTape (fun xs => xs)
      (fun p => (binaryRationalWord (r.value p)).map
        (fun a => (Sum.inl (some a) : RawHNNSetupLetter))++[.inl none]) := by
  let F := machineMapOutputLetters_polytime r.machine (fun a => (Sum.inl (some a) : RawHNNSetupLetter))
    (.inr false) (.inl none)
  let G : TM2ComputableInPolyTime rawHNNClockNumberTape (fun xs : List RawHNNSetupLetter => xs)
      (fun p => (binaryRationalWord (r.value p)).map (fun a => .inl (some a))) :=
    {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=F.outputsFun}
  let H := machineComposition_polytime G (wordAppendOne_polytime (.inl none : RawHNNSetupLetter)) (.inl none)
  exact H

private noncomputable def hnnSetupRationalRows : List (RationalTapeArithmetic rawHNNClockNumberTape) :=
  [rawHNNPropagation,rawHNNLegality,rawHNNNormalizer.inv,rawHNNThreshold false,rawHNNThreshold true,rawHNNGap]

private noncomputable def hnnSetupRows_polytime (rows : List (RationalTapeArithmetic rawHNNClockNumberTape)) :
    TM2ComputableInPolyTime rawHNNClockNumberTape (fun xs => xs)
      (fun p => (encodedRows binaryRationalWord (rows.map (fun r => r.value p))).map
        (Sum.inl : Option RationalWordLetter → RawHNNSetupLetter)) := by
  induction rows with
  | nil =>
    let F := wordFilterMap_polytime (fun _ : RawHNNClockNumberLetter => (none : Option RawHNNSetupLetter)) (.inl none)
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    simpa only [List.filterMap_none,List.map_nil,encodedRows,List.flatMap_nil] using F.outputsFun (rawHNNClockNumberTape p)
  | cons r rs ih =>
    let F := machineCollect_polytime (hnnSetupRow r) ih hnnClockNumberBlank (.inl none)
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    simpa only [List.map_cons,encodedRows,List.flatMap_cons,List.map_append,List.map_map,Function.comp_def,List.map_nil,
      List.append_assoc] using F.outputsFun p

private theorem hnnSetupRationalRows_exact (p : RawHNNClockNumbers) :
    hnnSetupRationalRows.map (fun r => r.value p)=hnnSetupRationalValues (binaryHNNSetup p.length p.history).1 := by
  simp only [hnnSetupRationalRows,List.map_cons,List.map_nil,hnnSetupRationalValues,binaryHNNSetup,
    rawHNNGap,rawHNNThreshold,rawHNNNormalizer,rawHNNBudgetExponent,rawHNNLegality,rawHNNPropagation,rawHNNMul,
    rawHNNAdd,rawHNNSquare,rawHNNConstant,clockNumberRoutine_value,ite_true,ite_false,Bool.false_eq_true,
    RationalTapeArithmetic.add_value,RationalTapeArithmetic.sub_value,RationalTapeArithmetic.mul_value,
    RationalTapeArithmetic.div_value,RationalTapeArithmetic.inv_value,RationalTapeArithmetic.constant_value,
    binaryHNNBExpression,binaryHNNDExpression,binaryHNNJExpression,binaryHNNThresholdExpression,
    BinaryRationalExpression.pow,BinaryRationalExpression.inputConstant,BinaryRationalExpression.sub,
    BinaryRationalExpression.div,BinaryRationalExpression.mul,BinaryRationalExpression.add,
    BinaryRationalExpression.run,BinaryRationalFoldOp.applyBinary]

private theorem rawHNNPrecisionRatio_exact (p : RawHNNClockNumbers) :
    binarySufficientDyadicBits 0 (rawHNNPrecisionRatio.value p)=(binaryHNNSetup p.length p.history).1.precision := by
  simp only [rawHNNPrecisionRatio,binaryHNNSetup,rawHNNMul,rawHNNPropagation,rawHNNAdd,rawHNNSquare,rawHNNConstant,
    clockNumberRoutine_value,ite_true,ite_false,Bool.false_eq_true,RationalTapeArithmetic.mul_value,
    RationalTapeArithmetic.add_value,RationalTapeArithmetic.div_value,RationalTapeArithmetic.constant_value,
    binaryHNNJExpression,binaryHNNPExpression,BinaryRationalExpression.pow,BinaryRationalExpression.inputConstant,
    BinaryRationalExpression.div,BinaryRationalExpression.mul,BinaryRationalExpression.add,
    BinaryRationalExpression.run,BinaryRationalFoldOp.applyBinary,BinaryRationalExpression.runSufficientBits]

/-- Emit the exact binary setup of the hardness reduction. Every arithmetic
operand is created from the two clock counts or a literal constant. -/
noncomputable def rawHNNSetup_polytime :
    TM2ComputableInPolyTime rawHNNClockNumberTape rawHNNSetupWord
      (fun p => (binaryHNNSetup p.length p.history).1) := by
  let R := hnnSetupRows_polytime hnnSetupRationalRows
  let P := machineMapOutputLetters_polytime rawHNNPrecisionRatio.sufficientBits
    (Sum.inr : Unit → RawHNNSetupLetter) () (.inr ())
  let F := machineCollect_polytime R P hnnClockNumberBlank (.inl none)
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have h := F.outputsFun p
  have he : (encodedRows binaryRationalWord (hnnSetupRationalRows.map (fun r => r.value p))).map Sum.inl++
        (List.replicate (binarySufficientDyadicBits 0 (rawHNNPrecisionRatio.value p)) ()).map Sum.inr=
      rawHNNSetupWord (binaryHNNSetup p.length p.history).1 := by
    rw [rawHNNSetupWord,hnnSetupRationalRows_exact,rawHNNPrecisionRatio_exact]
    rfl
  rw [he] at h
  exact h

def pairClockNumbers (p : HNNPairScheduleInput) : RawHNNClockNumbers := by
  let q := (routeCircuitWithWork p.gates).1
  let r := q.length+1
  refine ⟨2*p.width*r,(hnnCompiledClockCountWithWork p.width r).1,?_ ,?_⟩
  · have := p.widthValid
    exact Nat.mul_pos (by omega) (Nat.succ_pos _)
  · rw [(hnnCompiledClockCountWithWork_spec p.width r).1]
    omega

/-- Starting with the original arbitrary-wire gate tape, route it and
generate the clock counts and all normalized HNN setup parameters. -/
noncomputable def hnnPairSetup_polytime :
    TM2ComputableInPolyTime hnnPairScheduleEncoding rawHNNSetupWord
      (fun p => (binaryHNNSetup (pairClockNumbers p).length (pairClockNumbers p).history).1) := by
  let F := hnnPairClockParameters_polytime
  let A : TM2ComputableInPolyTime hnnPairScheduleEncoding rawHNNClockNumberTape pairClockNumbers := by
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    simpa only [rawHNNClockNumberTape,unaryRationalWord,List.map_replicate,pairClockNumbers] using F.outputsFun p
  let G := machineComposition_polytime A rawHNNSetup_polytime hnnClockNumberBlank
  exact G

private def hnnGateRootInput (precision : ℕ) : DyadicSquareRootTapeInput :=
  ⟨binaryEncodeRational (1/2),precision,(binaryEncodeRational_canonical _).2.2.1⟩

private noncomputable def hnnGateRootFromPrecision_polytime :
    TM2ComputableInPolyTime unaryRationalWord binaryRationalWord
      (fun p => (binaryRationalSqrtDyadic (binaryEncodeRational (1/2)) p).1) := by
  let C := RationalTapeArithmetic.constant (encoding := unaryRationalWord) (1/2)
  let A := machineMapOutputLetters_polytime C.machine
    (Sum.inl : RationalWordLetter → RawDyadicRootLetter) (.inr false) (.inr ())
  let F := wordFilterMap_polytime (fun a : Unit => some (Sum.inr a : RawDyadicRootLetter)) (.inr ())
  let B : TM2ComputableInPolyTime unaryRationalWord (fun xs => xs)
      (fun p => List.replicate p (Sum.inr () : RawDyadicRootLetter)) := by
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    simpa only [unaryRationalWord,List.filterMap_eq_map',List.map_replicate] using F.outputsFun (unaryRationalWord p)
  let G := machineCollect_polytime A B () (.inr ())
  let H : TM2ComputableInPolyTime unaryRationalWord binaryRawDyadicRootTape hnnGateRootInput :=
    {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=G.outputsFun}
  let J := machineComposition_polytime H binaryRawDyadicRoot_polytime (.inr ())
  exact J

private noncomputable def hnnSetupPrecisionView_polytime :
    TM2ComputableInPolyTime rawHNNSetupWord unaryRationalWord BinaryHNNSetup.precision := by
  let F := wordFilterMap_polytime (Sum.elim (fun _ : Option RationalWordLetter => none) some) ()
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have h := F.outputsFun (rawHNNSetupWord p)
  change TM2OutputsInTime F.tm _ (some ((taggedRight (rawHNNSetupWord p)).map _)) _ at h
  have he : taggedRight (rawHNNSetupWord p)=unaryRationalWord p.precision := taggedRight_concat _ _
  rw [he] at h
  exact h

/-- Compute the dyadic gate factor from the actual precision field emitted
by the arbitrary-wire HNN setup machine. -/
noncomputable def hnnPairGateFactor_polytime :
    TM2ComputableInPolyTime hnnPairScheduleEncoding binaryRationalWord
      (fun p =>
        let q := pairClockNumbers p
        (binaryRationalSqrtDyadic (binaryEncodeRational (1/2)) (binaryHNNSetup q.length q.history).1.precision).1) := by
  let F := machineComposition_polytime hnnPairSetup_polytime hnnSetupPrecisionView_polytime (.inl none)
  let G := machineComposition_polytime F hnnGateRootFromPrecision_polytime ()
  exact G

end QMA1D

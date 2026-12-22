import QMA1D.BinaryLongitudinalUpdate
import QMA1D.RationalExpressionProgram

/-! On-tape evaluation of the longitudinal control and scalar correction.
The literal data consist of strengths, base values and calibrated coordinates. -/

namespace QMA1D

open Turing BinaryRationalExpression

private def longitudinalStrengthExpression (radius : BinaryRational) : BinaryRationalExpression :=
  (inputConstant responseTargetRat).div (word radius)

private def longitudinalCorrectionExpression (radius center : BinaryRational) : BinaryRationalExpression :=
  (longitudinalStrengthExpression radius).mul (word center)

private theorem longitudinalTarget_fits (w : ℕ) (hw : 91 ≤ w) :
    (inputConstant responseTargetRat).literalsBounded w := by
  apply inputConstant_bound
  exact ratFitsBits_mono hw
    (by unfold responseTargetRat; rw [one_div]; exact ratFitsBits_inv_total (ratFitsBits_two_pow 90))

structure LongitudinalUpdateMachineInput where
  bonds : ℕ
  calibratedRadius : BinaryRational
  calibratedCenter : BinaryRational
  base : BinaryReferenceProgram bonds
  strength : Fin (bonds+1) → BinaryRational
  width : ℕ
  widthPositive : 91 ≤ width
  radiusFits : calibratedRadius.Canonical ∧ RatFitsBits width calibratedRadius.value
  centerFits : calibratedCenter.Canonical ∧ RatFitsBits width calibratedCenter.value
  strengthsFit : ∀ i, (strength i).Canonical ∧ RatFitsBits width (strength i).value
  fieldsFit : ∀ q a, (base.controls q a).Canonical ∧ RatFitsBits width (base.controls q a).value
  shiftFits : base.shift.Canonical ∧ RatFitsBits width base.shift.value

private theorem updateStrength_fits (p : LongitudinalUpdateMachineInput) :
    (longitudinalStrengthExpression p.calibratedRadius).literalsBounded p.width :=
  ⟨longitudinalTarget_fits p.width p.widthPositive,p.radiusFits⟩

private def longitudinalFieldRecord (p : LongitudinalUpdateMachineInput)
    (q : Fin (referenceChainLength p.bonds)) (a : PauliAxis) : RationalExpressionMachineInput := by
  let t := longitudinalStrengthExpression p.calibratedRadius
  let f := (word (p.base.controls q a)).add (sumFin fun i =>
    binaryReferencePlacement (referenceLongitudinalSite i) .Z (t.mul (word (p.strength i))) q a)
  refine ⟨f,p.width,p.fieldsFit q a,sumFin_bounded _ _ (by have := p.widthPositive; omega) (fun i => ?_)⟩
  unfold binaryReferencePlacement
  split
  · exact ⟨updateStrength_fits p,p.strengthsFit i⟩
  · exact inputConstant_bound 0 _ (ratFitsBits_mono (by have := p.widthPositive; omega)
      (by unfold RatFitsBits; decide : RatFitsBits 1 (0:ℚ)))

private def longitudinalShiftRecord (p : LongitudinalUpdateMachineInput) : RationalExpressionMachineInput := by
  let t := longitudinalCorrectionExpression p.calibratedRadius p.calibratedCenter
  let f := (word p.base.shift).add (sumFin fun i => t.mul (word (p.strength i)))
  exact ⟨f,p.width,p.shiftFits,sumFin_bounded _ _ (by have := p.widthPositive; omega)
    (fun i => ⟨⟨updateStrength_fits p,p.centerFits⟩,p.strengthsFit i⟩)⟩

private def longitudinalIndices (m : ℕ) : List (Fin (referenceChainLength m) × PauliAxis) :=
  (List.ofFn fun q : Fin (referenceChainLength m) => List.ofFn fun a : Fin 3 => (q,responseAxisEquiv.symm a)).flatten

private def longitudinalUpdateRecords (p : LongitudinalUpdateMachineInput) : List RationalExpressionMachineInput :=
  longitudinalShiftRecord p::(longitudinalIndices p.bonds).map (fun i => longitudinalFieldRecord p i.1 i.2)

def longitudinalUpdateEncoding (p : LongitudinalUpdateMachineInput) : List (Option (Option RationalProgramLetter)) :=
  encodedRows rationalExpressionMachineEncoding (longitudinalUpdateRecords p)

def longitudinalUpdateOutput (p : LongitudinalUpdateMachineInput) : List BinaryRational :=
  let T := (binaryLongitudinalStrengthShift p.calibratedRadius p.calibratedCenter).1
  (binaryLongitudinalShiftSum p.strength T.2 p.base.shift).run.1::
    (longitudinalIndices p.bonds).map (fun i =>
      (binaryLongitudinalFieldExpression p.strength T.1 i.1 i.2 (p.base.controls i.1 i.2)).run.1)

private theorem longitudinalPlacement_exact {m : ℕ} (p : LongitudinalUpdateMachineInput)
    (q : Fin (referenceChainLength m)) (a : PauliAxis) (i : Fin (m+1)) (u : BinaryRational) :
    (binaryReferencePlacement (referenceLongitudinalSite i) .Z
      ((longitudinalStrengthExpression p.calibratedRadius).mul (word u)) q a).run.1=
    (binaryReferencePlacement (referenceLongitudinalSite i) .Z
      (binaryLongitudinalValueExpression u (binaryLongitudinalStrengthShift p.calibratedRadius p.calibratedCenter).1.1) q a).run.1 := by
  unfold binaryReferencePlacement
  split <;> rfl

private theorem sumFin_run_congr {n : ℕ} {a b : Fin n → BinaryRationalExpression}
    (h : ∀ i, (a i).run.1=(b i).run.1) : (sumFin a).run.1=(sumFin b).run.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin,List.ofFn_succ,sumList,List.foldr_cons]
    have he := ih (fun i => h i.succ)
    simp only [sumFin,sumList] at he
    simp only [add,run,BinaryRationalFoldOp.applyBinary,h 0,he]

private theorem longitudinalFieldRecord_exact (p : LongitudinalUpdateMachineInput)
    (q : Fin (referenceChainLength p.bonds)) (a : PauliAxis) :
    (longitudinalFieldRecord p q a).expression.run.1=
      (binaryLongitudinalFieldExpression p.strength
        (binaryLongitudinalStrengthShift p.calibratedRadius p.calibratedCenter).1.1 q a (p.base.controls q a)).run.1 := by
  simp only [longitudinalFieldRecord,binaryLongitudinalFieldExpression,add,run,BinaryRationalFoldOp.applyBinary]
  rw [sumFin_run_congr (fun i => longitudinalPlacement_exact p q a i (p.strength i))]

private theorem longitudinalShiftRecord_exact (p : LongitudinalUpdateMachineInput) :
    (longitudinalShiftRecord p).expression.run.1=
      (binaryLongitudinalShiftSum p.strength
        (binaryLongitudinalStrengthShift p.calibratedRadius p.calibratedCenter).1.2 p.base.shift).run.1 := by
  simp only [longitudinalShiftRecord,binaryLongitudinalShiftSum,add,run,BinaryRationalFoldOp.applyBinary]
  have h (u : BinaryRational) :
      ((longitudinalCorrectionExpression p.calibratedRadius p.calibratedCenter).mul (word u)).run.1=
        (binaryLongitudinalValueExpression u (binaryLongitudinalStrengthShift p.calibratedRadius p.calibratedCenter).1.2).run.1 := rfl
  rw [sumFin_run_congr (fun i => h (p.strength i))]

/-- Evaluate every updated field and the scalar shift with one finite machine
for all chain lengths. The tape uses lowered expression records. -/
noncomputable def binaryLongitudinalUpdate_polytime :
    TM2ComputableInPolyTime longitudinalUpdateEncoding (encodedRows binaryRationalWord) longitudinalUpdateOutput := by
  let F := rationalExpressionRunUniformBatch_polytime
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have he : (longitudinalUpdateRecords p).map (fun x => x.expression.run.1)=longitudinalUpdateOutput p := by
    simp only [longitudinalUpdateRecords,longitudinalUpdateOutput,List.map_cons,List.map_map,Function.comp_def,
      longitudinalShiftRecord_exact,longitudinalFieldRecord_exact]
  simpa only [longitudinalUpdateEncoding,he] using F.outputsFun (longitudinalUpdateRecords p)

theorem longitudinalUpdateOutput_exact (precision : ℕ) (p : LongitudinalUpdateMachineInput)
    (hr : p.calibratedRadius=(binaryCoreAxisCoordinates precision).1.radius)
    (hc : p.calibratedCenter=(binaryCoreAxisCoordinates precision).1.center) :
    let P := (binaryReferenceProgramAddLongitudinal precision p.base p.strength).1
    longitudinalUpdateOutput p=P.shift::(longitudinalIndices p.bonds).map (fun i => P.controls i.1 i.2) := by
  intro P
  simp only [longitudinalUpdateOutput,hr,hc,P,binaryReferenceProgramAddLongitudinal,
    eagerFiniteMatrix_apply,Matrix.of_apply,Equiv.symm_apply_apply]

end QMA1D

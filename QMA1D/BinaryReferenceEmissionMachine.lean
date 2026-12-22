import QMA1D.BinaryPartIIEmission
import QMA1D.RationalExpressionProgram

/-! Scale, gauge and round the assembled Part II fields on a tape. -/

namespace QMA1D

open Turing BinaryRationalExpression

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def fieldExpression (unit scale drive control : BinaryRational) (gauge : Bool) : BinaryRationalExpression :=
  let ε := word scale
  let f := .combine .sum (.combine .sum (.word unit) (.combine .product ε (.word drive)))
    (.combine .product (.combine .product ε ε) (.word control))
  if gauge then .negate f else f

private theorem fieldExpression_exact (p : ℕ) (unit scale drive control : BinaryRational) (gauge : Bool) :
    (binaryNearestExpression p (fieldExpression unit scale drive control gauge)).run.1=
      (binaryReferenceOutputField p unit scale drive control gauge).1 := by
  rw [binaryNearestExpression_run]
  cases gauge <;> rfl

private theorem fieldExpression_size (unit scale drive control : BinaryRational) (gauge : Bool) :
    (fieldExpression unit scale drive control gauge).size≤12 := by
  cases gauge <;> simp [fieldExpression,size]

private theorem fieldExpression_lits (unit scale drive control : BinaryRational) (gauge : Bool) (w : ℕ)
    (hu : unit.Canonical ∧ RatFitsBits w unit.value) (hs : scale.Canonical ∧ RatFitsBits w scale.value)
    (hd : drive.Canonical ∧ RatFitsBits w drive.value) (hc : control.Canonical ∧ RatFitsBits w control.value) :
    (fieldExpression unit scale drive control gauge).literalsBounded w := by
  cases gauge <;> exact ⟨⟨hu,hs,hd⟩,⟨hs,hs⟩,hc⟩

structure ReferenceEmissionMachineInput where
  bondCount : ℕ
  fields : BinaryReferenceFieldInputs bondCount
  precision : ℕ
  width : ℕ
  scaleFits : fields.scale.Canonical ∧ RatFitsBits width fields.scale.value
  shiftFits : fields.shift.Canonical ∧ RatFitsBits width fields.shift.value
  unitFits : ∀ q a, (fields.unit q a).Canonical ∧ RatFitsBits width (fields.unit q a).value
  driveFits : ∀ q a, (fields.drive q a).Canonical ∧ RatFitsBits width (fields.drive q a).value
  controlFits : ∀ q a, (fields.control q a).Canonical ∧ RatFitsBits width (fields.control q a).value

private def fieldIndices (m : ℕ) : List (Fin (referenceChainLength m) × PauliAxis) :=
  (List.ofFn fun q : Fin (referenceChainLength m) =>
    List.ofFn fun a : Fin 3 => (q,responseAxisEquiv.symm a)).flatten

private def emissionRecord (p : ReferenceEmissionMachineInput)
    (i : Fin (referenceChainLength p.bondCount) × PauliAxis) : RationalExpressionTapeInput 19 :=
  let ⟨q,a⟩ := i
  let F := p.fields
  let e := fieldExpression (F.unit q a) F.scale (F.drive q a) (F.control q a) (binaryReferenceGauge q a)
  let W := p.width+p.precision+2
  have liftFits {x : BinaryRational} (h : x.Canonical ∧ RatFitsBits p.width x.value) :
      x.Canonical ∧ RatFitsBits W x.value := ⟨h.1,ratFitsBits_mono (by dsimp only [W]; omega) h.2⟩
  have hL : e.literalsBounded W := fieldExpression_lits _ _ _ _ _ _
    (liftFits (p.unitFits q a)) (liftFits p.scaleFits) (liftFits (p.driveFits q a)) (liftFits (p.controlFits q a))
  ⟨binaryNearestExpression p.precision e,W,binaryNearestExpression_lits _ _ _ hL (by dsimp only [W]; omega),
    by rw [binaryNearestExpression_size]; exact Nat.add_le_add_right (fieldExpression_size ..) 8⟩

private def shiftRecord (p : ReferenceEmissionMachineInput) : RationalExpressionTapeInput 19 :=
  let W := p.width+p.precision+2
  let e := word p.fields.shift
  have hL : e.literalsBounded W := ⟨p.shiftFits.1,ratFitsBits_mono (by dsimp only [W]; omega) p.shiftFits.2⟩
  ⟨binaryNearestExpression p.precision e,W,binaryNearestExpression_lits _ _ _ hL (by dsimp only [W]; omega),
    by rw [binaryNearestExpression_size]; change 9≤20; decide⟩

private def referenceEmissionRecords (p : ReferenceEmissionMachineInput) : List (RationalExpressionTapeInput 19) :=
  shiftRecord p::(fieldIndices p.bondCount).map (emissionRecord p)

def referenceEmissionEncoding (p : ReferenceEmissionMachineInput) : List (Option (Option RationalProgramLetter)) :=
  encodedRows rationalExpressionProgramEncoding (referenceEmissionRecords p)

def referenceEmissionOutput (p : ReferenceEmissionMachineInput) : List BinaryRational :=
  let R := binaryReferenceChainEmission p.precision p.fields
  R.2.1::(fieldIndices p.bondCount).map (fun i => R.1 i.1 i.2)

private theorem emissionRecord_exact (p : ReferenceEmissionMachineInput)
    (i : Fin (referenceChainLength p.bondCount) × PauliAxis) :
    (emissionRecord p i).expression.run.1=(binaryReferenceChainEmission p.precision p.fields).1 i.1 i.2 := by
  obtain ⟨q,a⟩ := i
  exact fieldExpression_exact p.precision _ _ _ _ (binaryReferenceGauge q a)

/-- Emit the scalar shift and every rounded field using a single machine for
all sites and axes. The input tape contains the lowered per-entry programs. -/
noncomputable def binaryReferenceChainEmission_polytime :
    TM2ComputableInPolyTime referenceEmissionEncoding (encodedRows binaryRationalWord) referenceEmissionOutput := by
  let G := rationalExpressionProgramBatch_polytime 19
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  have he : (referenceEmissionRecords p).map (fun x => x.expression.run.1)=referenceEmissionOutput p := by
    rw [referenceEmissionRecords,List.map_cons,List.map_map,referenceEmissionOutput]
    have hs : (shiftRecord p).expression.run.1=(binaryReferenceChainEmission p.precision p.fields).2.1 :=
      binaryNearestExpression_run p.precision (word p.fields.shift)
    rw [hs]
    apply congrArg (List.cons _)
    exact List.map_congr_left (fun a _ => emissionRecord_exact p a)
  have h := G.outputsFun (referenceEmissionRecords p)
  rw [he] at h
  exact h

end QMA1D

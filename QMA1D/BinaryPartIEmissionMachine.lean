import QMA1D.BinaryPartIPhysical
import QMA1D.RationalExpressionProgram

/-! Evaluate the Part I coefficient programs and round each entry in the
paper's scalar, bond and site order. -/

namespace QMA1D

open Turing BinaryRationalExpression XYZCoefficientExpressions

private def roundedExpression (p : ℕ) (E : BinaryRationalExpression) : BinaryRationalExpression :=
  let q := .word (binaryTwoPower p)
  .combine .product (.floor (.combine .product E q)) (.reciprocal q)

private theorem roundedExpression_exact (p : ℕ) (E : BinaryRationalExpression) :
    (roundedExpression p E).run.1=(roundEntry p E).1 := by
  simp only [roundedExpression,run,BinaryRationalFoldOp.applyBinary,roundEntry,binaryDyadicRound,
    binaryDyadicRoundInstructions,rationalProgramRunBinary,List.foldl_cons,List.foldl_nil,RationalInstruction.runBinary,
    Matrix.cons_val_zero,Matrix.cons_val_one,Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 2)≠1),Function.update_of_ne (by decide : (1 : Fin 2)≠0)]

private theorem roundedExpression_size (p : ℕ) (E : BinaryRationalExpression) :
    (roundedExpression p E).size=E.size+6 := by
  simp only [roundedExpression,size]

private theorem roundedExpression_lits (p W : ℕ) (E : BinaryRationalExpression)
    (h : E.literalsBounded W) (hp : p+1 ≤ W) : (roundedExpression p E).literalsBounded W := by
  have hP : (binaryTwoPower p).Canonical ∧ RatFitsBits W (binaryTwoPower p).value := by
    refine ⟨binaryTwoPower_canonical p,?_⟩
    rw [binaryTwoPower_exact]
    exact ratFitsBits_mono hp (ratFitsBits_two_pow p)
  exact ⟨⟨h,hP⟩,hP⟩

private def allXYZAxes (k : ℕ) : List (Fin k × PauliAxis) :=
  (List.ofFn fun i : Fin k => List.ofFn fun a : Fin 3 => (i,responseAxisEquiv.symm a)).flatten

private def coefficientList {X : Type} (n : ℕ) (c : X)
    (J : Fin (n-1) → PauliAxis → X) (h : Fin n → PauliAxis → X) : List X :=
  c::((allXYZAxes (n-1)).map (fun i => J i.1 i.2)++(allXYZAxes n).map (fun i => h i.1 i.2))

structure XYZEmissionMachineInput where
  sites : ℕ
  coefficients : XYZCoefficientExpressions sites
  precision : ℕ
  width : ℕ
  literalsFit : coefficients.literalsBounded width

private def emissionRecord (p W : ℕ) (E : BinaryRationalExpression) (h : E.literalsBounded W) :
    RationalExpressionMachineInput :=
  ⟨roundedExpression p E,W+p+1,
    roundedExpression_lits _ _ _ (BinaryRationalExpression.literalsBounded_mono h (by omega)) (by omega)⟩

private def xyzEmissionRecords (p : XYZEmissionMachineInput) : List RationalExpressionMachineInput :=
  let H := p.coefficients
  let R := emissionRecord p.precision p.width
  coefficientList p.sites (R H.scalar p.literalsFit.1)
    (fun e a => R (H.exchange e a) (p.literalsFit.2.1 e a))
    (fun i a => R (H.field i a) (p.literalsFit.2.2 i a))

def xyzEmissionEncoding (p : XYZEmissionMachineInput) : List (Option (Option RationalProgramLetter)) :=
  encodedRows rationalExpressionMachineEncoding (xyzEmissionRecords p)

private theorem allXYZAxes_length (k : ℕ) : (allXYZAxes k).length=k*3 := by
  simp [allXYZAxes,List.length_flatten,List.map_ofFn,List.sum_ofFn]

private theorem xyzEmissionRecords_length (p : XYZEmissionMachineInput) :
    (xyzEmissionRecords p).length=xyzCoefficientCount p.sites := by
  simp only [xyzEmissionRecords,coefficientList,List.length_cons,List.length_append,List.length_map,allXYZAxes_length,
    xyzCoefficientCount]
  omega

private theorem xyzEmissionRecords_size (p : XYZEmissionMachineInput) (S : ℕ)
    (h : p.coefficients.sizeBounded S) (r : RationalExpressionMachineInput) (hr : r∈xyzEmissionRecords p) :
    r.expression.size≤S+6 ∧ r.literalWidth=p.width+p.precision+1 := by
  simp only [xyzEmissionRecords,coefficientList,List.mem_cons,List.mem_append,List.mem_map] at hr
  rcases hr with rfl | ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩
  · exact ⟨(roundedExpression_size ..).trans_le (Nat.add_le_add_right h.1 6),rfl⟩
  · exact ⟨(roundedExpression_size ..).trans_le (Nat.add_le_add_right (h.2.1 i.1 i.2) 6),rfl⟩
  · exact ⟨(roundedExpression_size ..).trans_le (Nat.add_le_add_right (h.2.2 i.1 i.2) 6),rfl⟩

/-- The lowered tape has polynomial length whenever the coefficient sizes
and literal widths do. -/
theorem xyzEmissionEncoding_length_le (p : XYZEmissionMachineInput) (S : ℕ)
    (h : p.coefficients.sizeBounded S) :
    let n := S+6
    let W := n*(p.width+p.precision+2)
    (xyzEmissionEncoding p).length≤xyzCoefficientCount p.sites*(n*(4*n+3)+W+n*(2*W+2)+3) := by
  intro n W
  let L := n*(4*n+3)+W+n*(2*W+2)+3
  have hRow (r : RationalExpressionMachineInput) (hr : r∈xyzEmissionRecords p) :
      (rationalExpressionMachineEncoding r).length+1≤L := by
    obtain ⟨hs,hw⟩ := xyzEmissionRecords_size p S h r hr
    change r.expression.size≤n at hs
    have hg : r.expression.size*(r.literalWidth+1)≤W := by
      rw [hw]
      exact Nat.mul_le_mul_right _ hs
    have ha := Nat.mul_le_mul hs (show 4*r.expression.size+3≤4*n+3 by omega)
    have hb := Nat.mul_le_mul hs (show 2*(r.expression.size*(r.literalWidth+1))+2≤2*W+2 by omega)
    have hc := rationalExpressionMachineEncoding_length_le r
    dsimp only at hc
    dsimp only [L]
    omega
  have hRows (xs : List RationalExpressionMachineInput)
      (hx : ∀ r∈xs, (rationalExpressionMachineEncoding r).length+1≤L) :
      (encodedRows rationalExpressionMachineEncoding xs).length≤xs.length*L := by
    induction xs with
    | nil => simp [encodedRows]
    | cons a xs ih =>
      have ha := hx a (List.mem_cons_self ..)
      have ht := ih (fun r hr => hx r (List.mem_cons_of_mem _ hr))
      simp only [encodedRows,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
        List.length_nil,Nat.succ_mul] at ht ⊢
      omega
  rw [← xyzEmissionRecords_length p]
  exact hRows _ hRow

def binaryXYZCoefficientWords {n : ℕ} (H : BinaryXYZChain n) : List BinaryRational :=
  coefficientList n H.scalar H.exchange H.field

private theorem xyzEmissionRecords_exact (p : XYZEmissionMachineInput) :
    (xyzEmissionRecords p).map (fun r => r.expression.run.1)=
      binaryXYZCoefficientWords (roundChain p.precision p.coefficients).1 := by
  simp only [xyzEmissionRecords,coefficientList,binaryXYZCoefficientWords,roundChain,
    List.map_cons,List.map_append,List.map_map,Function.comp_def,emissionRecord,roundedExpression_exact,
    eagerFiniteMatrix_apply,Matrix.of_apply,Equiv.symm_apply_apply]

/-- A single finite machine evaluates lowered XYZ coefficient programs and
emits the exact dyadic words of the charged rounding routine. -/
noncomputable def binaryXYZEmission_polytime :
    TM2ComputableInPolyTime xyzEmissionEncoding (encodedRows binaryRationalWord)
      (fun p => binaryXYZCoefficientWords (roundChain p.precision p.coefficients).1) := by
  let F := rationalExpressionRunUniformBatch_polytime
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  simpa only [xyzEmissionEncoding,xyzEmissionRecords_exact] using F.outputsFun (xyzEmissionRecords p)

structure PathPhysicalEmissionMachineInput where
  sites : ℕ
  sitesPositive : 1 ≤ sites
  precision : ℕ
  penalty : BinaryRational
  oddDrive : BinaryRational
  evenDrive : BinaryRational
  mediatorDrive : BinaryRational
  mediatorAxis : ℚ
  interaction : Fin (sites-1) → Fin medD → BinaryRational
  width : ℕ
  literalsFit : (binaryPathPhysicalExpressions sitesPositive penalty oddDrive evenDrive
    mediatorDrive mediatorAxis interaction).literalsBounded width

private def pathEmissionInput (p : PathPhysicalEmissionMachineInput) : XYZEmissionMachineInput :=
  ⟨nPath p.sites,binaryPathPhysicalExpressions p.sitesPositive p.penalty p.oddDrive p.evenDrive
    p.mediatorDrive p.mediatorAxis p.interaction,p.precision,p.width,p.literalsFit⟩

def pathPhysicalEmissionEncoding (p : PathPhysicalEmissionMachineInput) : List (Option (Option RationalProgramLetter)) :=
  xyzEmissionEncoding (pathEmissionInput p)

def pathPhysicalEmissionOutput (p : PathPhysicalEmissionMachineInput) : List BinaryRational :=
  binaryXYZCoefficientWords (roundChain (pathEmissionInput p).precision (pathEmissionInput p).coefficients).1

theorem pathPhysicalEmissionOutput_exact (p : PathPhysicalEmissionMachineInput) :
    pathPhysicalEmissionOutput p=binaryXYZCoefficientWords
      (binaryPathPhysical p.sitesPositive p.precision p.penalty p.oddDrive p.evenDrive
        p.mediatorDrive p.mediatorAxis p.interaction).1 := rfl

theorem pathPhysicalEmissionEncoding_length_le (p : PathPhysicalEmissionMachineInput) :
    let n := binaryPathPhysicalExpressionSize p.sites+6
    let W := n*(p.width+p.precision+2)
    (pathPhysicalEmissionEncoding p).length≤xyzCoefficientCount (nPath p.sites)*(n*(4*n+3)+W+n*(2*W+2)+3) :=
  xyzEmissionEncoding_length_le (pathEmissionInput p) _ (binaryPathPhysicalExpressions_size
    p.sitesPositive p.penalty p.oddDrive p.evenDrive p.mediatorDrive p.mediatorAxis p.interaction)

/-- The arithmetic emission stage of Part I, on the per-coefficient
program records prepared from its gadget parameters. -/
noncomputable def binaryPartIPhysicalEmission_polytime :
    TM2ComputableInPolyTime pathPhysicalEmissionEncoding (encodedRows binaryRationalWord) pathPhysicalEmissionOutput :=
  let F := binaryXYZEmission_polytime
  {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=fun p => F.outputsFun (pathEmissionInput p)}

end QMA1D

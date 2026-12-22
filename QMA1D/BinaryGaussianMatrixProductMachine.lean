import QMA1D.BinaryGaussianRationalMatrix
import QMA1D.RationalExpressionProgram
import QMA1D.BinaryRationalFoldMachine

/-! Multiply rational matrices on tape from their dot-product operand records. -/

namespace QMA1D

open Turing Matrix BinaryRationalExpression

set_option maxHeartbeats 1500000

private theorem sumList_run (xs : List BinaryRationalExpression) :
    (sumList xs).run.1=(binaryRationalFold .sum (xs.map (fun x => x.run.1))).1 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (a.run.1.add (sumList xs).run.1).1=
      (a.run.1.add (binaryRationalFold .sum (xs.map (fun x => x.run.1))).1).1
    rw [ih]

private def sumExpressionEncoding {r : ℕ} (p : List (RationalExpressionTapeInput r)) :
    List (Option (Option RationalProgramLetter)) :=
  encodedRows rationalExpressionProgramEncoding p.reverse

private def sumExpressionFoldInput {r : ℕ} (p : List (RationalExpressionTapeInput r)) : RationalFoldMachineInput :=
  ⟨p.reverse.map (fun q => q.expression.run.1),by
    intro x h
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp h
    exact (q.expression.run_exact q.literalWidth q.literalsFit).1⟩

private noncomputable def expressionSum_polytime (r : ℕ) :
    TM2ComputableInPolyTime (sumExpressionEncoding (r := r)) binaryRationalWord
      (fun p => (sumList (p.map RationalExpressionTapeInput.expression)).run.1) := by
  let G := rationalExpressionProgramBatch_polytime r
  let A : TM2ComputableInPolyTime (sumExpressionEncoding (r := r))
      (fun p : RationalFoldMachineInput => encodedRows binaryRationalWord p.operands) (sumExpressionFoldInput (r := r)) := by
    refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
    intro p
    exact G.outputsFun p.reverse
  let B := machineComposition_polytime A (binaryRationalFoldRows_polytime .sum) none
  refine {toTM2ComputableAux:=B.toTM2ComputableAux,time:=B.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,sumExpressionFoldInput,List.map_reverse,List.reverse_reverse,sumList_run,List.map_map]
    using B.outputsFun p

structure GaussianMatrixProductMachineInput where
  rows : ℕ
  shared : ℕ
  cols : ℕ
  left : Matrix (Fin rows) (Fin shared) BinaryGaussianRat
  right : Matrix (Fin shared) (Fin cols) BinaryGaussianRat
  width : ℕ
  leftFits : ∀ i j, (left i j).fits width
  rightFits : ∀ i j, (right i j).fits width

private def realEntryRecords (p : GaussianMatrixProductMachineInput) (i : Fin p.rows) (j : Fin p.cols) :
    List (RationalExpressionTapeInput 7) :=
  List.ofFn fun a : Fin p.shared =>
    ⟨binaryGaussianReMul (p.left i a) (p.right a j),p.width,
      ⟨⟨(p.leftFits i a).1,(p.rightFits a j).1⟩,(p.leftFits i a).2,(p.rightFits a j).2⟩,le_rfl⟩

private def imaginaryEntryRecords (p : GaussianMatrixProductMachineInput) (i : Fin p.rows) (j : Fin p.cols) :
    List (RationalExpressionTapeInput 7) :=
  List.ofFn fun a : Fin p.shared =>
    ⟨binaryGaussianImMul (p.left i a) (p.right a j),p.width,
      ⟨⟨(p.leftFits i a).1,(p.rightFits a j).2⟩,(p.leftFits i a).2,(p.rightFits a j).1⟩,
      by change 7≤8; decide⟩

private def gaussianMatrixOutputIndices (n k : ℕ) : List (Fin n × Fin k) :=
  (List.ofFn fun i : Fin n => List.ofFn fun j : Fin k => (i,j)).flatten

private def gaussianProductRows (p : GaussianMatrixProductMachineInput) :
    List (List (RationalExpressionTapeInput 7)) :=
  (gaussianMatrixOutputIndices p.rows p.cols).flatMap (fun i =>
    [realEntryRecords p i.1 i.2,imaginaryEntryRecords p i.1 i.2])

def gaussianProductEncoding (p : GaussianMatrixProductMachineInput) : List (Option (Option (Option RationalProgramLetter))) :=
  encodedRows sumExpressionEncoding (gaussianProductRows p)

def gaussianProductOutput (p : GaussianMatrixProductMachineInput) : List BinaryRational :=
  let Z := (binaryGaussianRatMatrixMultiply p.left p.right).1
  (gaussianMatrixOutputIndices p.rows p.cols).flatMap (fun i => [(Z i.1 i.2).re,(Z i.1 i.2).im])

/-- Multiply matrices of any dimensions using the same machine, from
the operand records of each dot product. -/
noncomputable def binaryGaussianRatMatrixMultiply_polytime :
    TM2ComputableInPolyTime gaussianProductEncoding (encodedRows binaryRationalWord) gaussianProductOutput := by
  let G := machineMapRows_polytime (expressionSum_polytime 7) none
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  have he : (gaussianProductRows p).map (fun q => (sumList (q.map RationalExpressionTapeInput.expression)).run.1)=
      gaussianProductOutput p := by
    simp only [gaussianProductRows,gaussianProductOutput,List.map_flatMap,List.map_cons,List.map_nil,
      realEntryRecords,imaginaryEntryRecords,List.map_ofFn,Function.comp_def,binaryGaussianRatMatrixMultiply,
      Matrix.of_apply,eagerFiniteMatrix_apply,binaryGaussianRatMatrixEntry,sumFin]
  have h := G.outputsFun (gaussianProductRows p)
  rw [he] at h
  exact h

end QMA1D

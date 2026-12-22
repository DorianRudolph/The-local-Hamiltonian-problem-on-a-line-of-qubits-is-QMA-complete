import QMA1D.BinaryHNNGroupedBond
import QMA1D.RationalExpressionProgram

/-! A finite machine evaluates all the real and imaginary grouped HNN entries. -/

namespace QMA1D

open Turing Matrix BinaryGaussianExpression

structure HNNBondEntriesMachineInput where
  width : ℕ
  ancillas : ℕ
  bondCountPred : ℕ
  legality : BinaryRational
  propagation : BinaryRational
  scale : BinaryRational
  gate : Fin (bondCountPred+1) → Matrix (Fin 4) (Fin 4) BinaryGaussianRat
  literalWidth : ℕ
  widthPositive : 0<literalWidth
  legalityFits : legality.Canonical ∧ RatFitsBits literalWidth legality.value
  propagationFits : propagation.Canonical ∧ RatFitsBits literalWidth propagation.value
  scaleFits : scale.Canonical ∧ RatFitsBits literalWidth scale.value
  gateFits : ∀ e i j, (gate e i j).fits literalWidth

private def hnnBondIndices (n : ℕ) : List (Fin (n+1) × Fin 64 × Fin 64) :=
  (List.ofFn fun e : Fin (n+1) =>
    (List.ofFn fun y : Fin 64 => List.ofFn fun x : Fin 64 => (e,y,x)).flatten).flatten

private def hnnMachineExpression (p : HNNBondEntriesMachineInput) (i : Fin (p.bondCountPred+1) × Fin 64 × Fin 64) :
    BinaryGaussianExpression :=
  binaryHNNGroupedExpression p.width p.ancillas p.bondCountPred p.legality p.propagation p.scale
    (p.gate i.1) i.1 i.2.1 i.2.2

private def hnnMachineRows (p : HNNBondEntriesMachineInput) : List (RationalExpressionTapeInput 507) :=
  (hnnBondIndices p.bondCountPred).flatMap fun i =>
    let E := hnnMachineExpression p i
    have h := binaryHNNGroupedExpression_resources p.width p.ancillas p.bondCountPred p.legality p.propagation
      p.scale p.gate i.1 i.2.1 i.2.2 p.literalWidth p.widthPositive p.legalityFits p.propagationFits
      p.scaleFits (p.gateFits i.1)
    [⟨E.re,p.literalWidth,h.1.1,h.2.1⟩,⟨E.im,p.literalWidth,h.1.2,h.2.2⟩]

def hnnBondEntriesEncoding (p : HNNBondEntriesMachineInput) : List (Option (Option RationalProgramLetter)) :=
  encodedRows rationalExpressionProgramEncoding (hnnMachineRows p)

def hnnBondEntriesOutput (p : HNNBondEntriesMachineInput) : List BinaryRational :=
  (hnnBondIndices p.bondCountPred).flatMap fun i =>
    let z := (hnnMachineExpression p i).run.1
    [z.re,z.im]

/-- Evaluate every grouped-bond coefficient with a single finite machine. The
tape contains expression instructions and literal registers for each entry. -/
noncomputable def hnnBondEntries_polytime :
    TM2ComputableInPolyTime hnnBondEntriesEncoding (encodedRows binaryRationalWord) hnnBondEntriesOutput := by
  let G := rationalExpressionProgramBatch_polytime 507
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  have he : (hnnMachineRows p).map (fun q => q.expression.run.1)=hnnBondEntriesOutput p := by
    simp only [hnnMachineRows,hnnBondEntriesOutput,List.map_flatMap,List.map_cons,List.map_nil,
      BinaryGaussianExpression.run]
  have h := G.outputsFun (hnnMachineRows p)
  rw [he] at h
  exact h

end QMA1D

import QMA1D.UnaryNumericalMachine
import QMA1D.BinarySamplerCountMachine

/-! Form the sampler scale on tape directly from unary precision and coin
counts, and feed the computed coin count into this stage. -/

namespace QMA1D

open Turing

def samplerNormalizationUnaryEncoding (p : ℕ × ℕ) : List (Unit ⊕ Unit) :=
  (unaryRationalWord p.1).map Sum.inl++(unaryRationalWord p.2).map Sum.inr

private def reciprocalPower (n : ℕ) : BinaryRational := (binaryTwoPower n).reciprocal.1

private noncomputable def reciprocalPower_polytime :
    TM2ComputableInPolyTime unaryRationalWord binaryRationalWord reciprocalPower := by
  let G := machineComposition_polytime binaryTwoPower_polytime rationalRegisterReciprocalWord_polytime (.inr false)
  exact G

private def normalizerOperands (p : ℕ × ℕ) : PositiveRationalOperands :=
  ⟨(binaryTwoPower p.1,reciprocalPower p.2),(binaryTwoPower_canonical p.1).2.2.1,
    (BinaryRational.reciprocal_canonical (binaryTwoPower_canonical p.2)).2.2.1⟩

/-- Produce the two powers from their unary exponents and divide using the
verified binary rational machines. -/
noncomputable def binarySamplerNormalizationUnary_polytime :
    TM2ComputableInPolyTime samplerNormalizationUnaryEncoding binaryRationalWord
      (fun p => (binarySamplerNormalization p.1 p.2).1) := by
  let F := binaryTwoPower_polytime
  let G := reciprocalPower_polytime
  let tag (f : RationalWordLetter → RationalOperandLetter) (z : RationalOperandLetter) :
      TM2ComputableInPolyTime binaryRationalWord (fun q => (binaryRationalWord q).map f) id := by
    let B := wordFilterMap_polytime (fun a : RationalWordLetter => some (f a)) z
    refine {toTM2ComputableAux:=B.toTM2ComputableAux,time:=B.time,outputsFun:=?_}
    intro q
    simpa only [id,List.filterMap_eq_map'] using B.outputsFun (binaryRationalWord q)
  let LF := machineComposition_polytime F (tag Sum.inl (.inl (.inr false))) (.inr false)
  let RF := machineComposition_polytime G (tag Sum.inr (.inr (.inr false))) (.inr false)
  let L : TM2ComputableInPolyTime (unaryRationalWord ∘ Prod.fst) (fun q => (binaryRationalWord q).map Sum.inl)
      (fun p : ℕ × ℕ => binaryTwoPower p.1) :=
    {toTM2ComputableAux:=LF.toTM2ComputableAux,time:=LF.time,outputsFun:=fun p => LF.outputsFun p.1}
  let R : TM2ComputableInPolyTime (unaryRationalWord ∘ Prod.snd) (fun q => (binaryRationalWord q).map Sum.inr)
      (fun p : ℕ × ℕ => reciprocalPower p.2) :=
    {toTM2ComputableAux:=RF.toTM2ComputableAux,time:=RF.time,outputsFun:=fun p => RF.outputsFun p.2}
  let A := machineEncodedAppend_polytime L R () () (.inl (.inr false))
  let B : TM2ComputableInPolyTime samplerNormalizationUnaryEncoding
      (fun p : PositiveRationalOperands => rationalOperandWords p.val.1 p.val.2) normalizerOperands :=
    {toTM2ComputableAux:=A.toTM2ComputableAux,time:=A.time,outputsFun:=A.outputsFun}
  let C := machineComposition_polytime B rationalRegisterMultiply_polytime (.inl (.inr false))
  exact C

def samplerScaleEncoding (p : SamplerCoefficientsMachineInput) : List (Option (Option RationalProgramLetter) ⊕ Unit) :=
  (samplerCoefficientEncoding p).map Sum.inl++(unaryRationalWord p.precision).map Sum.inr

private def samplerScaleParameters (p : SamplerCoefficientsMachineInput) : ℕ × ℕ :=
  ((binarySamplerCount (binarySamplerCoefficients p.chain p.precision).1).1,p.precision)

/-- Evaluate the coefficient programs and compute the sampler scale from
their signed integer outputs and the input grid. -/
noncomputable def binarySamplerScale_polytime :
    TM2ComputableInPolyTime samplerScaleEncoding binaryRationalWord
      (fun p => (binarySamplerNormalization (samplerScaleParameters p).1 (samplerScaleParameters p).2).1) := by
  let F := binarySamplerCoinBits_polytime
  let L := wordFilterMap_polytime (fun x : Unit => some (Sum.inl x : Unit ⊕ Unit)) (.inl ())
  let L₀ : TM2ComputableInPolyTime unaryRationalWord (fun k => (unaryRationalWord k).map Sum.inl) id := by
    refine {toTM2ComputableAux:=L.toTM2ComputableAux,time:=L.time,outputsFun:=?_}
    intro k
    simpa only [List.filterMap_eq_map',id] using L.outputsFun (unaryRationalWord k)
  let L' := machineComposition_polytime F L₀ ()
  let R := wordFilterMap_polytime (fun x : Unit => some (Sum.inr x : Unit ⊕ Unit)) (.inr ())
  let R' : TM2ComputableInPolyTime (fun p : SamplerCoefficientsMachineInput => unaryRationalWord p.precision)
      (fun n => (unaryRationalWord n).map Sum.inr) (fun p => p.precision) := by
    refine {toTM2ComputableAux:=R.toTM2ComputableAux,time:=R.time,outputsFun:=?_}
    intro p
    simpa only [List.filterMap_eq_map'] using R.outputsFun (unaryRationalWord p.precision)
  let A := machineEncodedAppend_polytime L' R' none () (.inl ())
  let B : TM2ComputableInPolyTime samplerScaleEncoding samplerNormalizationUnaryEncoding samplerScaleParameters :=
    {toTM2ComputableAux:=A.toTM2ComputableAux,time:=A.time,outputsFun:=A.outputsFun}
  let C := machineComposition_polytime B binarySamplerNormalizationUnary_polytime (.inl ())
  exact C

end QMA1D

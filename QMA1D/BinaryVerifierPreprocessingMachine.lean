import QMA1D.BinaryVerifierInputRounding
import QMA1D.RationalExpressionProgram

/-! Initial grid and threshold computation for the coherent verifier. -/

namespace QMA1D

open Turing BinaryRationalExpression

set_option maxHeartbeats 1500000

structure VerifierArithmeticMachineInput where
  sites : ℕ
  lower : BinaryRational
  upper : BinaryRational
  width : ℕ
  lowerFits : lower.Canonical ∧ RatFitsBits width lower.value
  upperFits : upper.Canonical ∧ RatFitsBits width upper.value

private def verifierArithmeticWidth (p : VerifierArithmeticMachineInput) : ℕ := p.width+p.sites+5

private theorem arithmeticLift (p : VerifierArithmeticMachineInput) {x : BinaryRational}
    (h : x.Canonical ∧ RatFitsBits p.width x.value) :
    x.Canonical ∧ RatFitsBits (verifierArithmeticWidth p) x.value :=
  ⟨h.1,ratFitsBits_mono (by unfold verifierArithmeticWidth; omega) h.2⟩

private def precisionRecord (p : VerifierArithmeticMachineInput) : RationalExpressionTapeInput 8 :=
  let n := binaryEncodeRational (p.sites+1 : ℚ)
  let W := verifierArithmeticWidth p
  let E := binaryVerifierPrecisionExpression p.lower p.upper n
  have hn : n.Canonical ∧ RatFitsBits W n.value := by
    refine ⟨binaryEncodeRational_canonical _,?_⟩
    rw [show n.value=(p.sites+1 : ℚ) from binaryEncodeRational_exact _]
    have h := ratFitsBits_natCast (p.sites+1) ((show p.sites+1≤W by dsimp only [W,verifierArithmeticWidth]; omega).trans_lt
      Nat.lt_two_pow_self) (by dsimp only [W,verifierArithmeticWidth]; omega)
    exact_mod_cast h
  have hc : (inputConstant 24).literalsBounded W :=
    inputConstant_bound 24 W (ratFitsBits_mono (by dsimp only [W,verifierArithmeticWidth]; omega : 5≤W)
      (by norm_num [RatFitsBits]))
  ⟨E,W,⟨⟨arithmeticLift p p.upperFits,arithmeticLift p p.lowerFits⟩,hc,hn⟩,le_rfl⟩

private def denominatorTick : RationalWordLetter → Option Unit
  | .inl (.inr _) => some ()
  | _ => none

private theorem denominatorTick_exact (q : BinaryRational) :
    (binaryRationalWord q).filterMap denominatorTick=List.replicate (binarySufficientDyadicBits 0 q) () := by
  have hl (bs : List Bool) :
      (bs.map (fun b => .inl (.inl b))).filterMap denominatorTick=[] := by
    induction bs with
    | nil => rfl
    | cons b bs ih => simpa only [List.map_cons,List.filterMap_cons,denominatorTick] using ih
  have hr (bs : List Bool) :
      (bs.map (fun b => .inl (.inr b))).filterMap denominatorTick=List.replicate bs.length () := by
    induction bs with
    | nil => rfl
    | cons b bs ih => simp only [List.map_cons,List.filterMap_cons,denominatorTick,ih,
        List.length_cons,List.replicate_succ]
  simp only [binaryRationalWord,List.filterMap_cons,List.filterMap_append,denominatorTick,Function.comp_def,hl,hr,List.nil_append,
    binarySufficientDyadicBits,zero_add]

private noncomputable def denominatorLength_polytime :
    TM2ComputableInPolyTime binaryRationalWord (fun n => List.replicate n ()) (binarySufficientDyadicBits 0) := by
  let G := wordFilterMap_polytime denominatorTick ()
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro q
  simpa only [denominatorTick_exact,id] using G.outputsFun (binaryRationalWord q)

def verifierGridEncoding (p : VerifierArithmeticMachineInput) : List (Option RationalProgramLetter) :=
  rationalExpressionProgramEncoding (precisionRecord p)

def verifierGridOutput (p : VerifierArithmeticMachineInput) : ℕ :=
  (binaryVerifierPrecisionExpression p.lower p.upper (binaryEncodeRational (p.sites+1 : ℚ))).runSufficientBits.1

/-- Compute the input rounding grid and return its exponent in unary. -/
noncomputable def binaryVerifierGrid_polytime :
    TM2ComputableInPolyTime verifierGridEncoding (fun n => List.replicate n ()) verifierGridOutput := by
  let G := machineComposition_polytime (rationalExpressionProgram_polytime 8) denominatorLength_polytime (.inr false)
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  exact G.outputsFun (precisionRecord p)

private def thresholdRecord (p : VerifierArithmeticMachineInput) (upper : Bool) : RationalExpressionTapeInput 9 :=
  let W := verifierArithmeticWidth p
  let E := binaryVerifierInputThresholdExpression p.lower p.upper upper
  have h₈ := inputConstant_bound 8 W (ratFitsBits_mono (by dsimp only [W,verifierArithmeticWidth]; omega : 4≤W)
    (by norm_num [RatFitsBits]))
  have hA := arithmeticLift p p.lowerFits
  have hB := arithmeticLift p p.upperFits
  have hL : E.literalsBounded W := by
    cases upper
    · exact ⟨hA,⟨hB,hA⟩,h₈⟩
    · exact ⟨hB,⟨hB,hA⟩,h₈⟩
  have hS : E.size≤10 := by
    cases upper <;> simp [E,binaryVerifierInputThresholdExpression,sub,size]
  ⟨E,W,hL,hS⟩

def verifierThresholdEncoding (p : VerifierArithmeticMachineInput) : List (Option (Option RationalProgramLetter)) :=
  encodedRows rationalExpressionProgramEncoding [thresholdRecord p false,thresholdRecord p true]

def verifierThresholdOutput (p : VerifierArithmeticMachineInput) : List BinaryRational :=
  [(binaryVerifierInputThresholdExpression p.lower p.upper false).run.1,
    (binaryVerifierInputThresholdExpression p.lower p.upper true).run.1]

/-- Compute the two threshold words consumed by the verifier sampler. -/
noncomputable def binaryVerifierInputThresholds_polytime :
    TM2ComputableInPolyTime verifierThresholdEncoding (encodedRows binaryRationalWord) verifierThresholdOutput := by
  let G := rationalExpressionProgramBatch_polytime 9
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  exact G.outputsFun [thresholdRecord p false,thresholdRecord p true]

end QMA1D

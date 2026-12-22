import QMA1D.HNNDyadicCompiler
import QMA1D.BinaryExpressionSums

/-! Compute the normalized HNN input parameters with charged rational arithmetic. -/

namespace QMA1D

open BinaryRationalExpression

set_option maxHeartbeats 1500000

def binaryHNNJExpression (L : BinaryRational) : BinaryRationalExpression :=
  let l := word L
  let a := ((inputConstant 4).mul l).add (inputConstant 3)
  let k := ((a.mul (l.pow 2)).add ((inputConstant 4).mul l)).add (inputConstant 3)
  (inputConstant 10000).mul (k.pow 2)

def binaryHNNDExpression (L N J : BinaryRational) : BinaryRationalExpression :=
  let M := (((inputConstant 114691).mul (word J)).mul (word L)).add (inputConstant 1)
  (((inputConstant 2).mul M).add (((inputConstant 24).mul (M.pow 2)).mul (word N))).add (inputConstant 1)

def binaryHNNBExpression (D J : BinaryRational) : BinaryRationalExpression :=
  (inputConstant 4096).mul ((((inputConstant 5).mul (word D)).add ((inputConstant 114692).mul (word J))).add (inputConstant 2))

def binaryHNNPExpression (L N J : BinaryRational) : BinaryRationalExpression :=
  (inputConstant 1).div (((((inputConstant 48).mul (word N)).mul (inputConstant 114688)).mul (word J)).mul (word L) |>.mul (inputConstant 2))

def binaryHNNThresholdExpression (N B : BinaryRational) (upper : Bool) : BinaryRationalExpression :=
  let η := (inputConstant 1).div ((inputConstant 48).mul (word N))
  let a := (inputConstant 1).div ((inputConstant 3).mul (word N))
  let b := (inputConstant 5).div ((inputConstant 12).mul (word N))
  (if upper then b.sub η else a.add η).div (word B)

private theorem hnnConstantBound (w : ℕ) (hw : 18≤w) (i : ℕ) (hi : i<2^18) :
    (inputConstant (i : ℚ)).literalsBounded w :=
  inputConstant_bound _ w (ratFitsBits_mono hw (ratFitsBits_natCast _ hi (by decide)))

theorem binaryHNNJExpression_spec (L : BinaryRational) (length w : ℕ) (hw : 18≤w)
    (hL : L.Canonical ∧ RatFitsBits w L.value) (he : L.value=length) :
    let R := (binaryHNNJExpression L).run
    R.1.Canonical ∧ R.1.value=hnnCompilePropagationWeight length ∧
      RatFitsBits (48*(w+1)) R.1.value ∧ R.2≤48*stepBudget (48*(w+1)) := by
  let E := binaryHNNJExpression L
  let k (i : ℕ) (hi : i<2^18) := hnnConstantBound w hw i hi
  have hl : E.literalsBounded w := ⟨k 10000 (by decide),pow_bounded _ 2 w (by omega)
    ⟨⟨⟨⟨⟨k 4 (by decide),hL⟩,k 3 (by decide)⟩,pow_bounded _ 2 w (by omega) hL⟩,
      ⟨k 4 (by decide),hL⟩⟩,k 3 (by decide)⟩⟩
  have hs : E.size≤48 := by simp [E,binaryHNNJExpression,pow_size]
  obtain ⟨hc,hv,hB,hC⟩ := E.run_spec w 48 hl hs
  refine ⟨hc,hv.trans ?_,hB,hC⟩
  simp [E,binaryHNNJExpression,hnnCompilePropagationWeight,hnnClockScanLimit,he,Nat.cast_mul,Nat.cast_pow,Nat.cast_add]
  ring

theorem binaryHNNDExpression_spec (L N J : BinaryRational) (length duration w : ℕ) (hw : 18≤w)
    (hL : L.Canonical ∧ RatFitsBits w L.value) (hN : N.Canonical ∧ RatFitsBits w N.value)
    (hJ : J.Canonical ∧ RatFitsBits w J.value) (he : L.value=length) (hNe : N.value=duration)
    (hJe : J.value=hnnCompilePropagationWeight length) :
    let R := (binaryHNNDExpression L N J).run
    R.1.Canonical ∧ R.1.value=hnnCompileParentWeight length duration ∧
      RatFitsBits (48*(w+1)) R.1.value ∧ R.2≤48*stepBudget (48*(w+1)) := by
  let E := binaryHNNDExpression L N J
  let k (i : ℕ) (hi : i<2^18) := hnnConstantBound w hw i hi
  have hM : ((((inputConstant 114691).mul (word J)).mul (word L)).add (inputConstant 1)).literalsBounded w :=
    ⟨⟨⟨k 114691 (by decide),hJ⟩,hL⟩,k 1 (by decide)⟩
  have hl : E.literalsBounded w := ⟨⟨⟨k 2 (by decide),hM⟩,⟨⟨k 24 (by decide),pow_bounded _ 2 w (by omega) hM⟩,hN⟩⟩,k 1 (by decide)⟩
  have hs : E.size≤48 := by simp [E,binaryHNNDExpression,pow_size]
  obtain ⟨hc,hv,hB,hC⟩ := E.run_spec w 48 hl hs
  refine ⟨hc,hv.trans ?_,hB,hC⟩
  simp [E,binaryHNNDExpression,hnnCompileParentWeight,hnnCompileVerifierBudget,he,hNe,hJe,Nat.cast_mul,Nat.cast_pow,Nat.cast_add]

theorem binaryHNNBExpression_spec (D J : BinaryRational) (length duration w : ℕ) (hw : 18≤w)
    (hD : D.Canonical ∧ RatFitsBits w D.value) (hJ : J.Canonical ∧ RatFitsBits w J.value)
    (hDe : D.value=hnnCompileParentWeight length duration) (hJe : J.value=hnnCompilePropagationWeight length) :
    let R := (binaryHNNBExpression D J).run
    R.1.Canonical ∧ R.1.value=hnnCompileBondBudget length duration ∧
      RatFitsBits (16*(w+1)) R.1.value ∧ R.2≤16*stepBudget (16*(w+1)) := by
  let E := binaryHNNBExpression D J
  let k (i : ℕ) (hi : i<2^18) := hnnConstantBound w hw i hi
  have hl : E.literalsBounded w := ⟨k 4096 (by decide),⟨⟨⟨k 5 (by decide),hD⟩,⟨k 114692 (by decide),hJ⟩⟩,k 2 (by decide)⟩⟩
  have hs : E.size≤16 := by simp [E,binaryHNNBExpression,size]
  obtain ⟨hc,hv,hB,hC⟩ := E.run_spec w 16 hl hs
  exact ⟨hc,hv.trans (by simp [E,binaryHNNBExpression,hnnCompileBondBudget,hDe,hJe,Nat.cast_mul,Nat.cast_add]),hB,hC⟩

theorem binaryHNNPExpression_spec (L N J : BinaryRational) (length duration w : ℕ) (hw : 18≤w)
    (hL : L.Canonical ∧ RatFitsBits w L.value) (hN : N.Canonical ∧ RatFitsBits w N.value)
    (hJ : J.Canonical ∧ RatFitsBits w J.value) (he : L.value=length) (hNe : N.value=duration)
    (hJe : J.value=hnnCompilePropagationWeight length) :
    let R := (binaryHNNPExpression L N J).runSufficientBits
    R.1=hnnCompileGatePrecision length duration ∧ R.1≤16*(w+1) ∧ R.2≤16*stepBudget (16*(w+1))+16*(w+1)+1 := by
  let E := binaryHNNPExpression L N J
  let k (i : ℕ) (hi : i<2^18) := hnnConstantBound w hw i hi
  have hl : E.literalsBounded w := ⟨k 1 (by decide),⟨⟨⟨⟨⟨k 48 (by decide),hN⟩,k 114688 (by decide)⟩,hJ⟩,hL⟩,k 2 (by decide)⟩⟩
  have hs : E.size≤16 := by simp [E,binaryHNNPExpression,size]
  obtain ⟨hExact,hB,hC⟩ := E.runSufficientBits_spec w 16 hl hs
  exact ⟨hExact.trans (by simp [E,binaryHNNPExpression,hnnCompileGatePrecision,hnnCompileGateTolerance,he,hNe,hJe]),hB,hC⟩

theorem binaryHNNThresholdExpression_spec (N B : BinaryRational) (upper : Bool) (length duration w : ℕ) (hw : 18≤w)
    (hN : N.Canonical ∧ RatFitsBits w N.value) (hB : B.Canonical ∧ RatFitsBits w B.value)
    (hNe : N.value=duration) (hBe : B.value=2*hnnCompileNormalizer length duration) :
    let R := (binaryHNNThresholdExpression N B upper).run
    let T := hnnCompileRationalThresholds length duration
    R.1.Canonical ∧ R.1.value=(if upper then T.2 else T.1) ∧ RatFitsBits (20*(w+1)) R.1.value ∧
      R.2≤20*stepBudget (20*(w+1)) := by
  let E := binaryHNNThresholdExpression N B upper
  let k (i : ℕ) (hi : i<2^18) := hnnConstantBound w hw i hi
  have hSmall (a b : ℕ) (ha : a<2^18) (hb : b<2^18) :
      ((inputConstant (a:ℚ)).div ((inputConstant (b:ℚ)).mul (word N))).literalsBounded w :=
    ⟨k a ha,⟨k b hb,hN⟩⟩
  have hl : E.literalsBounded w := by
    cases upper
    · exact ⟨⟨hSmall 1 3 (by decide) (by decide),hSmall 1 48 (by decide) (by decide)⟩,hB⟩
    · exact ⟨⟨hSmall 5 12 (by decide) (by decide),hSmall 1 48 (by decide) (by decide)⟩,hB⟩
  have hs : E.size≤20 := by cases upper <;> simp [E,binaryHNNThresholdExpression,sub,size]
  obtain ⟨hc,hv,hB',hC⟩ := E.run_spec w 20 hl hs
  refine ⟨hc,hv.trans ?_,hB',hC⟩
  cases upper <;> simp [E,binaryHNNThresholdExpression,hnnCompileRationalThresholds,hnnCompileRawThresholds,hNe,hBe]

end QMA1D

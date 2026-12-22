import QMA1D.BinaryExpressionHelpers

/-! Charged computation of the number of repeated tests and the acceptance threshold. -/

namespace QMA1D

set_option maxHeartbeats 1500000

attribute [local irreducible] binaryEncodeRational

open BinaryRationalExpression in
def verifierRoundsExpression (L a b : BinaryRational) : BinaryRationalExpression :=
  let δ := (word b).sub (word a)
  let R := δ.div ((inputConstant 2).mul (word L))
  (inputConstant 3).div (R.mul R)

open BinaryRationalExpression in
def verifierThresholdExpression (m L a b : BinaryRational) : BinaryRationalExpression :=
  let D := (inputConstant 2).mul (word L)
  let lo := (inputConstant (1/2)).sub ((word b).div D)
  let hi := (inputConstant (1/2)).sub ((word a).div D)
  ((word m).mul (lo.add hi)).div (inputConstant 2)

theorem verifierRoundsExpression_value (L a b : BinaryRational) :
    (verifierRoundsExpression L a b).value=3/((b.value-a.value)/(2*L.value))^2 := by
  simp [verifierRoundsExpression,BinaryRationalExpression.div,BinaryRationalExpression.mul,
    BinaryRationalExpression.sub,BinaryRationalExpression.add,BinaryRationalExpression.value,BinaryRationalFoldOp.apply,
    div_eq_mul_inv,sub_eq_add_neg,pow_two]

theorem verifierThresholdExpression_value (m L a b : BinaryRational) :
    (verifierThresholdExpression m L a b).value=m.value*((1/2-b.value/(2*L.value))+(1/2-a.value/(2*L.value)))/2 := by
  simp [verifierThresholdExpression,BinaryRationalExpression.div,BinaryRationalExpression.mul,
    BinaryRationalExpression.sub,BinaryRationalExpression.add,BinaryRationalExpression.value,BinaryRationalFoldOp.apply,
    div_eq_mul_inv,sub_eq_add_neg]

theorem verifierRoundsExpression_size (L a b : BinaryRational) : (verifierRoundsExpression L a b).size=22 := rfl

theorem verifierThresholdExpression_size (m L a b : BinaryRational) : (verifierThresholdExpression m L a b).size=24 := rfl

private theorem verifierSetup_literals (w : ℕ) (h : 2≤w) :
    (BinaryRationalExpression.inputConstant 2).literalsBounded w ∧
    (BinaryRationalExpression.inputConstant 3).literalsBounded w ∧
    (BinaryRationalExpression.inputConstant (1/2)).literalsBounded w := by
  refine ⟨BinaryRationalExpression.inputConstant_bound _ _ (ratFitsBits_mono h ?_),
    BinaryRationalExpression.inputConstant_bound _ _ (ratFitsBits_mono h ?_),
    BinaryRationalExpression.inputConstant_bound _ _ (ratFitsBits_mono h ?_)⟩
  all_goals norm_num [RatFitsBits]

def binaryVerifierRounds (L a b : BinaryRational) : BinaryRational × ℕ :=
  let C := (verifierRoundsExpression L a b).runCeil
  let m := C.1.add (binaryEncodeRational 1)
  (m.1,C.2+m.2+1)

theorem binaryVerifierRounds_exact (L a b : BinaryRational) (w : ℕ) (h : 2≤w)
    (hL : L.Canonical ∧ RatFitsBits w L.value) (hA : a.Canonical ∧ RatFitsBits w a.value)
    (hB : b.Canonical ∧ RatFitsBits w b.value) :
    (binaryVerifierRounds L a b).1.Canonical ∧
      (binaryVerifierRounds L a b).1.value=(dyadicVerifierRounds L.value a.value b.value : ℚ) := by
  let E := verifierRoundsExpression L a b
  let C := E.runCeil
  obtain ⟨hTwo,hThree,_⟩ := verifierSetup_literals w h
  have hR : E.literalsBounded w := ⟨hThree,⟨⟨⟨hB,hA⟩,hTwo,hL⟩,⟨⟨hB,hA⟩,hTwo,hL⟩⟩⟩
  obtain ⟨hc,he⟩ := E.runCeil_exact w hR
  change (C.1.add (binaryEncodeRational 1)).1.Canonical ∧ _
  refine ⟨BinaryRational.add_canonical hc (binaryEncodeRational_canonical 1),?_⟩
  change (C.1.add (binaryEncodeRational 1)).1.value=_
  rw [C.1.add_exact _ hc.2.2.1 (binaryEncodeRational_canonical 1).2.2.1,binaryEncodeRational_exact,
    show C.1.value=_ from he,show E.value=_ from verifierRoundsExpression_value L a b,dyadicVerifierRounds,Nat.cast_succ]

theorem binaryVerifierThreshold_exact (m L a b : BinaryRational) (k w : ℕ) (h : 2≤w)
    (hm : m.Canonical ∧ RatFitsBits w m.value) (hmv : m.value=(k : ℚ))
    (hL : L.Canonical ∧ RatFitsBits w L.value) (hA : a.Canonical ∧ RatFitsBits w a.value)
    (hB : b.Canonical ∧ RatFitsBits w b.value) :
    (verifierThresholdExpression m L a b).runCeil.1.Canonical ∧
      (verifierThresholdExpression m L a b).runCeil.1.value=(dyadicVerifierThreshold k L.value a.value b.value : ℚ) := by
  let E := verifierThresholdExpression m L a b
  obtain ⟨hTwo,_,hHalf⟩ := verifierSetup_literals w h
  have hR : E.literalsBounded w := ⟨⟨hm,⟨⟨hHalf,hB,hTwo,hL⟩,⟨hHalf,hA,hTwo,hL⟩⟩⟩,hTwo⟩
  obtain ⟨hc,he⟩ := E.runCeil_exact w hR
  refine ⟨hc,?_⟩
  change E.runCeil.1.value=_
  rw [he,show E.value=_ from verifierThresholdExpression_value m L a b,hmv,dyadicVerifierThreshold]

theorem binaryVerifierRounds_cost (L a b : BinaryRational) (w : ℕ) (h : 2≤w)
    (hL : L.Canonical ∧ RatFitsBits w L.value) (hA : a.Canonical ∧ RatFitsBits w a.value)
    (hB : b.Canonical ∧ RatFitsBits w b.value) :
    let W := 22*(w+1)
    (binaryVerifierRounds L a b).2≤22*BinaryRationalExpression.stepBudget W+2*rationalInstructionBudget 0 W+6 := by
  intro W
  let E := verifierRoundsExpression L a b
  let C := E.runCeil
  obtain ⟨hTwo,hThree,_⟩ := verifierSetup_literals w h
  have hR : E.literalsBounded w := ⟨hThree,⟨⟨⟨hB,hA⟩,hTwo,hL⟩,⟨⟨hB,hA⟩,hTwo,hL⟩⟩⟩
  have hSize : E.size=22 := verifierRoundsExpression_size L a b
  have hCost := E.runCeil_cost w W hR (by rw [hSize])
  rw [hSize] at hCost
  obtain ⟨hC,hExact⟩ := E.runCeil_exact w hR
  have hw : RatFitsBits W C.1.value := by
    rw [show C.1.value=_ from hExact]
    have h := E.value_bits w hR
    rw [hSize] at h
    exact ratFitsBits_natCeil h
  have h₁ : RatFitsBits W (binaryEncodeRational 1).value := by
    rw [binaryEncodeRational_exact]
    exact ratFitsBits_mono (by dsimp only [W]; omega) (by unfold RatFitsBits; decide : RatFitsBits 1 (1:ℚ))
  have hAdd := BinaryRationalFoldOp.applyBinary_cost .sum W (BinaryRational.fits_of_canonical hC hw)
    (BinaryRational.fits_of_canonical (binaryEncodeRational_canonical 1) h₁)
  change (C.1.add (binaryEncodeRational 1)).2≤_ at hAdd
  change C.2≤_ at hCost
  change C.2+(C.1.add (binaryEncodeRational 1)).2+1≤_
  omega

theorem binaryVerifierRounds_bits (L a b : BinaryRational) (w : ℕ) (h : 2≤w)
    (hL : L.Canonical ∧ RatFitsBits w L.value) (hA : a.Canonical ∧ RatFitsBits w a.value)
    (hB : b.Canonical ∧ RatFitsBits w b.value) :
    RatFitsBits (22*(w+1)+2) (binaryVerifierRounds L a b).1.value := by
  let E := verifierRoundsExpression L a b
  let C := E.runCeil
  obtain ⟨hTwo,hThree,_⟩ := verifierSetup_literals w h
  have hR : E.literalsBounded w := ⟨hThree,⟨⟨⟨hB,hA⟩,hTwo,hL⟩,⟨⟨hB,hA⟩,hTwo,hL⟩⟩⟩
  have hC := E.value_bits w hR
  rw [verifierRoundsExpression_size] at hC
  have h := ratFitsBits_add (ratFitsBits_natCeil hC) (by unfold RatFitsBits; decide : RatFitsBits 1 (1:ℚ))
  have he := (binaryVerifierRounds_exact L a b w ‹2≤w› hL hA hB).2
  rw [he,dyadicVerifierRounds,Nat.cast_succ,← verifierRoundsExpression_value]
  exact h

theorem binaryVerifierThreshold_cost (m L a b : BinaryRational) (w : ℕ) (h : 2≤w)
    (hm : m.Canonical ∧ RatFitsBits w m.value)
    (hL : L.Canonical ∧ RatFitsBits w L.value) (hA : a.Canonical ∧ RatFitsBits w a.value)
    (hB : b.Canonical ∧ RatFitsBits w b.value) :
    let W := 24*(w+1)
    (verifierThresholdExpression m L a b).runCeil.2≤
      24*BinaryRationalExpression.stepBudget W+rationalInstructionBudget 0 W+5 := by
  intro W
  let E := verifierThresholdExpression m L a b
  obtain ⟨hTwo,_,hHalf⟩ := verifierSetup_literals w h
  have hR : E.literalsBounded w := ⟨⟨hm,⟨⟨hHalf,hB,hTwo,hL⟩,⟨hHalf,hA,hTwo,hL⟩⟩⟩,hTwo⟩
  have hs : E.size=24 := verifierThresholdExpression_size m L a b
  have hCost := E.runCeil_cost w W hR (by rw [hs])
  rwa [hs] at hCost

theorem binaryVerifierThreshold_bits (m L a b : BinaryRational) (w : ℕ) (h : 2≤w)
    (hm : m.Canonical ∧ RatFitsBits w m.value)
    (hL : L.Canonical ∧ RatFitsBits w L.value) (hA : a.Canonical ∧ RatFitsBits w a.value)
    (hB : b.Canonical ∧ RatFitsBits w b.value) :
    RatFitsBits (24*(w+1)) (verifierThresholdExpression m L a b).runCeil.1.value := by
  let E := verifierThresholdExpression m L a b
  obtain ⟨hTwo,_,hHalf⟩ := verifierSetup_literals w h
  have hR : E.literalsBounded w := ⟨⟨hm,⟨⟨hHalf,hB,hTwo,hL⟩,⟨hHalf,hA,hTwo,hL⟩⟩⟩,hTwo⟩
  obtain ⟨_,he⟩ := E.runCeil_exact w hR
  have hB := E.value_bits w hR
  rw [verifierThresholdExpression_size] at hB
  exact he.symm ▸ ratFitsBits_natCeil hB

end QMA1D

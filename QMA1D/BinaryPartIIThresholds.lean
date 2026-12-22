import QMA1D.BinaryExpressionSums
import QMA1D.RationalPartIIXYZ

/-! Charged calculation and directed rounding of both decision thresholds. -/

namespace QMA1D

open BinaryRationalExpression

set_option maxHeartbeats 1500000

def binaryPartIIEnergyScaleExpression (c a b n : BinaryRational) : BinaryRationalExpression :=
  ((((word c).pow 2).mul ((inputConstant (1/2^90)).pow 3)).mul (((word b).sub (word a)).pow 2)).div ((word n).pow 6)

theorem binaryPartIIEnergyScaleExpression_spec (c a b n : BinaryRational) (m w : ℕ) (hw : 91≤w)
    (hc : c.Canonical ∧ RatFitsBits w c.value) (ha : a.Canonical ∧ RatFitsBits w a.value)
    (hb : b.Canonical ∧ RatFitsBits w b.value) (hn : n.Canonical ∧ RatFitsBits w n.value) (hne : n.value=(m+1 : ℚ)) :
    let R := (binaryPartIIEnergyScaleExpression c a b n).run
    R.1.Canonical ∧ R.1.value=partIIEnergyScale c.value*(b.value-a.value)^2/(m+1 : ℚ)^6 ∧
      RatFitsBits (40*(w+1)) R.1.value ∧ R.2≤40*stepBudget (40*(w+1)) := by
  intro R
  let E := binaryPartIIEnergyScaleExpression c a b n
  have hw' : 0<w := by omega
  have hτ : RatFitsBits w (1/2^90 : ℚ) := ratFitsBits_mono hw
    (by rw [one_div]; exact ratFitsBits_inv_total (ratFitsBits_two_pow 90))
  have hL : E.literalsBounded w :=
    ⟨⟨⟨pow_bounded _ 2 w hw' hc,pow_bounded _ 3 w hw' (inputConstant_bound _ _ hτ)⟩,
      pow_bounded _ 2 w hw' ⟨hb,ha⟩⟩,pow_bounded _ 6 w hw' hn⟩
  have hS : E.size≤40 := by simp [E,binaryPartIIEnergyScaleExpression,pow_size,sub,size]
  obtain ⟨hCan,hExact,hFit,hCost⟩ := E.run_spec w 40 hL hS
  exact ⟨hCan,hExact.trans (by simp [E,binaryPartIIEnergyScaleExpression,partIIEnergyScale,hne]),hFit,hCost⟩

def binaryPartIIThresholdPrecisionExpression (α a b : BinaryRational) : BinaryRationalExpression :=
  ((word α).mul ((word b).sub (word a))).div (inputConstant 32)

theorem binaryPartIIThresholdPrecisionExpression_spec (α a b : BinaryRational) (w : ℕ) (hw : 6≤w)
    (hα : α.Canonical ∧ RatFitsBits w α.value) (ha : a.Canonical ∧ RatFitsBits w a.value)
    (hb : b.Canonical ∧ RatFitsBits w b.value) :
    let R := (binaryPartIIThresholdPrecisionExpression α a b).runSufficientBits
    R.1=partIIDecisionBits α.value a.value b.value ∧ R.1≤9*(w+1) ∧ R.2≤9*stepBudget (9*(w+1))+9*(w+1)+1 := by
  intro R
  let E := binaryPartIIThresholdPrecisionExpression α a b
  have h₃₂ : RatFitsBits w (32:ℚ) := ratFitsBits_mono hw (by norm_num [RatFitsBits])
  have hL : E.literalsBounded w := ⟨⟨hα,hb,ha⟩,inputConstant_bound _ _ h₃₂⟩
  have hS : E.size≤9 := by simp [E,binaryPartIIThresholdPrecisionExpression,sub,size]
  obtain ⟨he,hB,hC⟩ := E.runSufficientBits_spec w 9 hL hS
  exact ⟨he.trans (by simp [E,binaryPartIIThresholdPrecisionExpression,partIIDecisionBits]),hB,hC⟩

def binaryPartIIThresholdExpression (ω α a b : BinaryRational) (upper : Bool) : BinaryRationalExpression :=
  let d := ((word α).mul ((word b).sub (word a))).div (inputConstant 4)
  let y := (word ω).add ((word α).mul (word (if upper then b else a)))
  if upper then (y.sub d).negate else y.add d

theorem binaryPartIIThresholdExpression_spec (ω α a b : BinaryRational) (upper : Bool) (p w : ℕ) (hw : 3≤w)
    (hω : ω.Canonical ∧ RatFitsBits w ω.value) (hα : α.Canonical ∧ RatFitsBits w α.value)
    (ha : a.Canonical ∧ RatFitsBits w a.value) (hb : b.Canonical ∧ RatFitsBits w b.value) :
    let E := binaryPartIIThresholdExpression ω α a b upper
    let T := E.run
    let R := binaryDyadicRound p T.1
    let V := partIIDecisionThresholdsRat p ω.value α.value a.value b.value
    (if upper then R.1.negate else R.1).Canonical ∧
    (if upper then R.1.negate else R.1).value=(if upper then V.2 else V.1) ∧
    T.2+R.2+1≤18*stepBudget (18*(w+1))+4*rationalInstructionBudget 2 (18*(w+1)+2*p+2)+2*p+9 := by
  intro E T R V
  have h₄ : RatFitsBits w (4:ℚ) := ratFitsBits_mono hw (by norm_num [RatFitsBits])
  have hd : (((word α).mul ((word b).sub (word a))).div (inputConstant 4)).literalsBounded w :=
    ⟨⟨hα,hb,ha⟩,inputConstant_bound _ _ h₄⟩
  have hL : E.literalsBounded w := by cases upper; exact ⟨⟨hω,hα,ha⟩,hd⟩; exact ⟨⟨hω,hα,hb⟩,hd⟩
  have hS : E.size≤18 := by cases upper <;> simp [E,binaryPartIIThresholdExpression,sub,size]
  obtain ⟨hCan,hExact,hB,hC⟩ := E.run_spec w 18 hL hS
  have hRC := binaryDyadicRound_cost p (18*(w+1)) T.1 hCan hB
  have hRe := binaryDyadicRound_exact p T.1 hCan
  have hRCan := binaryDyadicRound_canonical p T.1 hCan
  refine ⟨?_,?_,?_⟩
  · cases upper
    · exact hRCan
    · exact BinaryRational.negate_canonical hRCan
  · cases upper
    · change R.1.value=V.1
      exact hRe.trans (congrArg (roundDyadicRat p) (hExact.trans (by simp [E,binaryPartIIThresholdExpression])))
    · change R.1.negate.value=V.2
      exact R.1.negate_exact.trans (congrArg Neg.neg
        (hRe.trans (congrArg (roundDyadicRat p) (hExact.trans (by
          simp [E,binaryPartIIThresholdExpression,BinaryRationalExpression.value])))))
  · change T.2≤18*stepBudget (18*(w+1)) at hC
    change R.2≤_ at hRC
    omega

def binaryPartIIThresholds (m : ℕ) (c ω a b : BinaryRational) : (BinaryRational × BinaryRational) × ℕ :=
  let n := binaryEncodeRational (m+1 : ℚ)
  let α := (binaryPartIIEnergyScaleExpression c a b n).run
  let p := (binaryPartIIThresholdPrecisionExpression α.1 a b).runSufficientBits
  let y := (binaryPartIIThresholdExpression ω α.1 a b false).run
  let z := (binaryPartIIThresholdExpression ω α.1 a b true).run
  let yl := binaryDyadicRound p.1 y.1
  let zu := binaryDyadicRound p.1 z.1
  (⟨yl.1,zu.1.negate⟩,α.2+p.2+(y.2+yl.2+1)+(z.2+zu.2+1)+m+2)

def binaryPartIIThresholdsBudget (m w : ℕ) : ℕ :=
  let W := w+40*(w+1)
  let P := 9*(W+1)
  let V := 18*(W+1)
  40*stepBudget (40*(w+1))+9*stepBudget P+P+1+
    2*(18*stepBudget V+4*rationalInstructionBudget 2 (V+2*P+2)+2*P+9)+m+2

attribute [local irreducible] binaryPartIIEnergyScaleExpression binaryPartIIThresholdExpression binaryDyadicRound
  binaryPartIIThresholdPrecisionExpression binaryEncodeRational

private theorem instructionBudget_mono (r : ℕ) {u v : ℕ} (h : u≤v) :
    rationalInstructionBudget r u≤rationalInstructionBudget r v := by
  unfold rationalInstructionBudget binaryRationalNormalizeBudget
  gcongr

theorem binaryPartIIThresholds_spec (m w : ℕ) (c ω a b : BinaryRational) (hw : m+91≤w)
    (hc : c.Canonical ∧ RatFitsBits w c.value) (hω : ω.Canonical ∧ RatFitsBits w ω.value)
    (ha : a.Canonical ∧ RatFitsBits w a.value) (hb : b.Canonical ∧ RatFitsBits w b.value) :
    let R := binaryPartIIThresholds m c ω a b
    R.1.1.Canonical ∧ R.1.2.Canonical ∧
    (R.1.1.value,R.1.2.value)=partIICompileThresholds m c.value ω.value a.value b.value ∧
    R.2≤binaryPartIIThresholdsBudget m w := by
  intro R
  let n := binaryEncodeRational (m+1 : ℚ)
  let α := (binaryPartIIEnergyScaleExpression c a b n).run
  let p := (binaryPartIIThresholdPrecisionExpression α.1 a b).runSufficientBits
  let Y (upper : Bool) := (binaryPartIIThresholdExpression ω α.1 a b upper).run
  let T (upper : Bool) := binaryDyadicRound p.1 (Y upper).1
  let W := w+40*(w+1)
  let P := 9*(W+1)
  let V := 18*(W+1)
  have hn : n.value=(m+1 : ℚ) := binaryEncodeRational_exact _
  have hnfit : RatFitsBits w (m+1 : ℚ) := by
    have h := ratFitsBits_natCast (m+1) ((by omega : m+1≤w).trans_lt Nat.lt_two_pow_self) (by omega)
    exact_mod_cast h
  obtain ⟨hαc,hαe,hαv,hαC⟩ := binaryPartIIEnergyScaleExpression_spec c a b n m w (by omega) hc ha hb
    ⟨binaryEncodeRational_canonical _,hn.symm ▸ hnfit⟩ hn
  have hLift {x : BinaryRational} (h : x.Canonical ∧ RatFitsBits w x.value) :
      x.Canonical ∧ RatFitsBits W x.value := ⟨h.1,ratFitsBits_mono (Nat.le_add_right ..) h.2⟩
  have hα : α.1.Canonical ∧ RatFitsBits W α.1.value := ⟨hαc,ratFitsBits_mono (Nat.le_add_left ..) hαv⟩
  obtain ⟨hpe,hpb,hpC⟩ := binaryPartIIThresholdPrecisionExpression_spec α.1 a b W
    (by dsimp only [W]; omega) hα (hLift ha) (hLift hb)
  have hRes (u) := binaryPartIIThresholdExpression_spec ω α.1 a b u p.1 W
    (by dsimp only [W]; omega) (hLift hω) hα (hLift ha) (hLift hb)
  obtain ⟨hyc,hye,hyC⟩ := hRes false
  obtain ⟨hzc,hze,hzC⟩ := hRes true
  refine ⟨hyc,hzc,?_,?_⟩
  · have hT : (T false).1.value=(partIIDecisionThresholdsRat p.1 ω.value α.1.value a.value b.value).1 := hye
    have hU : (T true).1.negate.value=(partIIDecisionThresholdsRat p.1 ω.value α.1.value a.value b.value).2 := hze
    change ((T false).1.value,(T true).1.negate.value)=_
    exact (Prod.ext hT hU).trans (by rw [show p.1=_ from hpe,show α.1.value=_ from hαe]; rfl)
  · have hpB : p.1≤P := hpb
    have hPrecision : V+2*p.1+2≤V+2*P+2 := by omega
    have hInstruction := instructionBudget_mono 2 hPrecision
    have hBound : 18*stepBudget V+4*rationalInstructionBudget 2 (V+2*p.1+2)+2*p.1+9≤
        18*stepBudget V+4*rationalInstructionBudget 2 (V+2*P+2)+2*P+9 :=
      Nat.add_le_add_right (Nat.add_le_add
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ hInstruction) _)
        (Nat.mul_le_mul_left _ hpB)) _
    let M := 18*stepBudget V+4*rationalInstructionBudget 2 (V+2*P+2)+2*P+9
    have hY : (Y false).2+(T false).2+1≤M := hyC.trans hBound
    have hZ : (Y true).2+(T true).2+1≤M := hzC.trans hBound
    have hA : α.2≤40*stepBudget (40*(w+1)) := hαC
    have hpCost : p.2≤9*stepBudget P+P+1 := hpC
    change α.2+p.2+((Y false).2+(T false).2+1)+((Y true).2+(T true).2+1)+m+2≤_
    change _≤40*stepBudget (40*(w+1))+9*stepBudget P+P+1+2*M+m+2
    rw [two_mul]
    simpa only [Nat.add_assoc] using Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hA hpCost) hY) hZ) m) 2

end QMA1D

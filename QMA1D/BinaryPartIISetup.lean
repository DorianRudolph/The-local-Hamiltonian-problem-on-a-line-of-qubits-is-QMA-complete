import QMA1D.BinaryCoreBisection
import QMA1D.RationalPartIICompiler
import QMA1D.BinaryNearestDyadic

/-! Charged scale, precision, and offset arithmetic for the Part II compiler. -/

namespace QMA1D

open BinaryRationalExpression

set_option maxHeartbeats 1500000

def binaryPartIIProgramScaleExpression (c g n : BinaryRational) : BinaryRationalExpression :=
  (((word c).mul (inputConstant (1/2^90))).mul (word g)).div ((word n).pow 3)

theorem binaryPartIIProgramScaleExpression_spec (c g n : BinaryRational) (m w : ℕ) (hw : 91≤w)
    (hc : c.Canonical ∧ RatFitsBits w c.value) (hg : g.Canonical ∧ RatFitsBits w g.value)
    (hn : n.Canonical ∧ RatFitsBits w n.value) (hne : n.value=(m+1 : ℚ)) :
    let R := (binaryPartIIProgramScaleExpression c g n).run
    R.1.Canonical ∧ R.1.value=partIIProgramScale c.value g.value m ∧ RatFitsBits (14*(w+1)) R.1.value ∧ R.2≤14*stepBudget (14*(w+1)) := by
  intro R
  let e := binaryPartIIProgramScaleExpression c g n
  have hτ : RatFitsBits w (1/2^90 : ℚ) := ratFitsBits_mono hw (by rw [one_div]; exact ratFitsBits_inv_total (ratFitsBits_two_pow 90))
  have hL : e.literalsBounded w := ⟨⟨⟨hc,inputConstant_bound _ _ hτ⟩,hg⟩,pow_bounded _ 3 w (by omega) hn⟩
  have hS : e.size≤14 := by simp [e,binaryPartIIProgramScaleExpression,pow_size]
  obtain ⟨hc',he,hB,hC⟩ := e.run_spec w 14 hL hS
  exact ⟨hc',he.trans (by simp [e,binaryPartIIProgramScaleExpression,partIIProgramScale,hne]),hB,hC⟩

def binaryPartIIGridExpression (c g n L : BinaryRational) : BinaryRationalExpression :=
  let α := ((word c).pow 2).mul ((inputConstant (1/2^90)).pow 3)
  let D := ((inputConstant 48).mul ((word n).pow 6)).mul (word L)
  (((α.mul ((word g).pow 3)).div D).min (inputConstant (1/64)))

theorem binaryPartIIGridExpression_spec (c g n L : BinaryRational) (m w : ℕ) (hw : 91≤w)
    (hc : c.Canonical ∧ RatFitsBits w c.value) (hg : g.Canonical ∧ RatFitsBits w g.value)
    (hn : n.Canonical ∧ RatFitsBits w n.value) (hne : n.value=(m+1 : ℚ))
    (hL : L.Canonical ∧ RatFitsBits w L.value) (hLe : L.value=(referenceChainLength m : ℚ)) :
    let R := (binaryPartIIGridExpression c g n L).runSufficientBits
    let W := 85*(w+1)
    R.1=partIIOutputGrid c.value g.value m ∧ R.1≤W ∧ R.2≤85*stepBudget W+W+1 := by
  intro R W
  let E := binaryPartIIGridExpression c g n L
  have hτ : RatFitsBits w (1/2^90 : ℚ) := ratFitsBits_mono hw (by rw [one_div]; exact ratFitsBits_inv_total (ratFitsBits_two_pow 90))
  have h₄₈ := inputConstant_bound 48 w (ratFitsBits_mono (by omega) (by norm_num [RatFitsBits] : RatFitsBits 6 (48:ℚ)))
  have h₆₄ := inputConstant_bound (1/64) w (ratFitsBits_mono (by omega) (by norm_num [RatFitsBits] : RatFitsBits 7 (1/64:ℚ)))
  have hw' : 0<w := by omega
  have hE : E.literalsBounded w := min_bounded _ _
    ⟨⟨⟨pow_bounded _ 2 w hw' hc,pow_bounded _ 3 w hw' (inputConstant_bound _ _ hτ)⟩,pow_bounded _ 3 w hw' hg⟩,
      ⟨h₄₈,pow_bounded _ 6 w hw' hn⟩,hL⟩ h₆₄
  have hS : E.size≤85 := by simp [E,binaryPartIIGridExpression,pow_size,min_size]
  obtain ⟨he,hB,hC⟩ := E.runSufficientBits_spec w 85 hE hS
  refine ⟨he.trans ?_,hB,hC⟩
  simp [E,binaryPartIIGridExpression,partIIOutputGrid,partIIGridTolerance,partIIEnergyScale,hne,hLe,mul_assoc]

def binaryPartIIComputationExpression (ε scale n C : BinaryRational) : BinaryRationalExpression :=
  let u := ((inputConstant 1).add (word ε).abs).add ((word ε).pow 2)
  (inputConstant 1).div (((((inputConstant 2).mul (word scale)).mul u).mul (word n)).mul (word C))

theorem binaryPartIIComputationExpression_spec (ε scale n C : BinaryRational) (w : ℕ) (hw : 2≤w)
    (he : ε.Canonical ∧ RatFitsBits w ε.value) (hs : scale.Canonical ∧ RatFitsBits w scale.value)
    (hn : n.Canonical ∧ RatFitsBits w n.value) (hC : C.Canonical ∧ RatFitsBits w C.value) :
    let E := binaryPartIIComputationExpression ε scale n C
    let R := E.runSufficientBits
    let W := 24*(w+1)
    R.1=sufficientDyadicBits 0 (1/(2*scale.value*(1+|ε.value|+ε.value^2)*n.value*C.value)) ∧ R.1≤W ∧ R.2≤24*stepBudget W+W+1 := by
  intro E R W
  have h₁ := inputConstant_bound 1 w (ratFitsBits_mono (by omega) (by norm_num [RatFitsBits] : RatFitsBits 1 (1:ℚ)))
  have h₂ := inputConstant_bound 2 w (ratFitsBits_mono hw (by norm_num [RatFitsBits] : RatFitsBits 2 (2:ℚ)))
  have hL : E.literalsBounded w := ⟨h₁,⟨⟨⟨h₂,hs⟩,⟨h₁,abs_bounded _ he⟩,pow_bounded _ 2 w (by omega) he⟩,hn⟩,hC⟩
  have hS : E.size≤24 := by simp [E,binaryPartIIComputationExpression,abs_size,pow_size]
  obtain ⟨hExact,hB,hCost⟩ := E.runSufficientBits_spec w 24 hL hS
  exact ⟨hExact.trans (by simp [E,binaryPartIIComputationExpression]),hB,hCost⟩

def binaryReferenceShiftExpression (ε shift m N ground scale : BinaryRational) : BinaryRationalExpression :=
  (((word ε).pow 2).mul (word shift)).sub
    (((inputConstant 15).mul (word m)).sub ((word N).mul ((word ground).div (word scale))))

theorem binaryReferenceShiftExpression_spec (ε shift m N ground scale : BinaryRational) (w : ℕ) (hw : 4≤w)
    (he : ε.Canonical ∧ RatFitsBits w ε.value) (hS : shift.Canonical ∧ RatFitsBits w shift.value)
    (hm : m.Canonical ∧ RatFitsBits w m.value) (hN : N.Canonical ∧ RatFitsBits w N.value)
    (hg : ground.Canonical ∧ RatFitsBits w ground.value) (hs : scale.Canonical ∧ RatFitsBits w scale.value) :
    let R := (binaryReferenceShiftExpression ε shift m N ground scale).run
    R.1.Canonical ∧ R.1.value=ε.value^2*shift.value-(15*m.value-N.value*(ground.value/scale.value)) ∧
      RatFitsBits (21*(w+1)) R.1.value ∧ R.2≤21*stepBudget (21*(w+1)) := by
  intro R
  let E := binaryReferenceShiftExpression ε shift m N ground scale
  have h₁₅ := inputConstant_bound 15 w (ratFitsBits_mono hw (by norm_num [RatFitsBits] : RatFitsBits 4 (15:ℚ)))
  have hL : E.literalsBounded w := ⟨⟨pow_bounded _ 2 w (by omega) he,hS⟩,⟨h₁₅,hm⟩,hN,hg,hs⟩
  have hSize : E.size≤21 := by simp [E,binaryReferenceShiftExpression,BinaryRationalExpression.sub,pow_size,size]
  obtain ⟨hCan,hExact,hB,hCost⟩ := E.run_spec w 21 hL hSize
  exact ⟨hCan,hExact.trans (by simp [E,binaryReferenceShiftExpression]),hB,hCost⟩

end QMA1D

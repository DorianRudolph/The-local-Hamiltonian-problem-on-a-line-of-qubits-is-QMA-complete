import QMA1D.RationalVerifierRounding
import QMA1D.BinaryPartIIXYZ

/-! Charged dyadic truncation of arbitrary rational verifier inputs. -/

namespace QMA1D

open Matrix BinaryRationalExpression

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def binaryRoundTowardZero (p : ℕ) (x : BinaryRational) : BinaryRational × ℕ :=
  let neg := x.isNegative
  let r := binaryDyadicRound p (if neg then x.negate else x)
  (if neg then r.1.negate else r.1,r.2+2)

theorem binaryRoundTowardZero_spec (p w : ℕ) (x : BinaryRational)
    (hx : x.Canonical ∧ RatFitsBits w x.value) :
    let R := binaryRoundTowardZero p x
    R.1.Canonical ∧ R.1.value=roundTowardZeroDyadicRat p x.value ∧ RatFitsBits (w+2*p+2) R.1.value ∧
      R.2≤4*rationalInstructionBudget 2 (w+2*p+2)+2*p+10 := by
  have hNeg := x.isNegative_exact hx.1.2.2.1
  have hf {q : ℚ} (hq : RatFitsBits w q) := roundDyadicRat_width hq p
  cases h : x.isNegative <;>
    simp only [binaryRoundTowardZero,h,Bool.false_eq_true,ite_false,ite_true]
  · have hn : ¬x.value<0 := by intro hl; simpa only [h,Bool.false_eq_true] using hNeg.mpr hl
    have he := binaryDyadicRound_exact p x hx.1
    refine ⟨binaryDyadicRound_canonical p x hx.1,he.trans (by simp only [roundTowardZeroDyadicRat,if_neg hn]),?_,?_⟩
    · exact he.symm ▸ hf hx.2
    · exact Nat.add_le_add_right (binaryDyadicRound_cost p w x hx.1 hx.2) 2
  · have hlt : x.value<0 := hNeg.mp h
    have ht : x.negate.Canonical ∧ RatFitsBits w x.negate.value :=
      ⟨BinaryRational.negate_canonical hx.1,x.negate_exact.symm ▸ ratFitsBits_neg hx.2⟩
    have he := binaryDyadicRound_exact p x.negate ht.1
    let r := binaryDyadicRound p x.negate
    have hR : r.1.negate.value=-roundDyadicRat p x.negate.value :=
      r.1.negate_exact.trans (congrArg Neg.neg he)
    refine ⟨BinaryRational.negate_canonical (binaryDyadicRound_canonical p x.negate ht.1),?_,?_,?_⟩
    · exact hR.trans (by rw [x.negate_exact,roundTowardZeroDyadicRat,if_pos hlt])
    · exact hR.symm ▸ ratFitsBits_neg (hf ht.2)
    · exact Nat.add_le_add_right (binaryDyadicRound_cost p w x.negate ht.1 ht.2) 2

def binaryVerifierPrecisionExpression (a b n : BinaryRational) : BinaryRationalExpression :=
  ((word b).sub (word a)).div ((inputConstant 24).mul (word n))

def binaryVerifierInputThresholdExpression (a b : BinaryRational) (upper : Bool) : BinaryRationalExpression :=
  let d := ((word b).sub (word a)).div (inputConstant 8)
  if upper then (word b).sub d else (word a).add d

theorem binaryVerifierPrecisionExpression_spec (a b n : BinaryRational) (N w : ℕ) (hw : 5≤w)
    (ha : a.Canonical ∧ RatFitsBits w a.value) (hb : b.Canonical ∧ RatFitsBits w b.value)
    (hn : n.Canonical ∧ RatFitsBits w n.value) (he : n.value=(N+1 : ℚ)) :
    let R := (binaryVerifierPrecisionExpression a b n).runSufficientBits
    R.1=verifierInputPrecision N a.value b.value ∧ R.1≤9*(w+1) ∧ R.2≤9*stepBudget (9*(w+1))+9*(w+1)+1 := by
  let E := binaryVerifierPrecisionExpression a b n
  have h₂₄ := inputConstant_bound 24 w (ratFitsBits_mono hw (by norm_num [RatFitsBits]))
  obtain ⟨hExact,hV,hC⟩ := E.runSufficientBits_spec w 9 ⟨⟨hb,ha⟩,⟨h₂₄,hn⟩⟩ le_rfl
  exact ⟨hExact.trans (by simp [E,binaryVerifierPrecisionExpression,verifierInputPrecision,he]),hV,hC⟩

theorem binaryVerifierInputThresholdExpression_spec (a b : BinaryRational) (upper : Bool) (w : ℕ) (hw : 4≤w)
    (ha : a.Canonical ∧ RatFitsBits w a.value) (hb : b.Canonical ∧ RatFitsBits w b.value) :
    let R := (binaryVerifierInputThresholdExpression a b upper).run
    let T := verifierInputThresholds a.value b.value
    R.1.Canonical ∧ R.1.value=(if upper then T.2 else T.1) ∧ RatFitsBits (10*(w+1)) R.1.value ∧
      R.2≤10*stepBudget (10*(w+1)) := by
  let E := binaryVerifierInputThresholdExpression a b upper
  have h₈ := inputConstant_bound 8 w (ratFitsBits_mono hw (by norm_num [RatFitsBits]))
  have hL : E.literalsBounded w := by cases upper <;> first | exact ⟨ha,⟨⟨hb,ha⟩,h₈⟩⟩ | exact ⟨hb,⟨⟨hb,ha⟩,h₈⟩⟩
  have hS : E.size≤10 := by cases upper <;> simp [E,binaryVerifierInputThresholdExpression,BinaryRationalExpression.sub,size]
  obtain ⟨hc,he,hB,hC⟩ := E.run_spec w 10 hL hS
  exact ⟨hc,he.trans (by cases upper <;> simp [E,binaryVerifierInputThresholdExpression,verifierInputThresholds]),hB,hC⟩

def binaryRoundVerifierFields {n : ℕ} (H : BinaryXYZChain n) (p : ℕ) : BinaryXYZChain n × ℕ :=
  let R := eagerFiniteMatrix (Matrix.of fun q b => binaryRoundTowardZero p (H.field q (responseAxisEquiv.symm b)))
  (⟨H.scalar,H.exchange,fun q a => (R q (responseAxisEquiv a)).1⟩,
    (∑ q, ∑ b, ((R q b).2+1))+1)

theorem binaryRoundVerifierFields_spec {n : ℕ} (H : BinaryXYZChain n) (p w : ℕ) (hH : H.coefficientsFit w) :
    let R := binaryRoundVerifierFields H p
    R.1.value=H.value.roundVerifierFields p ∧ R.1.coefficientsFit (w+2*p+2) ∧ R.1.scalar=H.scalar ∧
      R.2≤n*(3*(4*rationalInstructionBudget 2 (w+2*p+2)+2*p+11))+1 := by
  intro Out
  let R (q : Fin n) (b : Fin 3) := binaryRoundTowardZero p (H.field q (responseAxisEquiv.symm b))
  have h (q a) := binaryRoundTowardZero_spec p w (H.field q a) (hH.2 q a)
  have he (q a) : (R q (responseAxisEquiv a)).1.value=roundTowardZeroDyadicRat p (H.field q a).value := by
    simpa only [R,Equiv.symm_apply_apply] using (h q a).2.1
  have hf (q a) : ((R q (responseAxisEquiv a)).1).Canonical ∧ RatFitsBits (w+2*p+2) (R q (responseAxisEquiv a)).1.value := by
    simpa only [R,Equiv.symm_apply_apply] using And.intro (h q a).1 (h q a).2.2.1
  refine ⟨?_,⟨fun i a => ⟨(hH.1 i a).1,ratFitsBits_mono (by omega) (hH.1 i a).2⟩,?_⟩,rfl,?_⟩
  · simp only [Out,binaryRoundVerifierFields,eagerFiniteMatrix_apply,Matrix.of_apply,BinaryXYZChain.value,
      RationalXYZChain.roundVerifierFields,show ∀ q a, (binaryRoundTowardZero p (H.field q (responseAxisEquiv.symm (responseAxisEquiv a)))).1.value=_
        from he]
  · intro q a
    simpa only [Out,binaryRoundVerifierFields,eagerFiniteMatrix_apply,Matrix.of_apply] using hf q a
  · let t := 4*rationalInstructionBudget 2 (w+2*p+2)+2*p+11
    have hRow (q) : (∑ b : Fin 3, ((R q b).2+1))≤3*t := by
      calc
        _ ≤ ∑ _ : Fin 3, t := Finset.sum_le_sum
          (fun b _ => Nat.add_le_add_right (h q (responseAxisEquiv.symm b)).2.2.2 1)
        _ = _ := by simp
    have hAll : (∑ q, ∑ b : Fin 3, ((R q b).2+1))≤n*(3*t) := by
      calc
        _ ≤ ∑ _ : Fin n, 3*t := Finset.sum_le_sum (fun q _ => hRow q)
        _ = _ := by simp
    simpa only [Out,binaryRoundVerifierFields,eagerFiniteMatrix_apply,Matrix.of_apply,R] using Nat.add_le_add_right hAll 1

end QMA1D

import QMA1D.XYZCoefficientExpressions
import QMA1D.RationalPartIHandoff

/-! Charged scalar removal, coefficient normalization, and threshold translation. -/

namespace QMA1D

open BinaryRationalExpression Matrix

set_option maxHeartbeats 1500000

def binaryNormalizePathChain {n : ℕ} (H : BinaryXYZChain n) (B : BinaryRational) : BinaryXYZChain n × ℕ :=
  let c := B.reciprocal
  let E := eagerFiniteMatrix (Matrix.of fun e a => c.1.multiply (H.exchange e (responseAxisEquiv.symm a)))
  let F := eagerFiniteMatrix (Matrix.of fun i a => c.1.multiply (H.field i (responseAxisEquiv.symm a)))
  (⟨binaryEncodeRational 0,fun e a => (E e (responseAxisEquiv a)).1,fun i a => (F i (responseAxisEquiv a)).1⟩,
    c.2+(∑ e, ∑ a, (E e a).2)+(∑ i, ∑ a, (F i a).2)+xyzCoefficientCount n)

def binaryNormalizePathChainBudget (n w : ℕ) : ℕ := w+2+xyzCoefficientCount n*(rationalInstructionBudget 0 w+1)

theorem binaryNormalizePathChain_spec {n : ℕ} (H : BinaryXYZChain n) (B : BinaryRational) (w : ℕ)
    (hB : B.Canonical ∧ RatFitsBits w B.value) (hEx : ∀ i a, (H.exchange i a).Canonical ∧ RatFitsBits w (H.exchange i a).value)
    (hF : ∀ i a, (H.field i a).Canonical ∧ RatFitsBits w (H.field i a).value) :
    let R := binaryNormalizePathChain H B
    R.1.value=partIRationalNormalize H.value B.value ∧
      (∀ i a, (R.1.exchange i a).Canonical ∧ RatFitsBits (2*w) (R.1.exchange i a).value) ∧
      (∀ i a, (R.1.field i a).Canonical ∧ RatFitsBits (2*w) (R.1.field i a).value) ∧ R.2≤binaryNormalizePathChainBudget n w := by
  intro R
  let c := B.reciprocal
  let E := eagerFiniteMatrix (Matrix.of fun e a => c.1.multiply (H.exchange e (responseAxisEquiv.symm a)))
  let F := eagerFiniteMatrix (Matrix.of fun i a => c.1.multiply (H.field i (responseAxisEquiv.symm a)))
  have hc : c.1.Canonical := BinaryRational.reciprocal_canonical hB.1
  have he : c.1.value=B.value⁻¹ := (B.reciprocal_exact hB.1.2.2.1).1
  have hv : RatFitsBits w c.1.value := he.symm ▸ ratFitsBits_inv_total hB.2
  have hC : c.2≤w+2 := Nat.add_le_add_right (BinaryRational.fits_of_canonical hB.1 hB.2).1 2
  have hTerm (q : BinaryRational) (hq : q.Canonical ∧ RatFitsBits w q.value) :
      (c.1.multiply q).1.Canonical ∧ (c.1.multiply q).1.value=c.1.value*q.value ∧
        RatFitsBits (2*w) (c.1.multiply q).1.value ∧ (c.1.multiply q).2≤rationalInstructionBudget 0 w := by
    have h := c.1.multiply_exact q hc.2.2.1 hq.1.2.2.1
    refine ⟨BinaryRational.multiply_canonical hc hq.1,h,?_,?_⟩
    · rw [h,two_mul]
      exact ratFitsBits_mul hv hq.2
    · exact BinaryRationalFoldOp.applyBinary_cost .product w (BinaryRational.fits_of_canonical hc hv)
        (BinaryRational.fits_of_canonical hq.1 hq.2)
  have hT (i : Fin (n-1)) (a : PauliAxis) := hTerm (H.exchange i a) (hEx i a)
  have hG (i : Fin n) (a : PauliAxis) := hTerm (H.field i a) (hF i a)
  refine ⟨?_,fun i a => ?_,fun i a => ?_,?_⟩
  · simp only [R,binaryNormalizePathChain,BinaryXYZChain.value,partIRationalNormalize,RationalXYZChain.scalarless,RationalXYZChain.scale,
      eagerFiniteMatrix_apply,Matrix.of_apply,Equiv.symm_apply_apply,binaryEncodeRational_exact,mul_zero]
    congr 1
    · funext i a
      simpa only [c,he,one_div] using (hT i a).2.1
    · funext i a
      simpa only [c,he,one_div] using (hG i a).2.1
  · simp only [R,binaryNormalizePathChain,eagerFiniteMatrix_apply,Matrix.of_apply,Equiv.symm_apply_apply]
    exact ⟨(hT i a).1,(hT i a).2.2.1⟩
  · simp only [R,binaryNormalizePathChain,eagerFiniteMatrix_apply,Matrix.of_apply,Equiv.symm_apply_apply]
    exact ⟨(hG i a).1,(hG i a).2.2.1⟩
  · let step := rationalInstructionBudget 0 w
    have hEC : (∑ e : Fin (n-1), ∑ a : Fin 3, (E e a).2)≤(n-1)*(3*step) := by
      calc
        _ ≤ ∑ _ : Fin (n-1), ∑ _ : Fin 3, step := Finset.sum_le_sum (fun e _ => Finset.sum_le_sum (fun a _ => by
          simpa only [E,eagerFiniteMatrix_apply,Matrix.of_apply,step] using (hT e (responseAxisEquiv.symm a)).2.2.2))
        _ = _ := by simp
    have hFC : (∑ i : Fin n, ∑ a : Fin 3, (F i a).2)≤n*(3*step) := by
      calc
        _ ≤ ∑ _ : Fin n, ∑ _ : Fin 3, step := Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun a _ => by
          simpa only [F,eagerFiniteMatrix_apply,Matrix.of_apply,step] using (hG i (responseAxisEquiv.symm a)).2.2.2))
        _ = _ := by simp
    change c.2+(∑ e : Fin (n-1), ∑ a : Fin 3, (E e a).2)+(∑ i : Fin n, ∑ a : Fin 3, (F i a).2)+xyzCoefficientCount n≤_
    calc
      _ ≤ w+2+(n-1)*(3*step)+n*(3*step)+xyzCoefficientCount n := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hC hEC) hFC) _
      _ ≤ _ := by
        unfold binaryNormalizePathChainBudget
        change _≤w+2+xyzCoefficientCount n*(step+1)
        calc
          _ ≤ w+2+(step+(n-1)*(3*step)+n*(3*step))+xyzCoefficientCount n := by omega
          _ = _ := by simp only [xyzCoefficientCount]; ring

def binaryPartIThresholdExpression (B a b s : BinaryRational) (upper : Bool) : BinaryRationalExpression :=
  let d := ((word b).sub (word a)).div (inputConstant 4)
  let y := if upper then (word b).sub d else (word a).add d
  (y.sub (word s)).div (word B)

theorem binaryPartIThresholdExpression_spec {n : ℕ} (H : BinaryXYZChain n) (B a b : BinaryRational) (upper : Bool) (w : ℕ)
    (hw : 3≤w) (hB : B.Canonical ∧ RatFitsBits w B.value) (ha : a.Canonical ∧ RatFitsBits w a.value)
    (hb : b.Canonical ∧ RatFitsBits w b.value) (hs : H.scalar.Canonical ∧ RatFitsBits w H.scalar.value) :
    let R := (binaryPartIThresholdExpression B a b H.scalar upper).run
    let T := partIRationalThresholds H.value B.value a.value b.value
    R.1.Canonical ∧ R.1.value=(if upper then T.2 else T.1) ∧ RatFitsBits (17*(w+1)) R.1.value ∧ R.2≤17*stepBudget (17*(w+1)) := by
  intro R T
  let d := ((word b).sub (word a)).div (inputConstant 4)
  let E := binaryPartIThresholdExpression B a b H.scalar upper
  have hD : d.literalsBounded w := ⟨⟨hb,ha⟩,inputConstant_bound _ _ (ratFitsBits_mono hw (by norm_num [RatFitsBits] : RatFitsBits 3 (4:ℚ)))⟩
  have hL : E.literalsBounded w := by cases upper <;> first | exact ⟨⟨⟨hb,hD⟩,hs⟩,hB⟩ | exact ⟨⟨⟨ha,hD⟩,hs⟩,hB⟩
  have hS : E.size≤17 := by
    cases upper <;> simp [E,binaryPartIThresholdExpression,BinaryRationalExpression.sub,
      BinaryRationalExpression.size]
  obtain ⟨hc,he,hB',hC⟩ := E.run_spec w 17 hL hS
  refine ⟨hc,he.trans ?_,hB',hC⟩
  cases upper <;> simp [E,T,binaryPartIThresholdExpression,partIRationalThresholds,BinaryXYZChain.value]

end QMA1D

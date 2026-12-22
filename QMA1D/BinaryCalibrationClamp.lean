import QMA1D.BinaryExpressionHelpers
import QMA1D.ClampedResponseIteration

/-! Charged rational clamping for the dyadic response iteration. -/

namespace QMA1D

open BinaryRationalExpression

def binaryClampExpression (r x : BinaryRational) : BinaryRationalExpression :=
  let R := word r
  let X := word x
  let Lo := R.negate
  let U := selectNegative (X.sub R) X R
  selectNegative (U.sub Lo) Lo U

theorem binaryClampExpression_value (r x : BinaryRational) : (binaryClampExpression r x).value=clampCoordinate r.value x.value := by
  let R := word r
  let X := word x
  let U := selectNegative (X.sub R) X R
  have hU : U.value=min r.value x.value := by
    change (if (X.sub R).value<0 then X.value else R.value)=_
    simp only [R,X,sub_value,word_value,sub_neg]
    by_cases h : x.value<r.value
    · rw [if_pos h,min_eq_right h.le]
    · rw [if_neg h,min_eq_left (le_of_not_gt h)]
  change (if (U.sub R.negate).value<0 then R.negate.value else U.value)=_
  simp only [BinaryRationalExpression.value,sub_value,word_value,hU,clampCoordinate,R]
  by_cases h : min r.value x.value< -r.value
  · rw [if_pos (sub_neg.mpr h),max_eq_left h.le]
  · rw [if_neg (fun h₀ => h (sub_neg.mp h₀)),max_eq_right (le_of_not_gt h)]

theorem binaryClampExpression_size (r x : BinaryRational) : (binaryClampExpression r x).size=21 := rfl

theorem binaryClampExpression_spec (r x : BinaryRational) (w : ℕ)
    (hr : r.Canonical ∧ RatFitsBits w r.value) (hx : x.Canonical ∧ RatFitsBits w x.value) :
    let R := (binaryClampExpression r x).run
    R.1.Canonical ∧ R.1.value=clampCoordinate r.value x.value ∧ R.2≤21*stepBudget (21*(w+1)) := by
  let E := binaryClampExpression r x
  have hU : (selectNegative ((word x).sub (word r)) (word x) (word r)).literalsBounded w := ⟨⟨hx,hr⟩,hx,hr⟩
  have hE : E.literalsBounded w := ⟨⟨hU,hr⟩,hr,hU⟩
  obtain ⟨hC,hV⟩ := E.run_exact w hE
  have hS : E.size=21 := binaryClampExpression_size r x
  have hCost := E.run_cost w (21*(w+1)) hE (by rw [hS])
  rw [hS] at hCost
  exact ⟨hC,hV.trans (binaryClampExpression_value r x),hCost⟩

end QMA1D

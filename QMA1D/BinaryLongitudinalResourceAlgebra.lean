import QMA1D.BinaryLongitudinalUpdate
import QMA1D.BinaryCoreAxisRotation

/-! Polynomial resource bounds for calibrated longitudinal support. -/

namespace QMA1D

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem binaryCoreAxisCoordinateBudget_polynomial {ι : Type*} {input p : ι → ℕ} (a b c d e : ℕ)
    (hp : PolynomialResourceBound input p) :
    PolynomialResourceBound input (fun i => binaryCoreAxisCoordinateBudget a b c d e (p i)) := by
  have hB := binaryResponseCoreBasisBudget_polynomial a b e hp
  have hRest : PolynomialResourceBound input (fun i => binaryGaussianRatPullbackBudget 8 2 (responseCoreBasisBitBound c (p i)+d)+
      2*(7*BinaryRationalExpression.stepBudget (7*(binaryCoreAxisInputWidth c d (p i)+1)))+
      binaryAxisRadiusBudget (p i) (binaryCoreAxisInputWidth c d (p i)+7*(binaryCoreAxisInputWidth c d (p i)+1))+3) := by
    simp only [binaryCoreAxisInputWidth,responseCoreBasisBitBound,binaryGaussianRatPullbackWidth,binaryGaussianRatPullbackBudget,
      binaryAxisRadiusBudget,binaryRationalSqrtDyadicBudget,binaryGaussianRatMatrixEntryBudget,BinaryRationalExpression.stepBudget,
      rationalInstructionBudget,binaryRationalNormalizeBudget]
    solve_polynomial_resource
  simpa only [binaryCoreAxisCoordinateBudget,Nat.add_assoc] using hB.add hRest

theorem binaryLongitudinalUpdateBudget_polynomial {ι : Type*} {input p m w : ι → ℕ} (a b c d e : ℕ)
    (hp : PolynomialResourceBound input p) (hm : PolynomialResourceBound input m) (hw : PolynomialResourceBound input w) :
    PolynomialResourceBound input (fun i => binaryLongitudinalUpdateBudget a b c d e (p i) (m i) (w i)) := by
  have hA := binaryCoreAxisCoordinateBudget_polynomial a b c d e hp
  let W (i : ι) := binaryCoreAxisCoordinateWidth c d (p i)+91
  let V (i : ι) := W i+4*(W i+1)
  let S (i : ι) := (3+(m i+1)*4)*BinaryRationalExpression.stepBudget (binaryLongitudinalUpdateWidth c d (p i) (m i) (w i))
  have hR : PolynomialResourceBound input (fun i =>
      4*BinaryRationalExpression.stepBudget (4*(W i+1))+3*BinaryRationalExpression.stepBudget (3*(V i+1))+1+
        referenceChainLength (m i)*(3*(S i+1))+S i+1) := by
    simp only [W,V,S,binaryLongitudinalUpdateWidth,binaryLongitudinalUpdateOperandWidth,binaryCoreAxisCoordinateWidth,
      binaryCoreAxisInputWidth,binaryGaussianRatPullbackWidth,responseCoreBasisBitBound,referenceChainLength,
      BinaryRationalExpression.stepBudget,rationalInstructionBudget,binaryRationalNormalizeBudget]
    solve_polynomial_resource
  simpa only [binaryLongitudinalUpdateBudget,W,V,S,Nat.add_assoc] using hA.add hR

theorem binaryCoreAxisRotationBudget_polynomial {ι : Type*} {input C p : ι → ℕ} (a b c d e : ℕ)
    (hC : PolynomialResourceBound input C) (hp : PolynomialResourceBound input p) :
    PolynomialResourceBound input (fun i => binaryCoreAxisRotationBudget a b c d e (C i) (p i)) := by
  have hA := binaryCoreAxisCoordinateBudget_polynomial a b c d e hp
  let w (i : ι) := binaryCoreAxisCoordinateWidth c d (p i)
  let v (i : ι) := binaryCoreAxisRotationOperandWidth (w i) (C i) (p i)
  let W (i : ι) := binaryCoreAxisRotationWidth (w i) (C i) (p i)
  have hR : PolynomialResourceBound input (fun i =>
      4*BinaryRationalExpression.stepBudget (4*(w i+1))+binaryAxisRadiusBudget (p i) (w i+4*(w i+1))+
        12*BinaryRationalExpression.stepBudget (12*(v i+1))+(4*(2*rationalInstructionBudget 0 (W i)+3)+1)+C i+p i+13) := by
    simp only [w,v,W,binaryCoreAxisCoordinateWidth,binaryCoreAxisInputWidth,binaryGaussianRatPullbackWidth,
      binaryCoreAxisRotationOperandWidth,binaryCoreAxisRotationWidth,binaryAxisRadiusBudget,responseCoreBasisBitBound,
      binaryRationalSqrtDyadicBudget,BinaryRationalExpression.stepBudget,rationalInstructionBudget,binaryRationalNormalizeBudget]
    solve_polynomial_resource
  simpa only [binaryCoreAxisRotationBudget,w,v,W,Nat.add_assoc] using hA.add hR

end QMA1D

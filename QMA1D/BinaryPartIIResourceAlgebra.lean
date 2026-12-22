import QMA1D.BinaryReferenceLocalProgram
import QMA1D.PolynomialResourceBounds

/-! Polynomial domination of the binary response solver's widths and work budgets. -/

namespace QMA1D

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem binaryResponseCoreBasisBudget_polynomial {ι : Type*} {input p : ι → ℕ} (a b c : ℕ)
    (hp : PolynomialResourceBound input p) :
    PolynomialResourceBound input (fun i => binaryResponseCoreBasisBudget a b c (p i)) := by
  simp only [binaryResponseCoreBasisBudget,binaryProjectedCoreBudget,binaryCoreFilterMatrixBudget,
    binaryCoreBisectionBudget,binaryPowerActionWidth,binaryGaussianPowerActionStepBudget,
    binaryGaussianDotWork,binaryGramInverseSqrtBudget,binaryGramInverseSqrtWidth,binaryNewtonStepBudget,
    binaryPackedMatrixRationalBudget,binaryPackGaussianBudget,binaryPackGaussianRectBudget,
    binaryPackGaussianWidth,binaryPackGaussianRectWidth,binaryGaussianRatMatrixEntryBudget,BinaryRationalExpression.stepBudget,
    rationalInstructionBudget,binaryRationalNormalizeBudget]
  solve_polynomial_resource

theorem responseSparseGramBitBound_polynomial {ι : Type*} {input p : ι → ℕ} (b c q : ℕ)
    (hp : PolynomialResourceBound input p) :
    PolynomialResourceBound input (fun i => responseSparseGramBitBound b c q (p i)) := by
  simp only [responseSparseGramBitBound,responseCoreBasisBitBound,responseInverseSteps]
  solve_polynomial_resource

private theorem binaryResponseGramFromBasisBudget_polynomial {ι : Type*} {input p w : ι → ℕ} (b c e : ℕ)
    (hp : PolynomialResourceBound input p) (hw : PolynomialResourceBound input w) :
    PolynomialResourceBound input (fun i => binaryResponseGramFromBasisBudget b c e (p i) (w i)) := by
  simp only [binaryResponseGramFromBasisBudget,binaryResponseGramOperandWidth,binaryResponseSourceEntryBudget,
    binaryResponseFactorWidth,binaryDecodedResponseInverseWidth,binaryDecodedResponseInverseBudget,
    binaryPreparedResponseBudget,binaryPreparedResponseWidth,binaryResponseStencilBudget,binaryResponseDiagonalBudget,binaryCoreBisectionBudget,
    binaryNeumannLoopWidth,binaryNeumannStepBudget,binaryGaussianDotWork,responseInverseSteps,
    binaryPackedMatrixRationalBudget,binaryPackGaussianRectWidth,binaryPackGaussianRectBudget,
    binaryGaussianRatMatrixEntryBudget,BinaryRationalExpression.stepBudget,rationalInstructionBudget,binaryRationalNormalizeBudget]
  solve_polynomial_resource

theorem binaryResponseGramBudget_polynomial {ι : Type*} {input p : ι → ℕ} (b a c d e f g : ℕ)
    (hp : PolynomialResourceBound input p) :
    PolynomialResourceBound input (fun i => binaryResponseGramBudget b a c d e f g (p i)) := by
  let k := PolynomialResourceBound.constant input
  have hP := hp.add (k 13)
  have hW : PolynomialResourceBound input (fun i => responseCoreBasisBitBound g (p i+13)) := by
    simp only [responseCoreBasisBitBound]
    solve_polynomial_resource
  exact ((binaryResponseCoreBasisBudget_polynomial a c d hP).add
    (binaryResponseGramFromBasisBudget_polynomial b e f hP hW)).add (k 1)

private theorem binaryComputedFormsBudget_polynomial {ι : Type*} {input p : ι → ℕ}
    (a b c d e f j k l : ℕ) (hp : PolynomialResourceBound input p) :
    PolynomialResourceBound input (fun i => binaryComputedFormsBudget a b c d e f j k l (p i)) := by
  let nc := PolynomialResourceBound.constant input
  have hG := binaryResponseGramBudget_polynomial responseInverseScale a b c d e f hp
  have hW : PolynomialResourceBound input (fun i => responseSparseGramBitBound responseInverseScale j k (p i)) :=
    responseSparseGramBitBound_polynomial responseInverseScale j k hp
  have hF : PolynomialResourceBound input
      (fun i => binaryResponsePauliFormBudget (responseSparseGramBitBound responseInverseScale j k (p i)+l)) := by
    simp only [binaryResponsePauliFormBudget,binaryGaussianRatMatrixEntryBudget,BinaryRationalExpression.stepBudget,
      rationalInstructionBudget,binaryRationalNormalizeBudget]
    solve_polynomial_resource
  exact (hG.add ((nc 1296).mul (hF.add (nc 4)))).add (nc 2)

theorem binaryResponseCalibrationBudget_polynomial {ι : Type*} {input p w : ι → ℕ}
    (a b c d e f j k l h g : ℕ) (hp : PolynomialResourceBound input p) (hw : PolynomialResourceBound input w) :
    PolynomialResourceBound input (fun i => binaryResponseCalibrationBudget a b c d e f j k l h g (p i) (w i)) := by
  let nc := PolynomialResourceBound.constant input
  have hP := hp.add (nc 64)
  let W (i : ι) := w i+binaryComputedFormsWidth j k l (p i+64)
  let V (i : ι) := max (p i+3) 20+1
  have hW : PolynomialResourceBound input W := by
    simp only [W,binaryComputedFormsWidth,binaryResponsePauliFormWidth,responseSparseGramBitBound,responseCoreBasisBitBound,
      responseInverseSteps]
    solve_polynomial_resource
  have hV : PolynomialResourceBound input V := by
    unfold V
    solve_polynomial_resource
  have hLoop : PolynomialResourceBound input (fun i =>
      1+(p i+1)*(9*binaryCalibrationCoordinateBudget h (W i+V i) (p i+3)+9)) := by
    simp only [binaryCalibrationCoordinateBudget,BinaryRationalExpression.stepBudget,rationalInstructionBudget,binaryRationalNormalizeBudget]
    solve_polynomial_resource
  have hChart : PolynomialResourceBound input (fun i => 12*(21*BinaryRationalExpression.stepBudget (21*(V i+g+1)))) := by
    simp only [BinaryRationalExpression.stepBudget,rationalInstructionBudget,binaryRationalNormalizeBudget]
    solve_polynomial_resource
  exact (((binaryComputedFormsBudget_polynomial a b c d e f j k l hP).add hLoop).add hChart).add (nc 1)

theorem binaryReferenceSiteProgramBudget_polynomial {ι : Type*} {input w : ι → ℕ}
    (a c d e : ℕ) (hw : PolynomialResourceBound input w) :
    PolynomialResourceBound input (fun i => binaryReferenceSiteProgramBudget a c d e (w i)) := by
  simp only [binaryReferenceSiteProgramBudget,binaryCoreSiteTargetWidth,binaryReferenceSiteProgramWidth,
    binaryCoreCounterfieldTraceWidth,binaryCoreCounterfieldWidth,binaryCoreCounterfieldBudget,binaryCoreFieldMatrixWidth,
    binaryCoreFieldMatrixBudget,binaryGaussianRatPullbackWidth,binaryGaussianRatPullbackBudget,
    binaryGaussianRatMatrixEntryBudget,BinaryRationalExpression.stepBudget,rationalInstructionBudget,binaryRationalNormalizeBudget]
  solve_polynomial_resource

theorem binaryReferenceEdgeProgramBudget_polynomial {ι : Type*} {input p w : ι → ℕ}
    (a b c d e f j k l h g C a₀ c₀ d₀ e₀ z₀ : ℕ)
    (hp : PolynomialResourceBound input p) (hw : PolynomialResourceBound input w) :
    PolynomialResourceBound input (fun i =>
      binaryReferenceEdgeProgramBudget a b c d e f j k l h g C a₀ c₀ d₀ e₀ z₀ (p i) (w i)) := by
  let nc := PolynomialResourceBound.constant input
  have hT : PolynomialResourceBound input (fun i => 9*(3*BinaryRationalExpression.stepBudget (3*(w i+1)))) := by
    simp only [BinaryRationalExpression.stepBudget,rationalInstructionBudget,binaryRationalNormalizeBudget]
    solve_polynomial_resource
  have hCal := binaryResponseCalibrationBudget_polynomial a b c d e f j k l h g hp ((nc 3).mul (hw.add (nc 1)))
  have hSecond : PolynomialResourceBound input (fun i =>
      16*(1972*BinaryRationalExpression.stepBudget (986*(binaryReferenceEdgeProgramWidth C (p i) (w i)+1))+2)+1) := by
    simp only [binaryReferenceEdgeProgramWidth,BinaryRationalExpression.stepBudget,rationalInstructionBudget,
      binaryRationalNormalizeBudget]
    solve_polynomial_resource
  have hFinish : PolynomialResourceBound input (fun i => binaryReferenceEdgeFinishBudget a₀ c₀ d₀ e₀ z₀
      (w i+986*(binaryReferenceEdgeProgramWidth C (p i) (w i)+1))) := by
    simp only [binaryReferenceEdgeFinishBudget,binaryReferenceEdgeCounterfieldBudget,binaryReferenceEdgeFinishWidth,
      binaryReferenceEdgeProgramWidth,binaryCoreCounterfieldTraceWidth,binaryCoreCounterfieldWidth,binaryCoreCounterfieldBudget,
      binaryCoreFieldMatrixWidth,binaryCoreFieldMatrixBudget,binaryGaussianRatPullbackWidth,binaryGaussianRatPullbackBudget,
      binaryGaussianRatMatrixEntryBudget,BinaryRationalExpression.stepBudget,rationalInstructionBudget,binaryRationalNormalizeBudget]
    solve_polynomial_resource
  exact (((hT.add hCal).add hSecond).add hFinish).add (nc 13)

end QMA1D

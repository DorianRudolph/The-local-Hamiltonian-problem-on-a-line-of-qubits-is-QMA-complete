import QMA1D.BinaryPartICompiler
import QMA1D.PolynomialResourceBounds

/-! Polynomial domination of the complete Part I work budget. -/

namespace QMA1D

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem binaryPartISetupBudget_polynomial {ι : Type*} {input n w : ι → ℕ}
    (hn : PolynomialResourceBound input n) (hw : PolynomialResourceBound input w) :
    PolynomialResourceBound input (fun i => binaryPartISetupBudget (n i) (w i)) := by
  simp only [binaryPartISetupBudget,binaryPathSiteScaleBudget,binaryPathPerturbationSize,
    BinaryRationalExpression.stepBudget,rationalInstructionBudget,binaryRationalNormalizeBudget]
  solve_polynomial_resource

private theorem binarySiteBondTableBudget_polynomial {ι : Type*} {input w p c s : ι → ℕ} (a b : ℕ)
    (hw : PolynomialResourceBound input w) (hp : PolynomialResourceBound input p)
    (hc : PolynomialResourceBound input c) (hs : PolynomialResourceBound input s) :
    PolynomialResourceBound input (fun i => binarySiteBondTableBudget a b (w i) (p i) (c i) (s i)) := by
  simp only [
    binarySiteBondTableBudget,binarySiteScaledTableBudget,binarySiteScaledTableWidth,binarySiteTableSolveWidth,
    binarySiteTableMultiplyWidth,siteLeastSquaresWidth,binarySiteScaledMomentsWidth,
    binarySiteScaledMomentsBudget,binarySiteNormalizeMomentsWidth,binarySiteNormalizeMomentsBudget,
    binarySiteNormalizationOperandWidth,binarySitePortMomentsBudget,binarySitePortBudget,binarySitePortWidth,
    binarySiteWeightedMomentBudget,binarySiteWeightedMomentWidth,binaryWeightedMatrixSumBudget,binaryGaussianRatMatrixSumBudget,
    binarySiteOneMomentBudget,binarySiteOneMomentWidth,binaryGaussianRatPowerBudget,binaryGaussianRatPowerWidth,
    binaryGramInverseSqrtBudget,binaryGramInverseSqrtWidth,binaryGaussianRatPullbackWidth,binaryGaussianRatPullbackBudget,
    binaryLeastSquaresInverseBudget,binaryLeastSquaresIterateBudget,binaryPackGaussianWidth,binaryPackGaussianRectWidth,
    binaryPackGaussianBudget,binaryPackGaussianRectBudget,binaryNeumannLoopWidth,binaryNeumannStepBudget,binaryNewtonStepBudget,
    binaryGaussianDotWork,binaryPackedMatrixRationalBudget,binaryGaussianRatMatrixEntryBudget,binaryRationalSqrtDyadicBudget,
    BinaryRationalExpression.stepBudget,rationalInstructionBudget,binaryRationalNormalizeBudget]
  solve_polynomial_resource

private theorem binaryMediatorTableBudget_polynomial {ι : Type*} {input w : ι → ℕ} (c d e : ℕ)
    (hw : PolynomialResourceBound input w) :
    PolynomialResourceBound input (fun i => binaryMediatorTableBudget c d e (w i)) := by
  simp only [
    binaryMediatorTableBudget,binaryMediatorReadoutTableBudget,binaryMediatorPartitionBudget,binaryMediatorPartitionWidth,
    binaryCentralPartitionSize,binaryReadoutCorrectionBudget,binaryVandermondeSolveBudget,binaryLagrangeDenominatorWidth,
    binaryLagrangePolynomialBudget,binaryLinearMultiplyStepBudget,rationalVandermondeBits,
    BinaryRationalExpression.stepBudget,rationalInstructionBudget,binaryRationalNormalizeBudget]
  solve_polynomial_resource

private theorem binaryPhysicalPartIBudget_polynomial {ι : Type*} {input n w p : ι → ℕ}
    (hn : PolynomialResourceBound input n) (hw : PolynomialResourceBound input w) (hp : PolynomialResourceBound input p) :
    PolynomialResourceBound input (fun i =>
      xyzCoefficientCount (nPath (n i))*(XYZCoefficientExpressions.roundEntryBudget (p i) (w i)
        (binaryPathPhysicalExpressionSize (n i))+1)) := by
  simp only [
    XYZCoefficientExpressions.roundEntryBudget,binaryPathPhysicalExpressionSize,pathParentExpressionSize,
    mediatorSquareExpressionSize,rotatedLongitudinalExpressionSize,longitudinalExpressionsSize,mediatorPhysicalFieldExpressionSize,
    xyzCoefficientCount,nPath,BinaryRationalExpression.stepBudget,rationalInstructionBudget,binaryRationalNormalizeBudget]
  solve_polynomial_resource

theorem binaryPartIComputeBudget_polynomial {ι : Type*} (input : ι → ℕ) (p : PartIRationalParameters)
    (a₁ a₂ c₁ c₂ c₃ : ℕ) (n b w prec qBits uBits rBits : ι → ℕ)
    (hn : PolynomialResourceBound input n) (hb : PolynomialResourceBound input b) (hw : PolynomialResourceBound input w)
    (hPrec : PolynomialResourceBound input prec) (hQ : PolynomialResourceBound input qBits)
    (hU : PolynomialResourceBound input uBits) (hR : PolynomialResourceBound input rBits) :
    PolynomialResourceBound input (fun i => binaryPartIComputeBudget p (n i) (b i) (w i) a₁ a₂ c₁ c₂ c₃
      (prec i) (qBits i) (uBits i) (rBits i)) := by
  have hSetup := binaryPartISetupBudget_polynomial hn hb
  have hSite : PolynomialResourceBound input (fun i => binarySiteBondTableBudget a₁ a₂ (w i)
      (prec i+p.siteExtra) (siteContactPrecision (prec i+p.siteExtra) p.contactExtra) (p.siteStride*prec i)) := by
    apply binarySiteBondTableBudget_polynomial
    all_goals (try simp only [siteContactPrecision]); solve_polynomial_resource
  have hMed := binaryMediatorTableBudget_polynomial c₁ c₂ c₃ (hw.add hQ)
  have hPhys := binaryPhysicalPartIBudget_polynomial hn ((hw.add hQ).add hU) hR
  have hEdge := PolynomialResourceBound.sub (fun _ => 1) hn
  let k := PolynomialResourceBound.constant input
  have hSites := ((hEdge.mul hSite).add (hEdge.mul ((k 4096).add hn))).add (k 1)
  have hMediators := ((hEdge.mul hMed).add (hEdge.mul ((k medD).add hn))).add (k 1)
  exact ((((hSetup.add hSites).add hMediators).add hPhys).add (k 1))

def partIBinaryInputMeasure (x : PartIRationalSize) (w : ℕ) : ℕ := x.length+w+rationalInputBits x.length x.gap

theorem binaryPartICompute_polynomial_work (p : PartIRationalParameters) (hp : p.positiveScales) :
    ∃ c d : ℕ, ∀ (x : PartIRationalSize) (w : ℕ) (g : BinaryRational)
      (H : Fin (x.length-1) → Matrix (Fin 64) (Fin 64) BinaryGaussianRat),
      g.Canonical → g.value=x.gap → (∀ e i j, (H e i j).fits w) →
      (binaryPartICompute p x.length_ge g H).2≤c*(partIBinaryInputMeasure x w+1)^d := by
  obtain ⟨B,C,F,K,a₁,a₂,c₁,c₂,c₃,A,D,M,h⟩ := binaryPartICompute_spec p hp
  let input (i : PartIRationalSize × ℕ) := partIBinaryInputMeasure i.1 i.2
  let n (i : PartIRationalSize × ℕ) := i.1.length
  let w (i : PartIRationalSize × ℕ) := i.2
  let bits (i : PartIRationalSize × ℕ) := rationalInputBits i.1.length i.1.gap+1
  let b (i : PartIRationalSize × ℕ) := B*bits i
  let v (i : PartIRationalSize × ℕ) := C*bits i+w i
  let η (i : PartIRationalSize × ℕ) := i.1.gap/64
  let S (i : PartIRationalSize × ℕ) := rationalPathSiteScales (n i) p.siteDrive (η i)
  let prec (i : PartIRationalSize × ℕ) := rationalPathSiteBits (n i) (η i) (S i).1 (S i).2 p.sitePrecision
  let qBits (i : PartIRationalSize × ℕ) := siteLookupTableBitBound A D (F*bits i+w i) (prec i+p.siteExtra)
    (siteContactPrecision (prec i+p.siteExtra) p.contactExtra) (p.siteStride*prec i)
  let uBits (i : PartIRationalSize × ℕ) := rationalReadoutCorrectionBits medD (M*(F*bits i+w i+qBits i+1))
  let rBits (i : PartIRationalSize × ℕ) := sufficientDyadicBits 0 (η i/(xyzCoefficientCount (nPath (n i)) : ℚ))
  have hn : PolynomialResourceBound input n := PolynomialResourceBound.linear 1 (by intro i; unfold input n partIBinaryInputMeasure; omega)
  have hw : PolynomialResourceBound input w := PolynomialResourceBound.linear 1 (by intro i; unfold input w partIBinaryInputMeasure; omega)
  have hBits : PolynomialResourceBound input bits := PolynomialResourceBound.linear 1 (by intro i; unfold input bits partIBinaryInputMeasure; omega)
  have hb : PolynomialResourceBound input b := by unfold b; solve_polynomial_resource
  have hv : PolynomialResourceBound input v := by unfold v; solve_polynomial_resource
  obtain ⟨K₀,L₀,A₀,D₀,M₀,hPrecBits⟩ := partIRationalTables_bits p hp
  have hPrec : PolynomialResourceBound input prec :=
    ((PolynomialResourceBound.constant input L₀).mul hBits).of_le
      (fun i => (hPrecBits i.1 1 (fun _ => 0) (fun _ _ _ => GaussianRatFitsBits.zero)).1)
  have hQ : PolynomialResourceBound input qBits := by
    unfold qBits
    apply siteLookupTableBitBound_polynomial
    all_goals (try simp only [siteContactPrecision]); solve_polynomial_resource
  have hU : PolynomialResourceBound input uBits := by
    simp only [uBits,rationalReadoutCorrectionBits,rationalVandermondeBits]
    solve_polynomial_resource
  obtain ⟨k,hk⟩ := partIRationalOutputBits_linear
  have hR : PolynomialResourceBound input rBits := ((PolynomialResourceBound.constant input k).mul hBits).of_le (fun i => hk i.1)
  obtain ⟨c,d,hCost⟩ := binaryPartIComputeBudget_polynomial input p a₁ a₂ c₁ c₂ c₃ n b v prec qBits uBits rBits hn hb hv hPrec hQ hU hR
  refine ⟨c,d,?_⟩
  intro x width g H hg he hH
  have hBound := (h x width g H hg he hH).2.2.2.2.2
  exact hBound.trans (hCost (x,width))

end QMA1D

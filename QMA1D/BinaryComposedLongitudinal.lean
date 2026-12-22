import QMA1D.BinaryComposedReduction
import QMA1D.BinaryLongitudinalXYZResources
import QMA1D.RationalComposedLongitudinal

/-! Compose the binary reductions while retaining the fixed support of the longitudinal input. -/

namespace QMA1D

open Matrix BinaryRationalExpression

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def BinaryXYZChain.withoutLongitudinal {n : ℕ} (H : BinaryXYZChain n) : BinaryXYZChain n :=
  { H with field := fun i a => if a=.Z then binaryEncodeRational 0 else H.field i a }

theorem BinaryXYZChain.value_withoutLongitudinal {n : ℕ} (H : BinaryXYZChain n) :
    H.withoutLongitudinal.value=H.value.withoutLongitudinal := by
  have h (i : Fin n) (a : PauliAxis) :
      ((if a=.Z then binaryEncodeRational 0 else H.field i a) : BinaryRational).value=
        if a=.Z then 0 else (H.field i a).value := by
    by_cases ha : a=.Z <;> simp only [ha,ite_true,ite_false,binaryEncodeRational_exact]
  simp only [BinaryXYZChain.withoutLongitudinal,BinaryXYZChain.value,RationalXYZChain.withoutLongitudinal,h]

theorem BinaryXYZChain.coefficientsFit_withoutLongitudinal {n w : ℕ} (H : BinaryXYZChain n)
    (hw : 0<w) (h : H.coefficientsFit w) : H.withoutLongitudinal.coefficientsFit w := by
  refine ⟨h.1,fun i a => ?_⟩
  change ((if a=.Z then binaryEncodeRational 0 else H.field i a) : BinaryRational).Canonical ∧
    RatFitsBits w ((if a=.Z then binaryEncodeRational 0 else H.field i a) : BinaryRational).value
  by_cases ha : a=.Z
  · simp only [ha,ite_true,binaryEncodeRational_exact]
    refine ⟨binaryEncodeRational_canonical _,?_⟩
    exact ratFitsBits_mono hw (by unfold RatFitsBits; decide : RatFitsBits 1 (0:ℚ))
  · simpa only [ha,ite_false] using h.2 i a

def binaryComposeLongitudinalXYZ {n : ℕ} (p : PartIRationalParameters) (q : PartIILongitudinalParameters) (hn : 2≤n)
    (g a b : BinaryRational) (H : Fin (n-1) → Matrix (Fin 64) (Fin 64) BinaryGaussianRat) :
    BinaryFixedExchangeInstance (referenceChainLength (nPath n-1)) × ℕ :=
  let R := binaryPartINormalized p hn g a b H
  let X := R.1.chain.cast (pathSize_succ hn).symm
  let S := binaryPartIICompileXYZLongitudinal q.chart q.rotationBound q.rotationMinimum q.coefficientBound q.coefficientMinimum
    (binaryEncodeRational q.scale) R.1.gap X.withoutLongitudinal (fun i => X.field i .Z)
  let T := binaryPartIIThresholds (nPath n-1) (binaryEncodeRational (q.scale/2)) S.1.2 R.1.lower R.1.upper
  (⟨S.1.1,T.1.1,T.1.2⟩,R.2+S.2+T.2+3*(nPath n)+1)

def binaryComposeLongitudinalXYZBudget (q : PartIILongitudinalParameters) (a₀ d₀ a₁ d₁ a₂ d₂ c : ℕ)
    (i : PartIRationalSize × ℕ × ℕ) : ℕ :=
  let n := i.1.length
  let m := nPath n-1
  let u := i.2.2
  let s := partIBinaryInputMeasure i.1 i.2.1
  let V := a₁*(s+1)^d₁+u+3
  let W := c+binaryPartINormalizedWidth V
  let K := a₂*(m+W+q.rotationBound+q.rotationMinimum+q.coefficientBound+q.coefficientMinimum+1)^d₂
  a₀*(s+1)^d₀+binaryPartINormalizedExtraBudget n V+K+binaryPartIIThresholdsBudget m (m+91+W+K)+3*nPath n+1

theorem binaryComposeLongitudinalXYZBudget_polynomial (q : PartIILongitudinalParameters) (a₀ d₀ a₁ d₁ a₂ d₂ c : ℕ) :
    PolynomialResourceBound binaryComposeXYZSize (binaryComposeLongitudinalXYZBudget q a₀ d₀ a₁ d₁ a₂ d₂ c) := by
  let input := binaryComposeXYZSize
  have hn : PolynomialResourceBound input (fun i => i.1.length) :=
    PolynomialResourceBound.linear 1 (by intro i; unfold input binaryComposeXYZSize partIBinaryInputMeasure; omega)
  have hu : PolynomialResourceBound input (fun i => i.2.2) :=
    PolynomialResourceBound.linear 1 (by intro i; unfold input binaryComposeXYZSize; omega)
  have hs : PolynomialResourceBound input (fun i => partIBinaryInputMeasure i.1 i.2.1) :=
    PolynomialResourceBound.linear 1 (by intro i; unfold input binaryComposeXYZSize; omega)
  change PolynomialResourceBound input (fun i => binaryComposeLongitudinalXYZBudget q a₀ d₀ a₁ d₁ a₂ d₂ c i)
  simp only [binaryComposeLongitudinalXYZBudget,binaryPartINormalizedWidth,binaryPartINormalizedExtraBudget,
    binaryNormalizePathChainBudget,nPath,xyzCoefficientCount,binaryPartIIThresholdsBudget,
    stepBudget,rationalInstructionBudget,binaryRationalNormalizeBudget]
  solve_polynomial_resource

attribute [local irreducible] binaryPartINormalized binaryPartIICompileXYZLongitudinal binaryPartIIThresholds

theorem binaryComposeLongitudinalXYZ_spec (p : PartIRationalParameters) (hp : p.positiveScales) (q : PartIILongitudinalParameters) :
    ∃ c d : ℕ, ∀ (x : PartIRationalSize) (w u : ℕ) (g a b : BinaryRational)
      (H : Fin (x.length-1) → Matrix (Fin 64) (Fin 64) BinaryGaussianRat),
    g.Canonical → g.value=x.gap → b.value-a.value=x.gap →
    (a.Canonical ∧ RatFitsBits u a.value) → (b.Canonical ∧ RatFitsBits u b.value) →
    (∀ e i j, (H e i j).fits w) →
    let R := binaryComposeLongitudinalXYZ p q x.length_ge g a b H
    let Q := rationalComposeLongitudinalXYZ p q x.length_ge a.value b.value (fun e => (H e).map BinaryGaussianRat.value)
    R.1.chain.value=Q.1 ∧ (R.1.lower.value,R.1.upper.value)=Q.2 ∧
      R.1.lower.Canonical ∧ R.1.upper.Canonical ∧
      (∀ i a, (R.1.chain.field i a).Canonical) ∧ (∀ i a, (R.1.chain.exchange i a).Canonical) ∧
      R.2≤c*(binaryComposeXYZSize (x,w,u)+1)^d := by
  obtain ⟨a₀,d₀,hI⟩ := binaryPartICompute_polynomial_work p hp
  obtain ⟨a₁,d₁,hNorm⟩ := binaryPartINormalized_spec p hp
  obtain ⟨a₂,d₂,hPoly⟩ := binaryPartIICompileXYZLongitudinal_polynomial_work
  obtain ⟨A,B,C,D,E,F,G,hII⟩ := binaryPartIICompileXYZLongitudinal_spec
  obtain ⟨k,hConst⟩ := finiteRatEntryBits (![q.scale,q.scale/2] : Fin 2 → ℚ)
  obtain ⟨c,d,hCost⟩ := binaryComposeLongitudinalXYZBudget_polynomial q a₀ d₀ a₁ d₁ a₂ d₂ k
  refine ⟨c,d,?_⟩
  intro x w u g a b H hg hge hGap ha hb hH Out Q
  let n := x.length
  let m := nPath n-1
  let R := binaryPartINormalized p x.length_ge g a b H
  let P := partIRationalCompute p x.length_ge x.gap (fun e => (H e).map BinaryGaussianRat.value)
  let Y := partIRationalThresholds P.1 P.2 a.value b.value
  let X := R.1.chain.cast (pathSize_succ x.length_ge).symm
  let X₀ := (partIRationalNormalize P.1 P.2).cast (pathSize_succ x.length_ge).symm
  let K := binaryEncodeRational q.scale
  let K₀ := binaryEncodeRational (q.scale/2)
  let S := binaryPartIICompileXYZLongitudinal q.chart q.rotationBound q.rotationMinimum q.coefficientBound q.coefficientMinimum
    K R.1.gap X.withoutLongitudinal (fun i => X.field i .Z)
  let T := binaryPartIIThresholds m K₀ S.1.2 R.1.lower R.1.upper
  let s := partIBinaryInputMeasure x w
  let V := a₁*(s+1)^d₁+u+3
  let W := k+binaryPartINormalizedWidth V
  let Z := a₂*(m+W+q.rotationBound+q.rotationMinimum+q.coefficientBound+q.coefficientMinimum+1)^d₂
  let M := m+91+W+Z
  obtain ⟨hRe,hFit,hRa,hRb,hRg,hRC⟩ := hNorm x w u g a b H hg hge ha hb hH
  have hW : 0<W := by dsimp only [W,V,binaryPartINormalizedWidth]; omega
  have hVW : binaryPartINormalizedWidth V≤W := Nat.le_add_left ..
  have hX : X.coefficientsFit W :=
    BinaryXYZChain.coefficientsFit_mono (BinaryXYZChain.coefficientsFit_cast _ _ _ hFit) hVW
  have hXe : X.value=X₀ := by
    change (R.1.chain.cast (pathSize_succ x.length_ge).symm).value=_
    rw [BinaryXYZChain.value_cast,show R.1.chain.value=_ from hRe]
  have hK0 : K.Canonical ∧ RatFitsBits W K.value := ⟨binaryEncodeRational_canonical _,
    (binaryEncodeRational_exact _).symm ▸ ratFitsBits_mono (Nat.le_add_right ..) (hConst 0)⟩
  have hK1 : K₀.Canonical ∧ RatFitsBits W K₀.value := ⟨binaryEncodeRational_canonical _,
    (binaryEncodeRational_exact _).symm ▸ ratFitsBits_mono (Nat.le_add_right ..) (hConst 1)⟩
  have hg0 : R.1.gap.Canonical ∧ RatFitsBits W R.1.gap.value := ⟨hRg.1,ratFitsBits_mono hVW hRg.2.2⟩
  have hBg := BinaryXYZChain.coefficientsFit_withoutLongitudinal X hW hX
  have hu (i) := hX.2 i .Z
  obtain ⟨hSe,hSs,hSc,hS₀,hSj,hSf,_,_,_⟩ := hII q.chart q.rotationBound q.rotationMinimum q.coefficientBound q.coefficientMinimum
    W K R.1.gap X.withoutLongitudinal (fun i => X.field i .Z) hK0 hg0 hBg hu
  obtain ⟨hSC,hSw⟩ := hPoly q.chart q.rotationBound q.rotationMinimum q.coefficientBound q.coefficientMinimum
    W K R.1.gap X.withoutLongitudinal (fun i => X.field i .Z) hK0 hg0 hBg hu
  have hWM : W≤M := by dsimp only [M]; omega
  have hZM : Z≤M := by dsimp only [M]; omega
  have lift {z : BinaryRational} {width : ℕ} (h : z.Canonical ∧ RatFitsBits width z.value) (h' : width≤M) :
      z.Canonical ∧ RatFitsBits M z.value := ⟨h.1,ratFitsBits_mono h' h.2⟩
  obtain ⟨hTa,hTb,hTe,hTC⟩ := binaryPartIIThresholds_spec m M K₀ S.1.2 R.1.lower R.1.upper
    (by dsimp only [M]; omega) (lift hK1 hWM) (lift ⟨hSc,hSw⟩ hZM)
    (lift ⟨hRa.1,hRa.2.2⟩ (hVW.trans hWM)) (lift ⟨hRb.1,hRb.2.2⟩ (hVW.trans hWM))
  have hX' : X.withoutLongitudinal.value=X₀.withoutLongitudinal := by rw [BinaryXYZChain.value_withoutLongitudinal,hXe]
  have hZ' : (fun i => (X.field i .Z).value)=(fun i => X₀.field i .Z) :=
    congrArg (fun (Z : RationalXYZChain _) => fun i => Z.field i .Z) hXe
  have hD' : R.1.gap.value=Y.2-Y.1 := hRg.2.1
  have hS' : partIICompileXYZLongitudinal q.chart q.rotationBound q.rotationMinimum K.value R.1.gap.value
      q.coefficientBound q.coefficientMinimum X.withoutLongitudinal.value (fun i => (X.field i .Z).value)=
      partIICompileXYZLongitudinal q.chart q.rotationBound q.rotationMinimum q.scale (Y.2-Y.1)
        q.coefficientBound q.coefficientMinimum X₀.withoutLongitudinal (fun i => X₀.field i .Z) := by
    rw [show K.value=q.scale from binaryEncodeRational_exact _,hD',hX',hZ']
  refine ⟨?_,?_,hTa,hTb,hSf,hSj,?_⟩
  · change S.1.1.value=Q.1
    exact hSe.trans ((congrArg Prod.fst hS').trans (by simp only [Q,rationalComposeLongitudinalXYZ,hGap,P,Y,X₀]))
  · change (T.1.1.value,T.1.2.value)=Q.2
    refine hTe.trans ?_
    rw [show K₀.value=q.scale/2 from binaryEncodeRational_exact _,show S.1.2.value=_ from hSs,hS',
      show R.1.lower.value=Y.1 from hRa.2.1,show R.1.upper.value=Y.2 from hRb.2.1]
    simp only [Q,rationalComposeLongitudinalXYZ,hGap,m,n,P,Y,X₀]
  · have h₀ : (binaryPartICompute p x.length_ge g H).2≤a₀*(s+1)^d₀ := hI x w g H hg hge hH
    have h₁ : R.2≤_ := hRC.trans (Nat.add_le_add_right h₀ _)
    have h₂ : S.2≤Z := hSC
    have h₃ : T.2≤binaryPartIIThresholdsBudget m M := hTC
    change R.2+S.2+T.2+3*(nPath n)+1≤_
    exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃) _) 1).trans (hCost (x,w,u))

end QMA1D

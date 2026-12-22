import QMA1D.BinaryPartINormalized
import QMA1D.RationalComposedCompiler

/-! Compose the two charged binary reductions and set the final promise thresholds. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def BinaryXYZChain.cast {n n' : ℕ} (e : n=n') (Q : BinaryXYZChain n) : BinaryXYZChain n' := e ▸ Q

theorem BinaryXYZChain.value_cast {n n' : ℕ} (e : n=n') (Q : BinaryXYZChain n) :
    (Q.cast e).value=Q.value.cast e := by cases e; rfl

theorem BinaryXYZChain.coefficientsFit_cast {n n' : ℕ} (e : n=n') (Q : BinaryXYZChain n) (w : ℕ)
    (h : Q.coefficientsFit w) : (Q.cast e).coefficientsFit w := by cases e; exact h

theorem BinaryXYZChain.coefficientsFit_mono {n u v : ℕ} {Q : BinaryXYZChain n}
    (h : Q.coefficientsFit u) (hw : u≤v) : Q.coefficientsFit v :=
  ⟨fun i a => ⟨(h.1 i a).1,ratFitsBits_mono hw (h.1 i a).2⟩,
    fun i a => ⟨(h.2 i a).1,ratFitsBits_mono hw (h.2 i a).2⟩⟩

structure BinaryFixedExchangeInstance (n : ℕ) where
  chain : BinaryXYZChain n
  lower : BinaryRational
  upper : BinaryRational

def binaryComposeXYZ {n : ℕ} (p : PartIRationalParameters) (c : BinaryRational) (C p₀ : ℕ) (hn : 2≤n)
    (g a b : BinaryRational) (H : Fin (n-1) → Matrix (Fin 64) (Fin 64) BinaryGaussianRat) :
    BinaryFixedExchangeInstance (referenceChainLength (nPath n-1)) × ℕ :=
  let R := binaryPartINormalized p hn g a b H
  let Q := R.1.chain.cast (pathSize_succ hn).symm
  let S := binaryPartIICompileXYZ C p₀ c R.1.gap Q
  let T := binaryPartIIThresholds (nPath n-1) c S.1.2 R.1.lower R.1.upper
  (⟨S.1.1,T.1.1,T.1.2⟩,R.2+S.2+T.2+1)

def binaryComposeXYZSize (i : PartIRationalSize × ℕ × ℕ) : ℕ :=
  partIBinaryInputMeasure i.1 i.2.1+i.2.2

def binaryComposeXYZBudget (C p₀ a₀ d₀ a₁ d₁ a₂ d₂ : ℕ) (i : PartIRationalSize × ℕ × ℕ) : ℕ :=
  let n := i.1.length
  let m := nPath n-1
  let u := i.2.2
  let s := partIBinaryInputMeasure i.1 i.2.1
  let V := a₁*(s+1)^d₁+u+3
  let W := u+binaryPartINormalizedWidth V
  let Z := a₂*(m+W+C+p₀+1)^d₂
  a₀*(s+1)^d₀+binaryPartINormalizedExtraBudget n V+Z+binaryPartIIThresholdsBudget m (m+91+W+Z)+1

theorem binaryComposeXYZBudget_polynomial (C p₀ a₀ d₀ a₁ d₁ a₂ d₂ : ℕ) :
    PolynomialResourceBound binaryComposeXYZSize (binaryComposeXYZBudget C p₀ a₀ d₀ a₁ d₁ a₂ d₂) := by
  let input := binaryComposeXYZSize
  have hn : PolynomialResourceBound input (fun i => i.1.length) :=
    PolynomialResourceBound.linear 1 (by intro i; unfold input binaryComposeXYZSize partIBinaryInputMeasure; omega)
  have hu : PolynomialResourceBound input (fun i => i.2.2) :=
    PolynomialResourceBound.linear 1 (by intro i; unfold input binaryComposeXYZSize; omega)
  have hs : PolynomialResourceBound input (fun i => partIBinaryInputMeasure i.1 i.2.1) :=
    PolynomialResourceBound.linear 1 (by intro i; unfold input binaryComposeXYZSize; omega)
  change PolynomialResourceBound input (fun i => binaryComposeXYZBudget C p₀ a₀ d₀ a₁ d₁ a₂ d₂ i)
  simp only [binaryComposeXYZBudget,binaryPartINormalizedWidth,binaryPartINormalizedExtraBudget,
    binaryNormalizePathChainBudget,nPath,xyzCoefficientCount,binaryPartIIThresholdsBudget,
    BinaryRationalExpression.stepBudget,rationalInstructionBudget,binaryRationalNormalizeBudget]
  solve_polynomial_resource

attribute [local irreducible] binaryPartINormalized binaryPartIICompileXYZ binaryPartIIThresholds

theorem binaryComposeXYZ_spec (p : PartIRationalParameters) (hp : p.positiveScales) (C p₀ : ℕ) :
    ∃ c d : ℕ, ∀ (x : PartIRationalSize) (w u : ℕ) (k g a b : BinaryRational)
      (H : Fin (x.length-1) → Matrix (Fin 64) (Fin 64) BinaryGaussianRat),
    (k.Canonical ∧ RatFitsBits u k.value) → g.Canonical → g.value=x.gap → b.value-a.value=x.gap →
    (a.Canonical ∧ RatFitsBits u a.value) → (b.Canonical ∧ RatFitsBits u b.value) →
    (∀ e i j, (H e i j).fits w) →
    let R := binaryComposeXYZ p k C p₀ x.length_ge g a b H
    let Q := rationalComposeXYZ p k.value C p₀ x.length_ge a.value b.value (fun e => (H e).map BinaryGaussianRat.value)
    R.1.chain.value=Q.1 ∧ (R.1.lower.value,R.1.upper.value)=Q.2 ∧
      R.1.lower.Canonical ∧ R.1.upper.Canonical ∧
      (∀ i a, (R.1.chain.field i a).Canonical) ∧ (∀ i a, (R.1.chain.exchange i a).Canonical) ∧
      R.2≤c*(binaryComposeXYZSize (x,w,u)+1)^d := by
  obtain ⟨a₀,d₀,hI⟩ := binaryPartICompute_polynomial_work p hp
  obtain ⟨a₁,d₁,hNorm⟩ := binaryPartINormalized_spec p hp
  obtain ⟨a₂,d₂,hII⟩ := binaryPartIICompileXYZ_spec
  obtain ⟨c,d,hCost⟩ := binaryComposeXYZBudget_polynomial C p₀ a₀ d₀ a₁ d₁ a₂ d₂
  refine ⟨c,d,?_⟩
  intro x w u k g a b H hk hg hge hGap ha hb hH Out Q
  let n := x.length
  let m := nPath n-1
  let F := binaryPartINormalized p x.length_ge g a b H
  let P := partIRationalCompute p x.length_ge x.gap (fun e => (H e).map BinaryGaussianRat.value)
  let Y := partIRationalThresholds P.1 P.2 a.value b.value
  let K := F.1.chain.cast (pathSize_succ x.length_ge).symm
  let S := binaryPartIICompileXYZ C p₀ k F.1.gap K
  let T := binaryPartIIThresholds m k S.1.2 F.1.lower F.1.upper
  let s := partIBinaryInputMeasure x w
  let V := a₁*(s+1)^d₁+u+3
  let W := u+binaryPartINormalizedWidth V
  let Z := a₂*(m+W+C+p₀+1)^d₂
  let M := m+91+W+Z
  obtain ⟨hF,hFit,hFa,hFb,hFg,hFC⟩ := hNorm x w u g a b H hg hge ha hb hH
  have hW : 0<W := by dsimp only [W,V,binaryPartINormalizedWidth]; omega
  have huW : u≤W := Nat.le_add_right ..
  have hVW : binaryPartINormalizedWidth V≤W := Nat.le_add_left ..
  have hK : K.coefficientsFit W :=
    BinaryXYZChain.coefficientsFit_mono (BinaryXYZChain.coefficientsFit_cast _ _ _ hFit) hVW
  have hK' : K.value=(partIRationalNormalize P.1 P.2).cast (pathSize_succ x.length_ge).symm := by
    change (F.1.chain.cast (pathSize_succ x.length_ge).symm).value=_
    rw [BinaryXYZChain.value_cast,show F.1.chain.value=_ from hF]
  obtain ⟨hSe,hSs,hSc,hS₀,hSj,hSf,hSC,hSw⟩ := hII C p₀ W k F.1.gap K hW
    ⟨hk.1,ratFitsBits_mono huW hk.2⟩ ⟨hFg.1,ratFitsBits_mono hVW hFg.2.2⟩ hK
  have hLift {z : BinaryRational} {width : ℕ} (hz : z.Canonical ∧ RatFitsBits width z.value) (h : width≤M) :
      z.Canonical ∧ RatFitsBits M z.value := ⟨hz.1,ratFitsBits_mono h hz.2⟩
  have hWM : W≤M := by dsimp only [M]; omega
  have hZM : Z≤M := by dsimp only [M]; omega
  obtain ⟨hTa,hTb,hTe,hTC⟩ := binaryPartIIThresholds_spec m M k S.1.2 F.1.lower F.1.upper
    (by dsimp only [M]; omega) (hLift hk (huW.trans hWM)) (hLift ⟨hSc,hSw⟩ hZM)
    (hLift ⟨hFa.1,hFa.2.2⟩ (hVW.trans hWM)) (hLift ⟨hFb.1,hFb.2.2⟩ (hVW.trans hWM))
  have hKQ : partIICompileXYZ k.value F.1.gap.value C p₀ K.value=
      partIICompileXYZ k.value (Y.2-Y.1) C p₀ ((partIRationalNormalize P.1 P.2).cast (pathSize_succ x.length_ge).symm) := by
    rw [hK',show F.1.gap.value=Y.2-Y.1 from hFg.2.1]
  refine ⟨?_,?_,hTa,hTb,hSf,hSj,?_⟩
  · change S.1.1.value=Q.1
    exact hSe.trans ((congrArg Prod.fst hKQ).trans (by simp only [Q,rationalComposeXYZ,hGap,P,Y]))
  · change (T.1.1.value,T.1.2.value)=Q.2
    refine hTe.trans ?_
    rw [show S.1.2.value=_ from hSs,hKQ,show F.1.lower.value=Y.1 from hFa.2.1,show F.1.upper.value=Y.2 from hFb.2.1]
    simp only [Q,rationalComposeXYZ,hGap,m,n,P,Y]
  · have h₀ : (binaryPartICompute p x.length_ge g H).2≤a₀*(s+1)^d₀ := hI x w g H hg hge hH
    have h₁ : F.2≤_ := hFC.trans (Nat.add_le_add_right h₀ _)
    have h₂ : S.2≤Z := hSC
    have h₃ : T.2≤binaryPartIIThresholdsBudget m M := hTC
    change F.2+S.2+T.2+1≤_
    exact (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃) 1).trans (hCost (x,w,u))

end QMA1D

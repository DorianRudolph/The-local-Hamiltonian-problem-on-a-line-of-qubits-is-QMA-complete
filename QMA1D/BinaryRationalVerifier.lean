import QMA1D.BinaryVerifierInputRounding
import QMA1D.BinarySamplerSetup
import QMA1D.PolynomialResourceBounds

/-! Compile a uniform measured-gate verifier from the rational fixed-exchange instance. -/

namespace QMA1D

open Matrix BinaryRationalExpression

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure BinaryRationalVerifier (n : ℕ) where
  grid : ℕ
  chain : BinaryXYZChain n
  lower : BinaryRational
  upper : BinaryRational
  sampler : BinarySamplerSetup

def binaryRationalVerifier {n : ℕ} (H : BinaryXYZChain n) (a b : BinaryRational) : BinaryRationalVerifier n × ℕ :=
  let e := (binaryVerifierPrecisionExpression a b (binaryEncodeRational (n+1 : ℚ))).runSufficientBits
  let R := binaryRoundVerifierFields H e.1
  let y := (binaryVerifierInputThresholdExpression a b false).run
  let z := (binaryVerifierInputThresholdExpression a b true).run
  let S := binarySamplerSetup R.1 e.1 y.1 z.1
  (⟨e.1,R.1,y.1,z.1,S.1⟩,e.2+R.2+y.2+z.2+S.2+n+6)

def binaryRationalVerifierWidth (w n p : ℕ) : ℕ :=
  let W := w+n+5
  w+2*p+2+10*(W+1)

def binaryRationalVerifierBudget (w n p : ℕ) : ℕ :=
  let W := w+n+5
  9*stepBudget (9*(W+1))+9*(W+1)+1+
    (n*(3*(4*rationalInstructionBudget 2 (w+2*p+2)+2*p+11))+1)+
    2*(10*stepBudget (10*(W+1)))+
    binarySamplerSetupBudget n p (binaryRationalVerifierWidth w n p)+n+6

attribute [local irreducible] binaryRoundVerifierFields binarySamplerSetup binaryVerifierPrecisionExpression
  binaryVerifierInputThresholdExpression

theorem binaryRationalVerifier_spec {n : ℕ} (H : BinaryXYZChain n) (a b : BinaryRational) (w : ℕ)
    (hS : H.scalar.Canonical ∧ RatFitsBits w H.scalar.value) (hH : H.coefficientsFit w)
    (ha : a.Canonical ∧ RatFitsBits w a.value) (hb : b.Canonical ∧ RatFitsBits w b.value) :
    let R := binaryRationalVerifier H a b
    let p := verifierInputPrecision n a.value b.value
    let Q := H.value.roundVerifierFields p
    let T := verifierInputThresholds a.value b.value
    let M := Q.onMesh p
    let k := dyadicVerifierSamplingBits M.coefficientList
    let L : ℚ := (2 : ℚ)^k/(2 : ℚ)^p
    let m := dyadicVerifierRounds L T.1 T.2
    R.1.grid=p ∧ R.1.chain.value=Q ∧ R.1.lower.value=T.1 ∧ R.1.upper.value=T.2 ∧
    R.1.sampler.numerators.map BinaryInteger.value=M.coefficientList ∧
    R.1.sampler.coinBits=k ∧ R.1.sampler.rounds=m ∧ R.1.sampler.threshold=dyadicVerifierThreshold m L T.1 T.2 ∧
    p≤9*(w+n+6) ∧ R.2≤binaryRationalVerifierBudget w n p := by
  intro Out p Q T M k L m
  let N := binaryEncodeRational (n+1 : ℚ)
  let e := (binaryVerifierPrecisionExpression a b N).runSufficientBits
  let R := binaryRoundVerifierFields H e.1
  let y := (binaryVerifierInputThresholdExpression a b false).run
  let z := (binaryVerifierInputThresholdExpression a b true).run
  let S := binarySamplerSetup R.1 e.1 y.1 z.1
  let W := w+n+5
  let V := binaryRationalVerifierWidth w n p
  have hwW : w≤W := by dsimp only [W]; omega
  have hW : 5≤W := by dsimp only [W]; omega
  have hN : N.Canonical ∧ RatFitsBits W N.value := ⟨binaryEncodeRational_canonical _,by
    rw [show N.value=(n+1 : ℚ) from binaryEncodeRational_exact _]
    have h := ratFitsBits_natCast (n+1) ((show n+1≤W by dsimp only [W]; omega).trans_lt Nat.lt_two_pow_self) (by omega)
    exact_mod_cast h⟩
  have hA : a.Canonical ∧ RatFitsBits W a.value := ⟨ha.1,ratFitsBits_mono hwW ha.2⟩
  have hB : b.Canonical ∧ RatFitsBits W b.value := ⟨hb.1,ratFitsBits_mono hwW hb.2⟩
  obtain ⟨he,hp,hEC⟩ := binaryVerifierPrecisionExpression_spec a b N n W hW hA hB hN (binaryEncodeRational_exact _)
  have hGrid : e.1=p := he
  obtain ⟨hRe,hRF,hRS,hRC⟩ := binaryRoundVerifierFields_spec H e.1 w hH
  obtain ⟨hyc,hye,hyF,hyC⟩ := binaryVerifierInputThresholdExpression_spec a b false W (by omega) hA hB
  obtain ⟨hzc,hze,hzF,hzC⟩ := binaryVerifierInputThresholdExpression_spec a b true W (by omega) hA hB
  have hy : y.1.value=T.1 := hye
  have hz : z.1.value=T.2 := hze
  have hQ : R.1.value=Q := hRe.trans (congrArg (H.value.roundVerifierFields) hGrid)
  have hwV : w≤V := by dsimp only [V,binaryRationalVerifierWidth]; omega
  have hQF : R.1.coefficientsFit V := by
    have h : R.1.coefficientsFit (w+2*e.1+2) := hRF
    have hL : w+2*e.1+2≤V := by rw [hGrid]; exact Nat.le_add_right ..
    exact ⟨fun i a => ⟨(h.1 i a).1,ratFitsBits_mono hL (h.1 i a).2⟩,
      fun i a => ⟨(h.2 i a).1,ratFitsBits_mono hL (h.2 i a).2⟩⟩
  have hQV : R.1.scalar.Canonical ∧ RatFitsBits V R.1.scalar.value := by
    rw [show R.1.scalar=H.scalar from hRS]
    exact ⟨hS.1,ratFitsBits_mono hwV hS.2⟩
  have hY : y.1.Canonical ∧ RatFitsBits V y.1.value := ⟨hyc,ratFitsBits_mono (Nat.le_add_left ..) hyF⟩
  have hZ : z.1.Canonical ∧ RatFitsBits V z.1.value := ⟨hzc,ratFitsBits_mono (Nat.le_add_left ..) hzF⟩
  obtain ⟨hSe,hSk,hSr,hSt,hSC⟩ := binarySamplerSetup_spec R.1 e.1 V y.1 z.1 hQV hQF hY hZ
  have hSM : R.1.value.onMesh e.1=M := by rw [hQ,hGrid]
  have hSK : S.1.coinBits=k := hSk.trans (congrArg (fun M => dyadicVerifierSamplingBits (DyadicXYZChain.coefficientList M)) hSM)
  refine ⟨hGrid,hQ,hy,hz,hSe.trans (congrArg DyadicXYZChain.coefficientList hSM),hSK,?_,?_,?_,?_⟩
  · have h : S.1.rounds=_ := hSr
    rw [hSM,hGrid,hy,hz] at h
    exact h
  · have h : S.1.threshold=_ := hSt
    rw [hSM,hGrid,hy,hz] at h
    exact h
  · simpa only [← hGrid,W,Nat.add_assoc] using hp
  · have h₀ : e.2≤9*stepBudget (9*(W+1))+9*(W+1)+1 := hEC
    have h₁ : R.2≤n*(3*(4*rationalInstructionBudget 2 (w+2*p+2)+2*p+11))+1 := by
      change R.2≤_ at hRC
      rwa [hGrid] at hRC
    have h₂ : y.2≤10*stepBudget (10*(W+1)) := hyC
    have h₃ : z.2≤10*stepBudget (10*(W+1)) := hzC
    have h₄ : S.2≤binarySamplerSetupBudget n p V := by
      change S.2≤binarySamplerSetupBudget n e.1 V at hSC
      rwa [hGrid] at hSC
    change e.2+R.2+y.2+z.2+S.2+n+6≤_
    simp only [binaryRationalVerifierBudget]
    dsimp only [W,V] at h₀ h₂ h₃ h₄
    omega

theorem binaryRationalVerifier_polynomial_work :
    ∃ c d : ℕ, ∀ {n : ℕ} (H : BinaryXYZChain n) (a b : BinaryRational) (w : ℕ),
    (H.scalar.Canonical ∧ RatFitsBits w H.scalar.value) → H.coefficientsFit w →
    (a.Canonical ∧ RatFitsBits w a.value) → (b.Canonical ∧ RatFitsBits w b.value) →
    (binaryRationalVerifier H a b).2≤c*(n+w+1)^d := by
  let I := { x : ℕ × ℕ × ℕ // x.2.2≤9*(x.2.1+x.1+6) }
  let input (i : I) := i.val.1+i.val.2.1
  let n (i : I) := i.val.1
  let w (i : I) := i.val.2.1
  let p (i : I) := i.val.2.2
  have hn : PolynomialResourceBound input n :=
    PolynomialResourceBound.linear 1 (by intro i; unfold input n; omega)
  have hw : PolynomialResourceBound input w :=
    PolynomialResourceBound.linear 1 (by intro i; unfold input w; omega)
  have hp' : PolynomialResourceBound input (fun i => 9*(w i+n i+6)) := by solve_polynomial_resource
  have hp : PolynomialResourceBound input p := hp'.of_le Subtype.property
  have hC : PolynomialResourceBound input (fun i => binaryRationalVerifierBudget (w i) (n i) (p i)) := by
    simp only [binaryRationalVerifierBudget,binaryRationalVerifierWidth,binarySamplerSetupBudget,binarySamplerCoefficientsBudget,
      binarySamplerCountBudget,xyzPauliTermCount,stepBudget,rationalInstructionBudget,binaryRationalNormalizeBudget]
    solve_polynomial_resource
  obtain ⟨c,d,hCost⟩ := hC
  refine ⟨c,d,?_⟩
  intro n H a b w hS hH ha hb
  have h := binaryRationalVerifier_spec H a b w hS hH ha hb
  let i : I := ⟨(n,w,verifierInputPrecision n a.value b.value),h.2.2.2.2.2.2.2.2.1⟩
  exact h.2.2.2.2.2.2.2.2.2.trans (hCost i)

end QMA1D

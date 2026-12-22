import QMA1D.BinaryRationalVerifier
import QMA1D.BinaryPreparedMeasurement

/-! Polynomial work for an individual trial using the verifier's stored coefficients. -/

namespace QMA1D

set_option maxHeartbeats 500000

private theorem binarySamplerSetup_numeratorWidth {n : ℕ} (H : BinaryXYZChain n) (p w : ℕ) (a b : BinaryRational)
    (hS : H.scalar.Canonical ∧ RatFitsBits w H.scalar.value) (hH : H.coefficientsFit w) :
    ∀ z ∈ (binarySamplerSetup H p a b).1.numerators, z.magnitude.length ≤ 4 * (w + p + 2) :=
  (binarySamplerCoefficients_spec H p w hS hH).2.2.1

def binaryRationalVerifierNumeratorWidth (n w : ℕ) : ℕ := 4 * (w + 27 * (w + n + 6) + 4)

theorem binaryRationalVerifier_numeratorWidth {n : ℕ} (H : BinaryXYZChain n) (a b : BinaryRational) (w : ℕ)
    (hS : H.scalar.Canonical ∧ RatFitsBits w H.scalar.value) (hH : H.coefficientsFit w)
    (ha : a.Canonical ∧ RatFitsBits w a.value) (hb : b.Canonical ∧ RatFitsBits w b.value) :
    ∀ z ∈ (binaryRationalVerifier H a b).1.sampler.numerators,
      z.magnitude.length ≤ binaryRationalVerifierNumeratorWidth n w := by
  let e := (binaryVerifierPrecisionExpression a b (binaryEncodeRational (n+1 : ℚ))).runSufficientBits
  let R := binaryRoundVerifierFields H e.1
  let y := (binaryVerifierInputThresholdExpression a b false).run
  let z := (binaryVerifierInputThresholdExpression a b true).run
  let W := w + 2 * e.1 + 2
  have hg : e.1 = verifierInputPrecision n a.value b.value := (binaryRationalVerifier_spec H a b w hS hH ha hb).1
  have hP : verifierInputPrecision n a.value b.value ≤ 9 * (w+n+6) :=
    (binaryRationalVerifier_spec H a b w hS hH ha hb).2.2.2.2.2.2.2.2.1
  obtain ⟨_,hFit,hScalar,_⟩ := binaryRoundVerifierFields_spec H e.1 w hH
  have hSR : R.1.scalar.Canonical ∧ RatFitsBits W R.1.scalar.value := by
    rw [show R.1.scalar=H.scalar from hScalar]
    exact ⟨hS.1,ratFitsBits_mono (by unfold W; omega) hS.2⟩
  intro u hu
  change u ∈ (binarySamplerSetup R.1 e.1 y.1 z.1).1.numerators at hu
  have hU := binarySamplerSetup_numeratorWidth R.1 e.1 W y.1 z.1 hSR hFit u hu
  refine hU.trans ?_
  unfold binaryRationalVerifierNumeratorWidth W
  omega

theorem binaryRationalVerifier_trial {n : ℕ} (H : BinaryXYZChain n) (a b : BinaryRational) (w : ℕ)
    (hS : H.scalar.Canonical ∧ RatFitsBits w H.scalar.value) (hH : H.coefficientsFit w)
    (ha : a.Canonical ∧ RatFitsBits w a.value) (hb : b.Canonical ∧ RatFitsBits w b.value) :
    let R := (binaryRationalVerifier H a b).1
    let M := R.chain.value.onMesh R.grid
    let W := binaryRationalVerifierNumeratorWidth n w
    ∀ x : Fin (2 ^ dyadicVerifierSamplingBits M.coefficientList),
      let S := binaryPreparedMeasurement (n := n) R.sampler.numerators (binaryWordLE R.sampler.coinBits x.val)
      S.1=M.measurementCommand x ∧ S.2≤1+xyzPauliTermCount n*(8*max W R.sampler.coinBits+9)+W+3 := by
  intro R M W x S
  obtain ⟨he,hQ,_,_,hZ,hK,_,_,_,_⟩ := binaryRationalVerifier_spec H a b w hS hH ha hb
  let e := verifierInputPrecision n a.value b.value
  have hM : M=(H.value.roundVerifierFields e).onMesh e := by
    change R.chain.value.onMesh R.grid=_
    rw [show R.chain.value=H.value.roundVerifierFields e from hQ,show R.grid=e from he]
  have hz : R.sampler.numerators.map BinaryInteger.value=M.coefficientList := by rw [hM]; exact hZ
  have hk : R.sampler.coinBits=dyadicVerifierSamplingBits M.coefficientList := by rw [hM]; exact hK
  change (binaryPreparedMeasurement (n := n) R.sampler.numerators (binaryWordLE R.sampler.coinBits x.val)).1=_ ∧ _
  simp only [S,hk]
  exact binaryPreparedMeasurement_exact M R.sampler.numerators hz x W (binaryRationalVerifier_numeratorWidth H a b w hS hH ha hb)

end QMA1D

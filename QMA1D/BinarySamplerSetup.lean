import QMA1D.BinarySamplerCoefficients
import QMA1D.XYZMeasuredVerifierSize

/-! Compute the sampling parameters directly from the encoded dyadic instance. -/

namespace QMA1D

open BinaryRationalExpression

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def binaryReadNatural (q : BinaryRational) : ℕ := binaryValueLE q.numerator.magnitude

theorem binaryReadNatural_exact (q : BinaryRational) (n : ℕ) (hc : q.Canonical) (he : q.value=(n : ℚ)) :
    binaryReadNatural q=n := by
  have h := BinaryRational.numerator_value_of_intCast hc (n : ℤ) (by exact_mod_cast he)
  have hNat : q.numerator.value.natAbs=n := by rw [h,Int.natAbs_natCast]
  unfold binaryReadNatural
  rw [← hNat]
  unfold BinaryInteger.value
  split <;> simp

structure BinarySamplerSetup where
  numerators : List BinaryInteger
  coinBits : ℕ
  rounds : ℕ
  threshold : ℕ

def binarySamplerSetup {n : ℕ} (H : BinaryXYZChain n) (p : ℕ) (a b : BinaryRational) : BinarySamplerSetup × ℕ :=
  let Z := binarySamplerCoefficients H p
  let k := binarySamplerCount Z.1
  let L := binarySamplerNormalization k.1 p
  let m := binaryVerifierRounds L.1 a b
  let T := (verifierThresholdExpression m.1 L.1 a b).runCeil
  let w := m.1.numerator.magnitude.length
  let t := T.1.numerator.magnitude.length
  (⟨Z.1,k.1,binaryReadNatural m.1,binaryReadNatural T.1⟩,Z.2+k.2+L.2+m.2+T.2+w*w+t*t+1)

def binarySamplerSetupBudget (n p w : ℕ) : ℕ :=
  let b := 4*(w+p+2)
  let k := 1+xyzPauliTermCount n*(b+2)
  let v := 4*(k+p+2)
  let V := w+v+2
  let M := 22*(V+1)
  let W := V+M+2
  let T := 24*(W+1)
  binarySamplerCoefficientsBudget n p w+binarySamplerCountBudget (xyzPauliTermCount n) b+
    (4*stepBudget v+k+p+4)+(22*stepBudget M+2*rationalInstructionBudget 0 M+6)+
    (24*stepBudget T+rationalInstructionBudget 0 T+5)+(M+2)*(M+2)+T*T+1

private theorem instructionBudget_mono (r : ℕ) {u v : ℕ} (h : u≤v) :
    rationalInstructionBudget r u≤rationalInstructionBudget r v := by
  unfold rationalInstructionBudget binaryRationalNormalizeBudget
  gcongr

private theorem stepBudget_mono {u v : ℕ} (h : u≤v) : stepBudget u≤stepBudget v := by
  unfold stepBudget
  exact Nat.add_le_add_right (Nat.add_le_add (instructionBudget_mono _ h) (Nat.mul_le_mul_left 2 h)) 5

attribute [local irreducible] binarySamplerCoefficients binarySamplerCount binarySamplerNormalization
  binaryVerifierRounds verifierThresholdExpression

theorem binarySamplerSetup_spec {n : ℕ} (H : BinaryXYZChain n) (p w : ℕ) (a b : BinaryRational)
    (hS : H.scalar.Canonical ∧ RatFitsBits w H.scalar.value) (hH : H.coefficientsFit w)
    (ha : a.Canonical ∧ RatFitsBits w a.value) (hb : b.Canonical ∧ RatFitsBits w b.value) :
    let M := H.value.onMesh p
    let k := dyadicVerifierSamplingBits M.coefficientList
    let L : ℚ := (2 : ℚ)^k/(2 : ℚ)^p
    let m := dyadicVerifierRounds L a.value b.value
    let R := binarySamplerSetup H p a b
    R.1.numerators.map BinaryInteger.value=M.coefficientList ∧ R.1.coinBits=k ∧ R.1.rounds=m ∧
      R.1.threshold=dyadicVerifierThreshold m L a.value b.value ∧ R.2≤binarySamplerSetupBudget n p w := by
  intro M k L m Out
  let Z := binarySamplerCoefficients H p
  let K := binarySamplerCount Z.1
  let Q := binarySamplerNormalization K.1 p
  let R := binaryVerifierRounds Q.1 a b
  let T := (verifierThresholdExpression R.1 Q.1 a b).runCeil
  let bW := 4*(w+p+2)
  let kW := 1+xyzPauliTermCount n*(bW+2)
  let v := 4*(kW+p+2)
  let V := w+v+2
  let mW := 22*(V+1)
  let W := V+mW+2
  let tW := 24*(W+1)
  obtain ⟨hZ,hLen,hZF,hZC⟩ := binarySamplerCoefficients_spec H p w hS hH
  obtain ⟨hKe,hKF,hKC⟩ := binarySamplerCount_spec Z.1 bW hZF
  have hk : K.1=k := hKe.trans (congrArg dyadicVerifierSamplingBits hZ)
  have hK : K.1≤kW := by
    change K.1≤1+Z.1.length*(bW+2) at hKF
    rwa [hLen] at hKF
  obtain ⟨hQc,hQe,hQF,hQC⟩ := binarySamplerNormalization_spec K.1 p
  have hQ : Q.1.value=L := hQe.trans (by rw [hk])
  have hV : 2≤V := by dsimp only [V]; omega
  have hvV : v≤V := by dsimp only [V]; omega
  have hQV : Q.1.Canonical ∧ RatFitsBits V Q.1.value := ⟨hQc,ratFitsBits_mono
    ((Nat.mul_le_mul_left 4 (show K.1+p+1+1≤kW+p+2 by omega)).trans hvV) hQF⟩
  have hLift {x : BinaryRational} {r s : ℕ} (h : x.Canonical ∧ RatFitsBits r x.value) (h' : r≤s) :
      x.Canonical ∧ RatFitsBits s x.value := ⟨h.1,ratFitsBits_mono h' h.2⟩
  have hwV : w≤V := by dsimp only [V]; omega
  obtain ⟨hRc,hRe⟩ := binaryVerifierRounds_exact Q.1 a b V hV hQV (hLift ha hwV) (hLift hb hwV)
  have hRF := binaryVerifierRounds_bits Q.1 a b V hV hQV (hLift ha hwV) (hLift hb hwV)
  have hRe' : R.1.value=(m : ℚ) := hRe.trans (by rw [hQ])
  have hR : R.1.Canonical ∧ RatFitsBits W R.1.value := ⟨hRc,ratFitsBits_mono
    (by dsimp only [W]; omega : mW+2≤W) hRF⟩
  have hVW : V≤W := by dsimp only [W]; omega
  obtain ⟨hTc,hTe⟩ := binaryVerifierThreshold_exact R.1 Q.1 a b m W (hV.trans hVW) hR hRe'
    (hLift hQV hVW) (hLift ha (hwV.trans hVW)) (hLift hb (hwV.trans hVW))
  have hTe' : T.1.value=(dyadicVerifierThreshold m L a.value b.value : ℚ) := hTe.trans (by rw [hQ])
  refine ⟨hZ,hk,binaryReadNatural_exact _ _ hRc hRe',binaryReadNatural_exact _ _ hTc hTe',?_⟩
  have hZC' : Z.2≤binarySamplerCoefficientsBudget n p w := hZC
  have hKC' : K.2≤binarySamplerCountBudget (xyzPauliTermCount n) bW := by
    change K.2≤binarySamplerCountBudget Z.1.length bW at hKC
    rwa [hLen] at hKC
  have hQPrice : Q.2≤4*stepBudget v+kW+p+4 := by
    have hC : Q.2≤4*stepBudget (4*(K.1+p+1+1))+K.1+p+4 := hQC
    have h : 4*(K.1+p+1+1)≤v := Nat.mul_le_mul_left 4 (show K.1+p+1+1≤kW+p+2 by omega)
    exact hC.trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add (Nat.mul_le_mul_left 4 (stepBudget_mono h)) hK) p) 4)
  have hRC := binaryVerifierRounds_cost Q.1 a b V hV hQV (hLift ha hwV) (hLift hb hwV)
  have hRC' : R.2≤22*stepBudget mW+2*rationalInstructionBudget 0 mW+6 := hRC
  have hTC := binaryVerifierThreshold_cost R.1 Q.1 a b W (hV.trans hVW) hR
    (hLift hQV hVW) (hLift ha (hwV.trans hVW)) (hLift hb (hwV.trans hVW))
  have hTC' : T.2≤24*stepBudget tW+rationalInstructionBudget 0 tW+5 := hTC
  have hTF := binaryVerifierThreshold_bits R.1 Q.1 a b W (hV.trans hVW) hR
    (hLift hQV hVW) (hLift ha (hwV.trans hVW)) (hLift hb (hwV.trans hVW))
  have hRL : R.1.numerator.magnitude.length≤mW+2 := (BinaryRational.fits_of_canonical hRc hRF).1
  have hTL : T.1.numerator.magnitude.length≤tW := (BinaryRational.fits_of_canonical hTc hTF).1
  change Z.2+K.2+Q.2+R.2+T.2+R.1.numerator.magnitude.length*R.1.numerator.magnitude.length+
    T.1.numerator.magnitude.length*T.1.numerator.magnitude.length+1≤_
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add hZC' hKC') hQPrice) hRC') hTC') (Nat.mul_le_mul hRL hRL))
    (Nat.mul_le_mul hTL hTL)) 1

end QMA1D

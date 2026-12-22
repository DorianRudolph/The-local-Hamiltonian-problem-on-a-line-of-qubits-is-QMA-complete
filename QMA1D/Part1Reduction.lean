import QMA1D.RationalOutputBits
import QMA1D.RationalPartISupport
import QMA1D.RationalTotalBits
import QMA1D.BinaryPartIPolynomial

/-! Quantitative eight-level-chain reduction for Part I. -/

namespace QMA1D.Part1


set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- Every bond, including zero bonds, is represented by its complete rational matrix. -/
structure EightLevelChain (n : ℕ) where
  bond : Fin (n - 1) → Matrix (Fin 64) (Fin 64) GaussianRat
  hermitian : ∀ e, ((bond e).map gaussianRatComplex).IsHermitian
  norm_le_one : ∀ e, opNorm ((bond e).map gaussianRatComplex) ≤ 1

private noncomputable def EightLevelChain.hnn {n : ℕ} (K : EightLevelChain n)
    (hn : 2 ≤ n) (δ : ℚ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) : HNNInput where
  n := n
  hn := hn
  bond e := (K.bond e).map gaussianRatComplex
  bond_herm := K.hermitian
  bond_norm := K.norm_le_one
  a := 0
  b := δ
  hδ_pos := by simpa only [sub_zero] using Rat.cast_pos.mpr hδ
  hδ_le := by
    rw [sub_zero]
    exact_mod_cast hδ₁

noncomputable def EightLevelChain.groundEnergy {n : ℕ} (K : EightLevelChain n) (hn : 2 ≤ n) : ℝ :=
  Emin (K.hnn hn 1 zero_lt_one le_rfl).totalHamiltonian

/-- Use an inverse power of two within a factor of two of the given precision.
Its width depends on the inverse precision, even for long encodings of the
input rational. The scalar is returned separately from the couplings and fields. -/
def reduceChain {n : ℕ} (params : PartIRationalParameters) (hn : 2 ≤ n)
    (K : EightLevelChain n) (δ : ℚ) : RationalXYZChain (nPath n) × ℚ :=
  let Q := (partIRationalCompute params hn (floorDyadicScale δ) K.bond).1
  (Q.scalarless, Q.scalar)

def IsDyadic (q : ℚ) : Prop := ∃ m : ℤ, ∃ d : ℕ, q = (m : ℚ) / 2^d

private theorem logarithmicGapWidth {n : ℕ} (hn : 2 ≤ n) {δ : ℚ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    rationalInputBits n (floorDyadicScale δ) ≤ ceilDyadicExponent ((n : ℚ) / δ) := by
  let k := ceilDyadicExponent ((n : ℚ) / δ)
  let d := ceilDyadicExponent (1 / δ)
  have hn₁ : (1 : ℚ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnδ : (n : ℚ) ≤ (n : ℚ) / δ := (le_div_iff₀ hδ).mpr (mul_le_of_le_one_right (by positivity) hδ₁)
  have hpow : (n : ℚ) / δ ≤ (2 : ℚ)^k := (ceilDyadicExponent_spec (hn₁.trans hnδ)).1
  have hExp : d ≤ k := ceilDyadicExponent_minimal _ _ ((div_le_div_of_nonneg_right hn₁ hδ.le).trans hpow)
  have hNat : n ≤ 2^k := by exact_mod_cast (hnδ.trans hpow)
  have hLog : n.log2 ≤ k := by
    by_contra! h
    have h₀ : 2^n.log2 ≤ n := Nat.log2_self_le (by omega)
    have h₁ : 2^k < 2^n.log2 := Nat.pow_lt_pow_right (by decide) h
    omega
  have hFit : RatFitsBits (d + 1) (floorDyadicScale δ) := by
    change RatFitsBits (d + 1) ((1 / 2 : ℚ)^d)
    rw [one_div_pow, one_div]
    exact ratFitsBits_inv_total (ratFitsBits_two_pow d)
  have log_le (u : ℕ) (hu : u < 2^(d+1)) : u.log2 ≤ d := by
    by_cases hz : u = 0
    · simp [hz]
    · exact Nat.lt_succ_iff.mp ((Nat.log2_lt hz).2 hu)
  exact max_le hLog (max_le ((log_le _ hFit.1).trans hExp) ((log_le _ hFit.2).trans hExp))

private theorem scalarless_energy {N : ℕ} (Q : RationalXYZChain N) :
    Emin Q.scalarless.interpret.toMatrix = Emin Q.interpret.toMatrix - (Q.scalar : ℝ) := by
  have h : partIRationalNormalize Q 1 = Q.scalarless := by
    cases Q
    simp [partIRationalNormalize, RationalXYZChain.scale, RationalXYZChain.scalarless]
  simpa only [h, Rat.cast_one, div_one] using partIRationalNormalize_energy Q 1 zero_lt_one

/-- The energy, output length, shift, dyadic data, magnitude and logarithmic
width clauses of the manuscript's reduction from eight-level chains. -/
theorem reductionFromEightLevelChains :
    ∃ (params : PartIRationalParameters) (C : ℚ) (D W : ℕ), params.positiveScales ∧ 0 < C ∧
      ∀ {n : ℕ} (hn : 2 ≤ n) (K : EightLevelChain n) {δ : ℚ}, 0 < δ → δ ≤ 1 →
        let out := reduceChain params hn K δ
        let bound := C * ((n : ℚ) / δ)^D
        let width := W * (ceilDyadicExponent ((n : ℚ) / δ) + 1)
        nPath n = 4229*n - 4222 ∧ out.1.scalar = 0 ∧
        |Emin out.1.interpret.toMatrix + (out.2 : ℝ) - K.groundEnergy hn| < (δ : ℝ)/4 ∧
        IsDyadic out.2 ∧ (∀ e a, IsDyadic (out.1.exchange e a)) ∧
        (∀ i a, IsDyadic (out.1.field i a)) ∧
        |out.2| ≤ bound ∧ (∀ e a, |out.1.exchange e a| ≤ bound) ∧
        (∀ i a, |out.1.field i a| ≤ bound) ∧
        out.1.fitsBits width ∧ RatFitsBits width out.2 := by
  obtain ⟨p,hp,H⟩ := partIRationalCompute_spec
  obtain ⟨C,hC,D,hB⟩ := partIRationalNormalizer_growth p hp.1 hp.2.1 hp.2.2.1
    hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2
  obtain ⟨R,hR⟩ := partIRationalOutputBits_linear
  obtain ⟨S,hS⟩ := partIRationalNormalizer_bits p hp
  refine ⟨p,C*2^D,D,R+2*S+2,hp,by positivity,?_⟩
  intro n hn K δ hδ hδ₁ out bound width
  let ε := floorDyadicScale δ
  obtain ⟨hεlo,hεhi⟩ := floorDyadicScale_spec hδ hδ₁
  have hε : 0 < ε := (div_pos hδ (by norm_num)).trans hεlo
  let sz : PartIRationalSize := ⟨n,hn,ε,hε,hεhi.trans hδ₁⟩
  let I := K.hnn hn ε hε (hεhi.trans hδ₁)
  let Q := (partIRationalCompute p hn ε K.bond).1
  let B := (partIRationalCompute p hn ε K.bond).2
  have hI : I.δ = (ε : ℝ) := sub_zero _
  obtain ⟨_,hE,hc,hj,hf⟩ := H I hI.symm K.bond (fun _ => rfl)
  change |Emin Q.interpret.toMatrix - K.groundEnergy hn| < I.δ/4 at hE
  have hnorm : B = partIRationalNormalizer p n ε := partIRationalCompute_normalizer hn ε K.bond
  have hScale : (n : ℚ)/ε ≤ 2*((n : ℚ)/δ) := by
    rw [show 2*((n : ℚ)/δ) = (n : ℚ)/(δ/2) by ring]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (div_pos hδ (by norm_num)) hεlo.le
  have hUpper : B ≤ bound := calc
    B ≤ C*((n : ℚ)/ε)^D := hnorm.le.trans (hB sz)
    _ ≤ C*(2*((n : ℚ)/δ))^D :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hScale _) hC.le
    _ = bound := by dsimp only [bound]; rw [mul_pow, mul_assoc]
  obtain ⟨d,hd,hSize⟩ := hS sz
  have hPow : B = (2 : ℚ)^d := hnorm.trans hd
  let bits := sufficientDyadicBits 0 (ε/64/(xyzCoefficientCount (nPath n) : ℚ))
  have hBits : bits ≤ R*(rationalInputBits n ε+1) := hR sz
  have hLog := logarithmicGapWidth hn hδ hδ₁
  have hTotal : bits+2*d+2 ≤ width := by
    have h₁ : bits ≤ R*(ceilDyadicExponent ((n : ℚ)/δ)+1) := hBits.trans (by gcongr)
    have h₂ : d ≤ S*(ceilDyadicExponent ((n : ℚ)/δ)+1) := hSize.trans (by gcongr)
    dsimp only [width]
    simp only [Nat.add_mul, Nat.mul_assoc]
    omega
  have scalarMesh : ∃ z : ℤ, Q.scalar = (z : ℚ)/2^bits := ⟨_,rfl⟩
  have bondMesh (e : Fin (nPath n-1)) (a : PauliAxis) :
      ∃ z : ℤ, Q.exchange e a = (z : ℚ)/2^bits := ⟨_,rfl⟩
  have fieldMesh (i : Fin (nPath n)) (a : PauliAxis) :
      ∃ z : ℤ, Q.field i a = (z : ℚ)/2^bits := ⟨_,rfl⟩
  have magnitude (q : ℚ) (hq : |(q : ℝ)| ≤ (B : ℝ)) : |q| ≤ B := by exact_mod_cast hq
  have fits (q : ℚ) (hq : |(q : ℝ)| ≤ (B : ℝ)) (hm : ∃ z : ℤ, q = (z : ℚ)/2^bits) :
      RatFitsBits width q := ratFitsBits_mono hTotal (ratFitsBits_dyadicBound (hPow ▸ magnitude q hq) hm)
  refine ⟨nPath_eq n (by omega),rfl,?_,?_,?_,?_,(magnitude Q.scalar hc).trans hUpper,
    fun e a => (magnitude _ (hj e a)).trans hUpper,fun i a => (magnitude _ (hf i a)).trans hUpper,
    ⟨?_,fun e a => fits _ (hj e a) (bondMesh e a),fun i a => fits _ (hf i a) (fieldMesh i a)⟩,
    fits _ hc scalarMesh⟩
  · change |Emin Q.scalarless.interpret.toMatrix + (Q.scalar : ℝ) - K.groundEnergy hn| < _
    rw [scalarless_energy, sub_add_cancel]
    rw [hI] at hE
    exact hE.trans_le (div_le_div_of_nonneg_right (Rat.cast_le.mpr hεhi) (by norm_num))
  · obtain ⟨z,hz⟩ := scalarMesh
    exact ⟨z,bits,hz⟩
  · intro e a
    obtain ⟨z,hz⟩ := bondMesh e a
    exact ⟨z,bits,hz⟩
  · intro i a
    obtain ⟨z,hz⟩ := fieldMesh i a
    exact ⟨z,bits,hz⟩
  · exact ratFitsBits_mono (by have : bits+2*d+2 ≤ width := hTotal; omega)
      (by unfold RatFitsBits; decide : RatFitsBits 1 0)

/-- At fixed input length and precision, the scalarless output can vary
only at the designated mediator Z addresses. -/
theorem reduceChain_fixedSupport {n : ℕ} (params : PartIRationalParameters)
    (hn : 2 ≤ n) (K L : EightLevelChain n) (δ : ℚ) :
    let F := (reduceChain params hn K δ).1
    let G := (reduceChain params hn L δ).1
    (∀ e a, F.exchange e a = G.exchange e a) ∧
    (∀ i a, ¬ pathReadoutAddress (show 1 ≤ n by omega) i a → F.field i a = G.field i a) :=
  partIRationalCompute_fixedSupport params hn (floorDyadicScale δ) K.bond L.bond

private theorem gaussianZeroMatrix :
    Matrix.map (0 : Matrix (Fin 64) (Fin 64) GaussianRat) gaussianRatComplex = 0 := by
  ext i j
  apply Complex.ext <;> simp [gaussianRatComplex]

private noncomputable def EightLevelChain.zero (n : ℕ) : EightLevelChain n where
  bond := fun _ => 0
  hermitian := fun _ => gaussianZeroMatrix.symm ▸ Matrix.isHermitian_zero
  norm_le_one := by
    intro _
    rw [gaussianZeroMatrix]
    apply opNorm_le_of_unit_bound
    intro ψ _
    simp [vecNormSq,innerVec]

private noncomputable def backgroundAt (params : PartIRationalParameters) (N n : ℕ) : RationalXYZChain N :=
  if hn : 2≤n then
    if hN : nPath n=N then
      hN ▸ (reduceChain params hn (EightLevelChain.zero n) (1/(n : ℚ))).1
    else ⟨0,fun _ _ => 0,fun _ _ => 0⟩
  else ⟨0,fun _ _ => 0,fun _ _ => 0⟩

/-- In the precision regime `δ = 1/n`, the background may be computed
from the chain length by running the same construction on zero bonds. -/
noncomputable def backgroundForLength (params : PartIRationalParameters) (N : ℕ) : RationalXYZChain N :=
  backgroundAt params N ((N+4222)/4229)

theorem precisionByLength_fixedSupport {n : ℕ} (params : PartIRationalParameters)
    (hn : 2 ≤ n) (K : EightLevelChain n) :
    let F := (reduceChain params hn K (1/(n : ℚ))).1
    let G := backgroundForLength params (nPath n)
    (∀ e a, F.exchange e a = G.exchange e a) ∧
    (∀ i a, ¬ pathReadoutAddress (show 1 ≤ n by omega) i a → F.field i a = G.field i a) := by
  have hN := nPath_eq n (by omega)
  have hBack : (nPath n+4222)/4229=n := by omega
  have hB : backgroundForLength params (nPath n) =
      (reduceChain params hn (EightLevelChain.zero n) (1/(n : ℚ))).1 := by
    rw [backgroundForLength,hBack]
    simp [backgroundAt,hn]
  rw [hB]
  exact reduceChain_fixedSupport params hn K (EightLevelChain.zero n) (1/(n : ℚ))

def binaryReduceChain {n : ℕ} (params : PartIRationalParameters) (hn : 2 ≤ n)
    (K : Fin (n-1) → Matrix (Fin 64) (Fin 64) BinaryGaussianRat) (δ : BinaryRational) :
    (BinaryXYZChain (nPath n) × BinaryRational) × ℕ :=
  let gap := binaryFloorDyadicScale δ
  let Q := binaryPartICompute params hn gap.1 K
  (({Q.1.1 with scalar := binaryEncodeRational 0},Q.1.1.scalar),gap.2+Q.2+1)

attribute [local irreducible] binaryPartICompute partIRationalCompute

set_option maxHeartbeats 4500000 in
/-- In the charged binary arithmetic model the rounded coefficients and
the separate scalar are computed in polynomial work, including scale selection. -/
theorem binaryReduceChain_spec (params : PartIRationalParameters) (hp : params.positiveScales) :
    ∃ C D : ℕ, ∀ {n : ℕ} (hn : 2 ≤ n) (K : EightLevelChain n)
      (H : Fin (n-1) → Matrix (Fin 64) (Fin 64) BinaryGaussianRat) (δ : BinaryRational) (w u : ℕ),
      (∀ e, (H e).map BinaryGaussianRat.value=K.bond e) →
      (∀ e i j, (H e i j).fits w) → δ.Canonical → RatFitsBits u δ.value → 0<δ.value → δ.value≤1 →
      let out := binaryReduceChain params hn H δ
      (out.1.1.value,out.1.2.value) = reduceChain params hn K δ.value ∧
      out.2 ≤ C*(2*n+w+u+2)^D := by
  obtain ⟨C,D,hW⟩ := binaryPartICompute_polynomial_work params hp
  obtain ⟨B,F,G,I,a,b,c,d,e,J,M,L,hCompute⟩ := binaryPartICompute_spec params hp
  let input (i : ℕ × ℕ × ℕ) := 2*i.1+i.2.1+i.2.2+1
  have hU : PolynomialResourceBound input (fun i => i.2.2) :=
    PolynomialResourceBound.linear 1 (by intro i; unfold input; omega)
  have hBase : PolynomialResourceBound input (fun i => input i+1) := by
    unfold input
    exact PolynomialResourceBound.linear 1 (by intro i; omega)
  have hResource : PolynomialResourceBound input
      (fun i => rationalInstructionBudget 0 i.2.2+18*i.2.2+30+C*(input i+1)^D+1) := by
    unfold rationalInstructionBudget binaryRationalNormalizeBudget
    solve_polynomial_resource
  obtain ⟨P,E,hCost⟩ := hResource
  refine ⟨P,E,?_⟩
  intro n hn K H δ w u hH hFits hCan hSize hPos hLe out
  let gap := binaryFloorDyadicScale δ
  let ε := floorDyadicScale δ.value
  obtain ⟨hLo,hHi⟩ := floorDyadicScale_spec hPos hLe
  let x : PartIRationalSize := ⟨n,hn,ε,(div_pos hPos (by norm_num)).trans hLo,hHi.trans hLe⟩
  obtain ⟨hG,he⟩ := binaryFloorDyadicScale_exact δ hCan
  have hMeasure : partIBinaryInputMeasure x w ≤ input (n,w,u) := by
    change gap.1.value=ε at he
    unfold partIBinaryInputMeasure input
    change n+w+rationalInputBits n ε ≤ 2*n+w+u+1
    -- Both the length and the precision are written on the source tape.
    have hFit : RatFitsBits (u+1) ε := he ▸ binaryFloorDyadicScale_bits δ u hCan hSize
    have hN : n.log2≤n := Nat.log2_le_self n
    have logWidth (k : ℕ) (hk : k<2^(u+1)) : k.log2≤u := by
      by_cases h : k=0
      · simp [h]
      · exact Nat.lt_succ_iff.mp ((Nat.log2_lt h).2 hk)
    have h₁ := logWidth _ hFit.1
    have h₂ := logWidth _ hFit.2
    have hb : rationalInputBits n ε ≤ n+u := by
      exact max_le (hN.trans (Nat.le_add_right ..))
        (max_le (h₁.trans (Nat.le_add_left ..)) (h₂.trans (Nat.le_add_left ..)))
    omega
  have hDirect := (hCompute x w gap.1 H hG he hFits).1
  have hDirect' : (binaryPartICompute params hn gap.1 H).1.1.value =
      (partIRationalCompute params hn ε K.bond).1 := by
    have hm : (fun e => (H e).map BinaryGaussianRat.value) = K.bond := funext hH
    rw [hm] at hDirect
    exact congrArg Prod.fst hDirect
  refine ⟨?_,?_⟩
  · have hs : ∀ F : BinaryXYZChain (nPath n),
        ({F with scalar := binaryEncodeRational 0} : BinaryXYZChain (nPath n)).value = F.value.scalarless := by
      intro F
      cases F
      simp [BinaryXYZChain.value,RationalXYZChain.scalarless,binaryEncodeRational_exact]
    change (({(binaryPartICompute params hn gap.1 H).1.1 with scalar := binaryEncodeRational 0} :
      BinaryXYZChain (nPath n)).value,(binaryPartICompute params hn gap.1 H).1.1.scalar.value) = _
    rw [hs]
    refine Prod.ext (congrArg RationalXYZChain.scalarless hDirect') ?_
    exact congrArg RationalXYZChain.scalar hDirect'
  · have hGcost : gap.2 ≤ rationalInstructionBudget 0 u+18*u+30 :=
      binaryFloorDyadicScale_cost δ u hCan hSize
    have hPcost : (binaryPartICompute params hn gap.1 H).2 ≤ C*(input (n,w,u)+1)^D :=
      (hW x w gap.1 H hG he hFits).trans
        (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega : partIBinaryInputMeasure x w+1 ≤ input (n,w,u)+1) D))
    have hOut : out.2 = gap.2+(binaryPartICompute params hn gap.1 H).2+1 := rfl
    rw [hOut]
    exact (by omega : gap.2+(binaryPartICompute params hn gap.1 H).2+1≤
      rationalInstructionBudget 0 u+18*u+30+C*(input (n,w,u)+1)^D+1).trans
      (by simpa only [input,Nat.add_assoc] using hCost (n,w,u))

/-- Subtract the emitted shift and move each threshold inward by one
quarter of the chosen precision. -/
def decisionThresholds (a b δ c : ℚ) : ℚ × ℚ :=
  (a+δ/4-c,b-δ/4-c)

theorem decisionThresholds_spec {n : ℕ} (K : EightLevelChain n) (hn : 2 ≤ n)
    {Q : RationalXYZChain (nPath n)} {a b δ c : ℚ}
    (hδ : δ ≤ b-a)
    (hE : |Emin Q.interpret.toMatrix + (c : ℝ) - K.groundEnergy hn| < (δ : ℝ)/4) :
    let T := decisionThresholds a b δ c
    (b-a)/2 ≤ T.2-T.1 ∧
    (K.groundEnergy hn ≤ (a : ℝ) → Emin Q.interpret.toMatrix ≤ (T.1 : ℝ)) ∧
    ((b : ℝ) ≤ K.groundEnergy hn → (T.2 : ℝ) ≤ Emin Q.interpret.toMatrix) := by
  intro T
  obtain ⟨hl,hu⟩ := abs_lt.mp hE
  refine ⟨?_,?_,?_⟩
  · dsimp [T,decisionThresholds]
    linarith
  · intro h
    simp only [T,decisionThresholds,Rat.cast_sub,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat]
    linarith
  · intro h
    simp only [T,decisionThresholds,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat]
    linarith

end QMA1D.Part1

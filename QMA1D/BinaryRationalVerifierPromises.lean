import QMA1D.BinaryRationalVerifier
import QMA1D.BinarySamplerUniformWork
import QMA1D.RationalMeasuredVerifier

/-! Completeness, soundness and polynomial resources for the executable rational verifier. -/

namespace QMA1D

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local irreducible] binaryRationalVerifier dyadicVerifierRounds dyadicVerifierThreshold
  repeatedTestAcceptance RationalXYZChain.onMesh DyadicXYZChain.coefficientList

private theorem transportAcceptancePromises {n : ℕ} (H : XYZChain n) (a b : ℝ)
    {M B : DyadicXYZChain n} {m r T t : ℕ} (hMB : M=B) (hm : m=r) (hT : T=t)
    (hYes : Emin H.toMatrix≤a → ∃ v : (Fin r → SpinConfig 2 n) → ℂ,
      vecNormSq v=1 ∧ (2/3 : ℝ)≤rayleigh (repeatedTestAcceptance B.measurementEffect r t) v)
    (hNo : b≤Emin H.toMatrix → ∀ v : (Fin r → SpinConfig 2 n) → ℂ,
      vecNormSq v=1 → rayleigh (repeatedTestAcceptance B.measurementEffect r t) v≤1/3) :
    (Emin H.toMatrix≤a → ∃ v : (Fin m → SpinConfig 2 n) → ℂ,
      vecNormSq v=1 ∧ (2/3 : ℝ)≤rayleigh (repeatedTestAcceptance M.measurementEffect m T) v) ∧
    (b≤Emin H.toMatrix → ∀ v : (Fin m → SpinConfig 2 n) → ℂ,
      vecNormSq v=1 → rayleigh (repeatedTestAcceptance M.measurementEffect m T) v≤1/3) := by
  subst M m T
  exact ⟨hYes,hNo⟩

theorem binaryRationalVerifier_promises :
    ∃ c d : ℕ, ∀ {n : ℕ} (H : BinaryXYZChain n) (a b : BinaryRational) (w D : ℕ),
    (H.scalar.Canonical ∧ RatFitsBits w H.scalar.value) → H.coefficientsFit w →
    (a.Canonical ∧ RatFitsBits w a.value) → (b.Canonical ∧ RatFitsBits w b.value) →
    H.value.interpret.scalar=0 → (∀ i a, H.value.interpret.exchange i a=fixedPhysicalExchange i.val a) →
    (∀ i, Real.sqrt (∑ a, (H.value.interpret.field i a)^2)<2) →
    a.value<b.value → 0<D → 1/(D : ℝ)≤(b.value : ℝ)-(a.value : ℝ) →
    let R := binaryRationalVerifier H a b
    let p := R.1.grid
    let M := R.1.chain.value.onMesh p
    let k := R.1.sampler.coinBits
    let m := R.1.sampler.rounds
    let T := R.1.sampler.threshold
    let A := repeatedTestAcceptance M.measurementEffect m T
    let Rmax := 12*(24*n+5)^2*(2*D)^2+2
    let Kmax := 9*(w+n+6)+24*n+6
    (Emin H.value.interpret.toMatrix≤(a.value : ℝ) →
      ∃ v : (Fin m → SpinConfig 2 n) → ℂ, vecNormSq v=1 ∧ (2/3 : ℝ)≤rayleigh A v) ∧
    ((b.value : ℝ)≤Emin H.value.interpret.toMatrix →
      ∀ v : (Fin m → SpinConfig 2 n) → ℂ, vecNormSq v=1 → rayleigh A v≤1/3) ∧
    (∀ x : Fin (2^dyadicVerifierSamplingBits M.coefficientList),
      (binaryPreparedMeasurement (n := n) R.1.sampler.numerators (binaryWordLE k x.val)).1=M.measurementCommand x) ∧
    k≤Kmax ∧ m≤Rmax ∧ n*m≤n*Rmax ∧ dyadicMeasuredVerifierWorkBound n k m≤
      Rmax*(Kmax+11+(6*n+1)*(8*(Kmax+1)+8))+(1+15*(Rmax*Rmax)) ∧ R.2≤c*(n+w+1)^d := by
  obtain ⟨c,d,hCost⟩ := binaryRationalVerifier_polynomial_work
  refine ⟨c,d,?_⟩
  intro n H a b w D hS hH ha hb hScalar hEx hF hab hD hGap R p M k m T A Rmax Kmax
  let e := verifierInputPrecision n a.value b.value
  let Q := H.value.roundVerifierFields e
  let z := verifierInputThresholds a.value b.value
  let B := Q.onMesh e
  let K := dyadicVerifierSamplingBits B.coefficientList
  let L : ℚ := (2 : ℚ)^K/(2 : ℚ)^e
  let r := dyadicVerifierRounds L z.1 z.2
  let t := dyadicVerifierThreshold r L z.1 z.2
  obtain ⟨hpe,hQ,hA,hB,hWords,hK,hR,hT,hPF,_⟩ := binaryRationalVerifier_spec H a b w hS hH ha hb
  obtain ⟨hQF,hMesh,hYes,hNo,hGap'⟩ := H.value.roundVerifierFields_spec hab hF
  have hZ : z.1<z.2 := by
    apply (Rat.cast_lt (K := ℝ)).mp
    have h : 0<(z.2 : ℝ)-(z.1 : ℝ) := by
      rw [hGap']
      linarith only [Rat.cast_lt (K := ℝ) |>.mpr hab]
    linarith
  have hD' : 0<2*D := Nat.mul_pos (by decide) hD
  have hGap'' : 1/((2*D : ℕ) : ℝ)≤(z.2 : ℝ)-(z.1 : ℝ) := by
    have hd : 0<(D : ℝ) := Nat.cast_pos.mpr hD
    have h : 0<1/(D : ℝ) := by positivity
    rw [hGap',Nat.cast_mul,Nat.cast_ofNat,show (1 : ℝ)/(2*(D : ℝ))=(1/(D : ℝ))/2 by ring]
    linarith only [h,hGap]
  have hZs : Q.interpret.scalar=0 := hScalar
  have hZj (i a) : Q.interpret.exchange i a=fixedPhysicalExchange i.val a := hEx i a
  have hM : B.toXYZ=Q.interpret := Q.onMesh_fixedExchange e hZs hZj hMesh
  have hBE : B.exponent=e := by simp only [B,RationalXYZChain.onMesh]
  have hSem := B.measuredVerifier_promises hZ
  simp only [hM] at hSem
  have hSize := B.measuredVerifier_size (hM.symm ▸ hZs) (fun i a => by rw [hM]; exact hZj i a)
    (fun i => by rw [hM]; exact hQF i) hZ (2*D) hD' hGap''
  simp only [hBE] at hSize
  have hMB : M=B := by change R.1.chain.value.onMesh R.1.grid=_; rw [hQ,hpe]
  let L' : ℚ := (2 : ℚ)^K/(2 : ℚ)^B.exponent
  let r' := dyadicVerifierRounds L' z.1 z.2
  let t' := dyadicVerifierThreshold r' L' z.1 z.2
  have hL : L'=L := by simp only [L',L,hBE]
  have hr : r'=r := congrArg (fun x => dyadicVerifierRounds x z.1 z.2) hL
  have ht : t'=t := by simp only [t',t,hr,hL]
  have hm : m=r' := hR.trans hr.symm
  have hT' : T=t' := hT.trans ht.symm
  obtain ⟨hY,hN⟩ := transportAcceptancePromises H.value.interpret (a.value : ℝ) (b.value : ℝ)
    hMB hm hT' (fun h => hSem.1 (hYes h)) (fun h => hSem.2 (hNo h))
  have he : e+24*n+6≤Kmax := by have hh : e≤9*(w+n+6) := hPF; unfold Kmax; omega
  have hKB : k≤Kmax := by change R.1.sampler.coinBits≤_; rw [hK]; exact hSize.1.trans he
  have hRB : m≤Rmax := by change R.1.sampler.rounds≤_; rw [hR]; exact hSize.2.1
  refine ⟨hY,hN,?_,hKB,hRB,?_,?_,hCost H a b w hS hH ha hb⟩
  · intro x
    have hx : k=dyadicVerifierSamplingBits M.coefficientList := by rw [hMB]; exact hK
    have hZList : R.1.sampler.numerators.map BinaryInteger.value=M.coefficientList := by rw [hMB]; exact hWords
    rw [hx]
    let W := (R.1.sampler.numerators.map fun k => k.magnitude.length).sum
    have hBound (k) (hk : k∈R.1.sampler.numerators) : k.magnitude.length≤W := by
      have h := List.single_le_sum (l := R.1.sampler.numerators.map fun k => k.magnitude.length) (fun u _ => Nat.zero_le u)
        k.magnitude.length (List.mem_map_of_mem hk)
      exact h
    exact (binaryPreparedMeasurement_exact M R.1.sampler.numerators hZList x W hBound).1
  · change n*R.1.sampler.rounds≤_
    rw [hR]
    exact hSize.2.2.1
  · change dyadicMeasuredVerifierWorkBound n R.1.sampler.coinBits R.1.sampler.rounds≤_
    rw [hK,hR]
    refine hSize.2.2.2.trans ?_
    gcongr

def binaryRationalVerifierTrialBudget (n w k : ℕ) : ℕ :=
  let W := binaryRationalVerifierNumeratorWidth n w
  1+xyzPauliTermCount n*(8*max W k+9)+W+3

theorem binaryRationalVerifier_totalWork_polynomial :
    ∃ c d : ℕ, ∀ {n : ℕ} (H : BinaryXYZChain n) (a b : BinaryRational) (w D : ℕ),
    (H.scalar.Canonical ∧ RatFitsBits w H.scalar.value) → H.coefficientsFit w →
    (a.Canonical ∧ RatFitsBits w a.value) → (b.Canonical ∧ RatFitsBits w b.value) →
    H.value.interpret.scalar=0 → (∀ i a, H.value.interpret.exchange i a=fixedPhysicalExchange i.val a) →
    (∀ i, Real.sqrt (∑ a, (H.value.interpret.field i a)^2)<2) →
    a.value<b.value → 0<D → 1/(D : ℝ)≤(b.value : ℝ)-(a.value : ℝ) →
    let R := binaryRationalVerifier H a b
    let k := R.1.sampler.coinBits
    let m := R.1.sampler.rounds
    n*m+R.2+dyadicMeasuredVerifierWorkBound n k m + m*binaryRationalVerifierTrialBudget n w k ≤ c*(n+w+D+1)^d := by
  obtain ⟨A,E,h⟩ := binaryRationalVerifier_promises
  let input (i : ℕ × ℕ × ℕ) := i.1+i.2.1+i.2.2
  let n (i : ℕ × ℕ × ℕ) := i.1
  let w (i : ℕ × ℕ × ℕ) := i.2.1
  let D (i : ℕ × ℕ × ℕ) := i.2.2
  let R (i : ℕ × ℕ × ℕ) := 12*(24*n i+5)^2*(2*D i)^2+2
  let K (i : ℕ × ℕ × ℕ) := 9*(w i+n i+6)+24*n i+6
  have hn : PolynomialResourceBound input n := PolynomialResourceBound.linear 1 (by intro i; unfold input n; omega)
  have hw : PolynomialResourceBound input w := PolynomialResourceBound.linear 1 (by intro i; unfold input w; omega)
  have hD : PolynomialResourceBound input D := PolynomialResourceBound.linear 1 (by intro i; unfold input D; omega)
  have hR : PolynomialResourceBound input R := by unfold R; solve_polynomial_resource
  have hK : PolynomialResourceBound input K := by unfold K; solve_polynomial_resource
  have hCost : PolynomialResourceBound input (fun i => n i*R i + A*(n i+w i+1)^E+
      (R i*(K i+11+(6*n i+1)*(8*(K i+1)+8))+(1+15*(R i*R i)))+
      R i*binaryRationalVerifierTrialBudget (n i) (w i) (K i)) := by
    simp only [binaryRationalVerifierTrialBudget,binaryRationalVerifierNumeratorWidth,xyzPauliTermCount]
    solve_polynomial_resource
  obtain ⟨c,d,hC⟩ := hCost
  refine ⟨c,d,?_⟩
  intro u H a b v N hS hH ha hb hScalar hEx hF hab hN hGap Out k m
  let i := (u,v,N)
  obtain ⟨_,_,_,hk,hm,hQ,hM,hSetup⟩ := h H a b v N hS hH ha hb hScalar hEx hF hab hN hGap
  have hT : binaryRationalVerifierTrialBudget u v k≤binaryRationalVerifierTrialBudget u v (K i) := by
    have h : k≤K i := hk
    let W := binaryRationalVerifierNumeratorWidth u v
    have hbnd := Nat.add_le_add_right (Nat.mul_le_mul_left 8 (max_le_max (le_refl W) h)) 9
    exact Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_left (xyzPauliTermCount u) hbnd) 1) W) 3
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hQ hSetup) hM) (Nat.mul_le_mul hm hT)).trans (hC i)

end

end QMA1D

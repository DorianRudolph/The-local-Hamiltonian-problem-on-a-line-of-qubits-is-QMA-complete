import QMA1D.CoherentXYZTrialEffect
import QMA1D.CoherentRepeatedProbability
import QMA1D.BinaryRationalVerifierPromises

/-! The emitted coherent circuit has the ground-energy verifier's exact acceptance effect. -/

namespace QMA1D

open Matrix

def dyadicCoherentVerifierCircuit {n : ℕ} (H : DyadicXYZChain n) (m T : ℕ) :
    List (CircuitPairInstruction (coherentVerifierWidth m T (trialOutput H.coefficientList n))) :=
  coherentVerifierCircuit (coherentTrialCircuit H.coefficientList H.coherentTrialTerms) m T
    (trialOutput H.coefficientList n)

noncomputable def dyadicCoherentVerifierInput {n : ℕ} (H : DyadicXYZChain n) (m T : ℕ)
    (x : (Fin m → SpinConfig 2 n) → ℂ) :
    (Fin (coherentVerifierWidth m T (trialOutput H.coefficientList n)) → Bool) → ℂ :=
  let E := repeatedRegisterEquiv (trialWidth H.coefficientList n) m
  let V := siteTensor (fun _ : Fin m => trialInputMatrix H.coefficientList n)
  coherentVerifierExtend m T (trialOutput H.coefficientList n) (fun z => (V *ᵥ x) (E z))

noncomputable def dyadicCoherentVerifierAcceptance {n : ℕ} (H : DyadicXYZChain n) (m T : ℕ)
    (x : (Fin m → SpinConfig 2 n) → ℂ) : ℝ :=
  ∑ z, if z (coherentVerifierOutput m T (trialOutput H.coefficientList n)) then
    Complex.normSq (pairCircuitVector (dyadicCoherentVerifierCircuit H m T) (dyadicCoherentVerifierInput H m T x) z)
    else 0

theorem dyadicCoherentVerifierAcceptance_exact {n : ℕ} (H : DyadicXYZChain n) (m T : ℕ)
    (x : (Fin m → SpinConfig 2 n) → ℂ) :
    dyadicCoherentVerifierAcceptance H m T x =
      rayleigh (repeatedTestAcceptance H.measurementEffect m (T : ℝ)) x := by
  let z := H.coefficientList
  let G := coherentTrialCircuit z H.coherentTrialTerms
  let out := trialOutput z n
  let E := repeatedRegisterEquiv (trialWidth z n) m
  let V := siteTensor (fun _ : Fin m => trialInputMatrix z n)
  let W := siteTensor (fun _ : Fin m => H.coherentTrialMap)
  let p := fun s => (V *ᵥ x) (E s)
  have he := coherentVerifier_probability G m T out p
  have hp : (fun q => p (E.symm q))=V *ᵥ x := by funext q; simp only [p,Equiv.apply_symm_apply]
  have hW : siteTensor (fun _ : Fin m => pairCircuitMatrix G) *ᵥ (V *ᵥ x)=W *ᵥ x := by
    rw [Matrix.mulVec_mulVec,siteTensor_mul]
    rfl
  change dyadicCoherentVerifierAcceptance H m T x =
    rayleigh (repeatedTestAcceptance H.measurementEffect m (T : ℝ)) x
  refine he.trans ?_
  change rayleigh (coherentRepeatedReadout (fun s => s out) m T)
    (siteTensor (fun _ : Fin m => pairCircuitMatrix G) *ᵥ fun q => p (E.symm q))=_
  rw [hp,hW,← rayleigh_in_basis]
  have hC := coherentRepeatedReadout_effect H.coherentTrialMap H.coherentTrialIsometry (fun s => s out) m T
  have h := H.coherentTrialEffect
  change matrixPullback H.coherentTrialMap (basisReadout (fun s => s out))=H.measurementEffect at h
  rw [h] at hC
  exact congrArg (fun M => rayleigh M x) hC

theorem dyadicCoherentVerifierInput_norm {n : ℕ} (H : DyadicXYZChain n) (m T : ℕ)
    (v : (Fin m → SpinConfig 2 n) → ℂ) :
    vecNormSq (dyadicCoherentVerifierInput H m T v)=vecNormSq v := by
  let z := H.coefficientList
  let E := repeatedRegisterEquiv (trialWidth z n) m
  let V := siteTensor (fun _ : Fin m => trialInputMatrix z n)
  have hV : Vᴴ*V=1 := siteTensor_isometry _ (fun _ => trialInputMatrix_isometry z n)
  unfold dyadicCoherentVerifierInput
  rw [coherentVerifierExtend_norm]
  change vecNormSq (fun u => (V *ᵥ v) (E u))=vecNormSq v
  calc
    _ = vecNormSq (V *ᵥ v) := by
      rw [vecNormSq_sum_normSq,vecNormSq_sum_normSq]
      exact Fintype.sum_equiv E _ _ fun _ => rfl
    _ = _ := vecNormSq_in_basis V hV v

theorem dyadicCoherentVerifierCircuit_size {n : ℕ} (H : DyadicXYZChain n) (m T : ℕ) :
    let z := H.coefficientList
    let p := dyadicVerifierSamplingBits z
    let B := (z.length+1)*(4+6*(p+1))
    coherentVerifierWidth m T (trialOutput z n)≤m*(p+1+B+1+(n+1))+3+5*(m*m) ∧
      (dyadicCoherentVerifierCircuit H m T).length≤m*(p+57*B+83*z.length+17)+19*(1+15*(m*m)) := by
  intro z p B
  obtain ⟨hW,hLen⟩ := coherentTrialCircuit_size z H.coherentTrialTerms
  have h := coherentVerifierCircuit_size (coherentTrialCircuit z H.coherentTrialTerms) m T (trialOutput z n)
  refine ⟨h.1.trans ?_,h.2.trans ?_⟩
  · rw [hW]
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left m hLen) _

/-- A rational promised input is compiled by the binary parameter generator into one
coherent finite gate list, with one final measurement. -/
theorem binaryRationalCoherentVerifier_promises :
    ∀ {n : ℕ} (H : BinaryXYZChain n) (a b : BinaryRational) (w D : ℕ),
    (H.scalar.Canonical ∧ RatFitsBits w H.scalar.value) → H.coefficientsFit w →
    (a.Canonical ∧ RatFitsBits w a.value) → (b.Canonical ∧ RatFitsBits w b.value) →
    H.value.interpret.scalar=0 → (∀ i a, H.value.interpret.exchange i a=fixedPhysicalExchange i.val a) →
    (∀ i, Real.sqrt (∑ a, (H.value.interpret.field i a)^2)<2) →
    a.value<b.value → 0<D → 1/(D : ℝ)≤(b.value : ℝ)-(a.value : ℝ) →
    let R := (binaryRationalVerifier H a b).1
    let M := R.chain.value.onMesh R.grid
    let m := R.sampler.rounds
    let T := R.sampler.threshold
    let k := dyadicVerifierSamplingBits M.coefficientList
    let K := 9*(w+n+6)+24*n+6
    let N := 12*(24*n+5)^2*(2*D)^2+2
    let B := (6*n+2)*(4+6*(K+1))
    (Emin H.value.interpret.toMatrix≤(a.value : ℝ) →
      ∃ v : (Fin m → SpinConfig 2 n) → ℂ, vecNormSq v=1 ∧ (2/3 : ℝ)≤dyadicCoherentVerifierAcceptance M m T v) ∧
    ((b.value : ℝ)≤Emin H.value.interpret.toMatrix →
      ∀ v : (Fin m → SpinConfig 2 n) → ℂ, vecNormSq v=1 → dyadicCoherentVerifierAcceptance M m T v≤1/3) ∧
    coherentVerifierWidth m T (trialOutput M.coefficientList n) ≤ N*(K+1+B+1+(n+1))+3+5*(N*N) ∧
    (dyadicCoherentVerifierCircuit M m T).length ≤ N*(K+57*B+83*(6*n+1)+17)+19*(1+15*(N*N)) := by
  obtain ⟨_,_,h⟩ := binaryRationalVerifier_promises
  intro n H a b w D hS hH ha hb hScalar hEx hF hab hD hGap R M m T k K N B
  obtain ⟨hY,hN,_,hK,hM,_,_,_⟩ := h H a b w D hS hH ha hb hScalar hEx hF hab hD hGap
  obtain ⟨hg,hc,_,_,_,hk,_,_,_,_⟩ := binaryRationalVerifier_spec H a b w hS hH ha hb
  have hE : M=(H.value.roundVerifierFields (verifierInputPrecision n a.value b.value)).onMesh
      (verifierInputPrecision n a.value b.value) := by
    change R.chain.value.onMesh R.grid=_
    rw [show R.chain.value=_ from hc,show R.grid=_ from hg]
  have hk' : k=R.sampler.coinBits := by
    change dyadicVerifierSamplingBits M.coefficientList=_
    rw [hE]
    exact hk.symm
  have hkK : k≤K := hk' ▸ hK
  have hMM : m≤N := hM
  have hl : M.coefficientList.length≤6*n+1 := by
    rw [show M.coefficientList.length=xyzPauliTermCount n from List.length_ofFn]
    unfold xyzPauliTermCount
    omega
  let B₀ := (M.coefficientList.length+1)*(4+6*(k+1))
  have hl' : M.coefficientList.length+1≤6*n+2 := Nat.succ_le_succ hl
  have hB : B₀≤B := Nat.mul_le_mul hl'
    (Nat.add_le_add_left (Nat.mul_le_mul_left 6 (Nat.succ_le_succ hkK)) 4)
  have hw' : k+1+B₀+1+(n+1)≤K+1+B+1+(n+1) :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right hkK 1) hB) 1) (n+1)
  have hL : k+57*B₀+83*M.coefficientList.length+17≤K+57*B+83*(6*n+1)+17 :=
    Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hkK (Nat.mul_le_mul_left 57 hB))
      (Nat.mul_le_mul_left 83 hl)) 17
  have hSquared : m*m≤N*N := Nat.mul_le_mul hMM hMM
  have hWidth := Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul hMM hw') 3) (Nat.mul_le_mul_left 5 hSquared)
  have hGates := Nat.add_le_add (Nat.mul_le_mul hMM hL)
    (Nat.mul_le_mul_left 19 (Nat.add_le_add_left (Nat.mul_le_mul_left 15 hSquared) 1))
  have hW := dyadicCoherentVerifierCircuit_size M m T
  refine ⟨?_,?_,hW.1.trans hWidth,hW.2.trans hGates⟩
  · intro hn
    obtain ⟨v,hv,hv'⟩ := hY hn
    exact ⟨v,hv,by rw [dyadicCoherentVerifierAcceptance_exact]; exact hv'⟩
  · intro hn v hv
    rw [dyadicCoherentVerifierAcceptance_exact]
    exact hN hn v hv

end QMA1D

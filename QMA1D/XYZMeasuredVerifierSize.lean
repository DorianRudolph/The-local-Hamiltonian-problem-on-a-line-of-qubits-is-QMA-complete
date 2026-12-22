import QMA1D.XYZMeasuredVerifier
import QMA1D.ReversibleAcceptanceCount

/-! Polynomial worst-case resources for the executable measured-gate verifier. -/

namespace QMA1D

def dyadicMeasuredVerifierWorkBound (n k m : ℕ) : ℕ :=
  m*(k+8+3+xyzPauliTermCount n*(8*(k+1)+8))+(1+15*(m*m))

theorem DyadicXYZChain.measuredVerifier_size {n : ℕ} (H : DyadicXYZChain n)
    (hS : H.toXYZ.scalar=0) (hEx : ∀ e a, H.toXYZ.exchange e a=fixedPhysicalExchange e.val a)
    (hF : ∀ i, Real.sqrt (∑ a, (H.toXYZ.field i a)^2)<2)
    {a b : ℚ} (hab : a<b) (D : ℕ) (hD : 0<D) (hGap : 1/(D : ℝ)≤(b : ℝ)-(a : ℝ)) :
    let k := dyadicVerifierSamplingBits H.coefficientList
    let L : ℚ := (2 : ℚ)^k/(2 : ℚ)^H.exponent
    let m := dyadicVerifierRounds L a b
    let K := H.exponent+24*n+6
    let M := 12*(24*n+5)^2*D^2+2
    k≤K ∧ m≤M ∧ n*m≤n*M ∧
      dyadicMeasuredVerifierWorkBound n k m≤M*(K+11+(6*n+1)*(8*(K+1)+8))+(1+15*(M*M)) := by
  intro k L m K M
  have hK : k≤K := (H.verifierSamplingBits_fixedExchange hS hEx hF).trans (by
    have h := Nat.log2_le_self (24*n+5)
    dsimp only [K]
    omega)
  have hMR := H.verifierRounds_fixedExchange_bound hS hEx hF hab (by exact_mod_cast hD : 0<(D : ℝ)) hGap
  have hM : m≤M := by
    change (m : ℝ)≤12*((24 : ℝ)*n+5)^2*(D : ℝ)^2+2 at hMR
    exact_mod_cast hMR
  have hN : xyzPauliTermCount n≤6*n+1 := by unfold xyzPauliTermCount; omega
  refine ⟨hK,hM,Nat.mul_le_mul_left n hM,?_⟩
  unfold dyadicMeasuredVerifierWorkBound
  calc
    _ ≤ M*(K+8+3+(6*n+1)*(8*(K+1)+8))+(1+15*(M*M)) := by gcongr
    _ = _ := by congr 3 <;> omega

theorem measuredVerifier_outcomeCircuit {n : ℕ} (H : DyadicXYZChain n) (a b : ℚ) (w : ℕ)
    (slots : List ℕ) (hSlots : ∀ i∈slots, i<w)
    (hLength : slots.length=dyadicVerifierRounds ((2 : ℚ)^dyadicVerifierSamplingBits H.coefficientList/(2 : ℚ)^H.exponent) a b) :
    let L : ℚ := (2 : ℚ)^dyadicVerifierSamplingBits H.coefficientList/(2 : ℚ)^H.exponent
    let m := dyadicVerifierRounds L a b
    let T := dyadicVerifierThreshold m L a b
    let R := compileAcceptanceCount slots T w
    R.result<R.next ∧ (∀ g∈R.gates, g.valid R.next) ∧ R.gates.length≤1+15*(m*m) ∧
      (∀ x : ℕ → Bool, (∀ i≥w, x i=false) → reversibleBitCircuitRun R.gates x R.result=
        decide (T≤((slots.map x).map Bool.toNat).sum)) := by
  intro L m T R
  obtain ⟨hr,hv,he⟩ := compileAcceptanceCount_exact slots T w hSlots
  have hSize := (compileAcceptanceCount_size slots T w).2
  rw [hLength] at hSize
  exact ⟨hr,hv,hSize,he⟩

end QMA1D

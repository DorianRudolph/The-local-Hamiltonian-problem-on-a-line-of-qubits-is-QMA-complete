import QMA1D.RationalXYZVerifier
import QMA1D.XYZReadoutCircuitSemantics

/-! Run the executable measured-gate verifier on the actual dyadic output coefficients. -/

namespace QMA1D

noncomputable section

theorem RationalXYZChain.measuredVerifier_fixedExchange {n : ℕ} (H : RationalXYZChain n) (bits : ℕ)
    (hS : H.interpret.scalar=0) (hJ : ∀ i a, H.interpret.exchange i a=fixedPhysicalExchange i.val a)
    (hF : ∀ i, Real.sqrt (∑ a, (H.interpret.field i a)^2)<2)
    (hMesh : ∀ i a, ∃ z : ℤ, H.interpret.field i a=(z : ℝ)/2^bits)
    {a b : ℚ} (hab : a<b) (D : ℕ) (hD : 0<D) (hGap : 1/(D : ℝ)≤(b : ℝ)-(a : ℝ)) :
    let M := H.onMesh bits
    let k := dyadicVerifierSamplingBits M.coefficientList
    let L : ℚ := (2 : ℚ)^k/(2 : ℚ)^bits
    let m := dyadicVerifierRounds L a b
    let T := dyadicVerifierThreshold m L a b
    let A := repeatedTestAcceptance M.measurementEffect m T
    let K := bits+24*n+6
    let R := 12*(24*n+5)^2*D^2+2
    (Emin H.interpret.toMatrix≤(a : ℝ) → ∃ v : (Fin m → SpinConfig 2 n) → ℂ, vecNormSq v=1 ∧ (2/3 : ℝ)≤rayleigh A v) ∧
    ((b : ℝ)≤Emin H.interpret.toMatrix → ∀ v : (Fin m → SpinConfig 2 n) → ℂ, vecNormSq v=1 → rayleigh A v≤1/3) ∧
      n*m≤n*R ∧ dyadicMeasuredVerifierWorkBound n k m≤R*(K+11+(6*n+1)*(8*(K+1)+8))+(1+15*(R*R)) := by
  intro M k L m T A K R
  have hM : M.toXYZ=H.interpret := H.onMesh_fixedExchange bits hS hJ hMesh
  have hYesNo := M.measuredVerifier_promises hab
  simp only [hM] at hYesNo
  have hSize := M.measuredVerifier_size (hM.symm ▸ hS)
    (fun i a => by rw [hM]; exact hJ i a) (fun i => by rw [hM]; exact hF i) hab D hD hGap
  exact ⟨hYesNo.1,hYesNo.2,hSize.2.2.1,hSize.2.2.2⟩

end
end QMA1D

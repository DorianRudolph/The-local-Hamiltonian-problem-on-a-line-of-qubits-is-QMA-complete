import QMA1D.FixedExchangeXYZVerifier

/-! The amplified local sampler uses a polynomial number of witness qubits and test rounds. -/

namespace QMA1D

open Matrix

noncomputable section

theorem DyadicXYZChain.verifierRounds_fixedExchange_bound {n : ℕ} (H : DyadicXYZChain n)
    (hS : H.toXYZ.scalar=0) (hEx : ∀ e a, H.toXYZ.exchange e a=fixedPhysicalExchange e.val a)
    (hF : ∀ i, Real.sqrt (∑ a, (H.toXYZ.field i a)^2)<2)
    {a b : ℚ} (hab : a<b) {D : ℝ} (hD : 0<D) (hGap : 1/D≤(b : ℝ)-(a : ℝ)) :
    let L : ℚ := (2 : ℚ)^dyadicVerifierSamplingBits H.coefficientList/(2 : ℚ)^H.exponent
    let m := dyadicVerifierRounds L a b
    (m : ℝ)≤12*((24 : ℝ)*n+5)^2*D^2+2 := by
  intro L m
  have hL : 0<(L : ℝ) := by
    change 0<(((2 : ℚ)^dyadicVerifierSamplingBits H.coefficientList/(2 : ℚ)^H.exponent : ℚ) : ℝ)
    positivity
  have hB := H.verifierNormalization_fixedExchange hS hEx hF
  have hδ : 0<(b : ℝ)-(a : ℝ) := sub_pos.mpr (Rat.cast_lt.mpr hab)
  have hRecip : 1/((b : ℝ)-(a : ℝ))≤D := (div_le_iff₀ hδ).mpr (by
    have h := (div_le_iff₀ hD).mp hGap
    rwa [mul_comm])
  have hTest := (H.verifier_promises hab).1
  change (m : ℝ)≤3/(((b : ℝ)-a)/(2*(L : ℝ)))^2+2 at hTest
  refine hTest.trans ?_
  have hN : 0≤24*(n : ℝ)+5 := by positivity
  have hMul : (L : ℝ)*(1/((b : ℝ)-(a : ℝ)))≤(24*(n : ℝ)+5)*D :=
    mul_le_mul hB hRecip (one_div_nonneg.mpr hδ.le) hN
  have hSq := pow_le_pow_left₀ (mul_nonneg hL.le (one_div_nonneg.mpr hδ.le)) hMul 2
  rw [mul_pow,mul_pow] at hSq
  have he : 3/(((b : ℝ)-a)/(2*(L : ℝ)))^2 =
      12*(L : ℝ)^2*(1/((b : ℝ)-a))^2 := by field_simp [hδ.ne',hL.ne']; ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hSq (by norm_num : (0 : ℝ)≤12)]

end
end QMA1D

import QMA1D.PartIIOutputGrid

/-! Dyadic thresholds computed directly from rational input and scalar shift. -/

namespace QMA1D

def partIIDecisionThresholdsRat (bits : ℕ) (ω α a b : ℚ) : ℚ × ℚ :=
  (roundDyadicRat bits (ω+α*a+α*(b-a)/4),-roundDyadicRat bits (-(ω+α*b-α*(b-a)/4)))

def partIIDecisionBits (α a b : ℚ) : ℕ := sufficientDyadicBits 0 (α*(b-a)/32)

noncomputable section

theorem partIIDecisionThresholdsRat_exact (bits : ℕ) (ω α a b : ℚ) :
    partIIDecisionThresholdsRat bits ω α a b=partIIDecisionThresholds bits (ω : ℝ) (α : ℝ) (a : ℝ) (b : ℝ) := by
  simp only [partIIDecisionThresholdsRat,partIIDecisionThresholds,roundDyadicRat_eq,Rat.cast_add,
    Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat]

theorem partIIDecisionThresholdsRat_spec {ω α a b : ℚ} (hα : 0<α) (hab : a<b)
    {Ein Eout : ℝ} (hError : |Eout-(ω : ℝ)-(α : ℝ)*Ein|≤3*(α : ℝ)*((b : ℝ)-(a : ℝ))/16) :
    let bits := partIIDecisionBits α a b
    let T := partIIDecisionThresholdsRat bits ω α a b
    (Ein≤(a : ℝ) → Eout≤(T.1 : ℝ)) ∧ ((b : ℝ)≤Ein → (T.2 : ℝ)≤Eout) ∧
      (α : ℝ)*((b : ℝ)-(a : ℝ))/2≤(T.2 : ℝ)-(T.1 : ℝ) := by
  intro bits T
  have h : 0<α*(b-a)/32 := div_pos (mul_pos hα (sub_pos.mpr hab)) (by norm_num)
  have hMeshQ : 1/(2 : ℚ)^bits≤α*(b-a)/32 := sufficientDyadicBits_mesh 0 h
  have hMesh : 1/(2 : ℝ)^bits≤(α : ℝ)*((b : ℝ)-(a : ℝ))/32 := by
    simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_sub] using
      (Rat.cast_le (K := ℝ)).mpr hMeshQ
  change (Ein≤(a : ℝ) → Eout≤((partIIDecisionThresholdsRat bits ω α a b).1 : ℝ)) ∧
    ((b : ℝ)≤Ein → ((partIIDecisionThresholdsRat bits ω α a b).2 : ℝ)≤Eout) ∧ _
  unfold T
  rw [partIIDecisionThresholdsRat_exact]
  exact partIIDecisionThresholds_spec _ (Rat.cast_pos.mpr hα) (Rat.cast_lt.mpr hab) hMesh hError

end
end QMA1D

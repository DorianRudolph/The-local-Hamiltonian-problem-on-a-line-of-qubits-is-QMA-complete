import QMA1D.RationalOutputBits
import QMA1D.RationalLongitudinalReduction
import QMA1D.RationalTotalBits

/-! Dyadic output and threshold encodings for the executable fixed-exchange maps. -/

namespace QMA1D

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem rationalFixedExchange_fits {n : ℕ} (H : RationalXYZChain n) (p : ℕ)
    (hS : H.scalar=0) (hJ : ∀ i a, H.exchange i a=fixedPhysicalExchangeRat i.val a)
    (hF : ∀ i, Real.sqrt (∑ a, (H.field i a : ℝ)^2)<2)
    (hMesh : ∀ i a, ∃ z : ℤ, H.field i a=(z : ℚ)/2^p) : H.fitsBits (p+4) := by
  have hZero : RatFitsBits (p+4) (0 : ℚ) := ratFitsBits_mono (by omega) (by unfold RatFitsBits; decide : RatFitsBits 1 0)
  have hNeg : RatFitsBits (p+4) (-1 : ℚ) := ratFitsBits_mono (by omega) (by unfold RatFitsBits; decide : RatFitsBits 1 (-1))
  refine ⟨hS.symm ▸ hZero,?_ ,?_⟩
  · intro i a
    rw [hJ,fixedPhysicalExchangeRat]
    split <;> assumption
  · intro i a
    have hs : (∑ a, (H.field i a : ℝ)^2)<4 := by
      let S : ℝ := ∑ a, (H.field i a : ℝ)^2
      have hS₀ : 0≤S := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hL : (Real.sqrt S)^2<2^2 := (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mpr (hF i)
      rw [Real.sq_sqrt hS₀] at hL
      exact hL.trans_eq (by norm_num)
    have h₁ : (H.field i a : ℝ)^2≤∑ a, (H.field i a : ℝ)^2 :=
      Finset.single_le_sum (f := fun a => (H.field i a : ℝ)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ a)
    have he : |(H.field i a : ℝ)|≤2 := abs_le.mpr ⟨by nlinarith only [hs,h₁],by nlinarith only [hs,h₁]⟩
    exact ratFitsBits_dyadicBound (k := 1) (by exact_mod_cast he) (hMesh i a)

theorem partIICompileXYZ_fields_encoding {m : ℕ} (c₀ δ : ℚ) (C p₀ : ℕ) (H : RationalXYZChain (m+1))
    (hF : ∀ i, Real.sqrt (∑ a, ((partIICompileXYZ c₀ δ C p₀ H).1.field i a : ℝ)^2)<2) :
    (partIICompileXYZ c₀ δ C p₀ H).1.fitsBits (partIIOutputGrid c₀ δ m+4) := by
  apply rationalFixedExchange_fits _ _ rfl (fun _ _ => rfl) hF
  intro i a
  exact roundNearestDyadicRat_mesh ..

theorem partIICompileXYZLongitudinal_fields_encoding {m : ℕ} (b : Bool) (Crot prot C p₀ : ℕ)
    (c₀ δ : ℚ) (H : RationalXYZChain (m+1)) (u : Fin (m+1) → ℚ)
    (hF : ∀ i, Real.sqrt (∑ a, ((partIICompileXYZLongitudinal b Crot prot c₀ δ C p₀ H u).1.field i a : ℝ)^2)<2) :
    (partIICompileXYZLongitudinal b Crot prot c₀ δ C p₀ H u).1.fitsBits (partIIOutputGrid c₀ (δ/2) m+4) := by
  apply rationalFixedExchange_fits _ _ rfl (fun _ _ => rfl) hF
  intro i a
  exact roundNearestDyadicRat_mesh ..

theorem partIIDecisionThresholdsRat_bits {ω α a b : ℚ} {w u v : ℕ}
    (hω : RatFitsBits w ω) (hα : RatFitsBits u α) (ha : RatFitsBits v a) (hb : RatFitsBits v b) :
    let T := partIIDecisionThresholdsRat (partIIDecisionBits α a b) ω α a b
    let W := w+4*u+7*v+24
    RatFitsBits W T.1 ∧ RatFitsBits W T.2 := by
  intro T W
  have hδ := ratFitsBits_sub hb ha
  have h₄ : RatFitsBits 3 (4 : ℚ) := by unfold RatFitsBits; decide
  have h₃₂ : RatFitsBits 6 (32 : ℚ) := by unfold RatFitsBits; decide
  have hD := ratFitsBits_div_total (ratFitsBits_mul hα hδ) h₃₂
  have hP := sufficientDyadicBits_le_of_fitsBits 0 hD
  change partIIDecisionBits α a b≤0+(u+(v+v+1)+6) at hP
  have hT := ratFitsBits_div_total (ratFitsBits_mul hα hδ) h₄
  have hHa := ratFitsBits_add (ratFitsBits_add hω (ratFitsBits_mul hα ha)) hT
  have hHb := ratFitsBits_sub (ratFitsBits_add hω (ratFitsBits_mul hα hb)) hT
  have hLa := ratFitsBits_roundDyadic hHa (partIIDecisionBits α a b)
  have hLb := ratFitsBits_neg (ratFitsBits_roundDyadic (ratFitsBits_neg hHb) (partIIDecisionBits α a b))
  have hFit : w+(u+v)+1+(u+(v+v+1)+3)+1+2*partIIDecisionBits α a b+2≤W := by
    dsimp only [W]
    omega
  exact ⟨ratFitsBits_mono hFit hLa,ratFitsBits_mono hFit hLb⟩

end QMA1D

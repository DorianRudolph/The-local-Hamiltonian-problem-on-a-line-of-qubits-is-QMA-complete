import QMA1D.DyadicXYZVerifier
import QMA1D.PaperPartII

/-! The paper's output needs only an inverse-polynomial number of local Pauli test rounds. -/

namespace QMA1D

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

noncomputable section

private theorem abs_field_le_of_length_two {n : ℕ} (H : XYZChain n) (i : Fin n) (a : PauliAxis)
    (h : Real.sqrt (∑ b, (H.field i b)^2)<2) : |H.field i a|≤2 := by
  have hS : 0≤∑ b, (H.field i b)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA : (H.field i a)^2≤∑ b, (H.field i b)^2 :=
    Finset.single_le_sum (f := fun b => (H.field i b)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  exact ((sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp (by rwa [sq_abs,Real.sq_sqrt hS])).trans h.le

/-- Exact bounded output coefficients admit an integer representation on their common mesh. -/
theorem dyadicXYZChain_fixedExchange_encoding {n : ℕ} (H : XYZChain n) (p : ℕ)
    (hS : H.scalar=0) (hEx : ∀ e a, H.exchange e a=fixedPhysicalExchange e.val a)
    (hMesh : ∀ i a, ∃ z : ℤ, H.field i a=(z : ℝ)/2^p) :
    ∃ B : DyadicXYZChain n, B.exponent=p ∧ B.toXYZ=H := by
  apply dyadicXYZChain_exists_of_mesh
  intro r
  rcases r with _ | ⟨e,a⟩ | ⟨i,a⟩
  · exact ⟨0,by simp [xyzTermCoefficient,hS]⟩
  · simp only [xyzTermCoefficient,hEx,fixedPhysicalExchange]
    split
    · refine ⟨-((2 : ℤ)^p),?_⟩
      push_cast
      rw [neg_div,div_self (by positivity)]
    · exact ⟨0,by simp⟩
  · exact hMesh i a

theorem DyadicXYZChain.verifierNormalization_linear {n : ℕ} (H : DyadicXYZChain n)
    (h : ∀ t, |xyzTermCoefficient H.toXYZ t|≤2) :
    let L : ℚ := (2 : ℚ)^dyadicVerifierSamplingBits H.coefficientList/(2 : ℚ)^H.exponent
    (L : ℝ)≤24*(n : ℝ)+5 := by
  intro L
  let z := H.coefficientList
  have hL : (L : ℝ)≤2*((z.map Int.natAbs).sum : ℝ)/(2 : ℝ)^H.exponent+1 := by
    have h' := (Rat.cast_le (K := ℝ)).mpr (dyadicVerifierNormalization_upper z H.exponent)
    simpa only [Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat,
      Rat.cast_pow,L,z] using h'
  have hList : (z.map Int.natAbs).sum =
      ∑ i : Fin (xyzPauliTermCount n), (H.coefficient ((xyzPauliTermIndex n).symm i)).natAbs := by
    simp only [z,DyadicXYZChain.coefficientList,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
  have hCoeff : ∀ t, xyzTermCoefficient H.toXYZ t=(H.coefficient t : ℝ)/(2 : ℝ)^H.exponent := by
    rintro (_|(_|_)) <;> rfl
  have hSum : ((z.map Int.natAbs).sum : ℝ)/(2 : ℝ)^H.exponent≤2*xyzPauliTermCount n := by
    rw [hList,Nat.cast_sum,Finset.sum_div]
    calc
      _ ≤ ∑ _ : Fin (xyzPauliTermCount n), (2 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have hI := h ((xyzPauliTermIndex n).symm i)
        rwa [hCoeff,abs_div,abs_of_nonneg (by positivity : 0≤(2 : ℝ)^H.exponent),
          ← Int.cast_abs,← Nat.cast_natAbs] at hI
      _ = _ := by simp [nsmul_eq_mul,mul_comm]
  have hLen : xyzPauliTermCount n≤6*n+1 := by unfold xyzPauliTermCount; omega
  have hLenR : (xyzPauliTermCount n : ℝ)≤6*(n : ℝ)+1 := by exact_mod_cast hLen
  rw [mul_div_assoc] at hL
  linarith only [hL,hSum,hLenR]

theorem DyadicXYZChain.verifierNormalization_fixedExchange {n : ℕ} (H : DyadicXYZChain n)
    (hS : H.toXYZ.scalar=0) (hEx : ∀ e a, H.toXYZ.exchange e a=fixedPhysicalExchange e.val a)
    (hF : ∀ i, Real.sqrt (∑ a, (H.toXYZ.field i a)^2)<2) :
    let L : ℚ := (2 : ℚ)^dyadicVerifierSamplingBits H.coefficientList/(2 : ℚ)^H.exponent
    (L : ℝ)≤24*(n : ℝ)+5 := by
  apply H.verifierNormalization_linear
  rintro (_|⟨e,a⟩|⟨i,a⟩)
  · simp [xyzTermCoefficient,hS]
  · simp only [xyzTermCoefficient,hEx,fixedPhysicalExchange]
    split <;> norm_num
  · exact abs_field_le_of_length_two H.toXYZ i a (hF i)

theorem PartIIOutputSpec.dyadicXYZChain {m : ℕ} {Ein α δ : ℝ} {H : XYZChain (referenceChainLength m)}
    {ω : ℚ} (h : PartIIOutputSpec Ein α δ H ω) :
    ∃ B : DyadicXYZChain (referenceChainLength m), B.toXYZ=H := by
  obtain ⟨p,_,hF⟩ := h.common_dyadic_mesh
  obtain ⟨B,_,hB⟩ := dyadicXYZChain_fixedExchange_encoding H p h.scalar_zero h.exchange_word hF
  exact ⟨B,hB⟩

end
end QMA1D

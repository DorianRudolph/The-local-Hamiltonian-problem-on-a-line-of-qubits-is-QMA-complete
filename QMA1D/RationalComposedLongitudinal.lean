import QMA1D.RationalComposedCompiler
import QMA1D.RationalLongitudinalReduction

/-! Compose the executable reductions with the longitudinal compilation of Part II. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure PartIILongitudinalParameters where
  chart : Bool
  rotationBound : ℕ
  rotationMinimum : ℕ
  scale : ℚ
  coefficientBound : ℕ
  coefficientMinimum : ℕ

def RationalXYZChain.withoutLongitudinal {n : ℕ} (H : RationalXYZChain n) : RationalXYZChain n :=
  {H with field := fun i a => if a=.Z then 0 else H.field i a}

def rationalComposeLongitudinalXYZ {n : ℕ} (p : PartIRationalParameters) (q : PartIILongitudinalParameters)
    (hn : 2≤n) (a b : ℚ) (H : Fin (n-1) → Matrix (Fin 64) (Fin 64) GaussianRat) :
    RationalXYZChain (referenceChainLength (nPath n-1)) × (ℚ × ℚ) :=
  let (F,B) := partIRationalCompute p hn (b-a) H
  let T := partIRationalThresholds F B a b
  let U := (partIRationalNormalize F B).cast (pathSize_succ hn).symm
  let (A,ω) := partIICompileXYZLongitudinal q.chart q.rotationBound q.rotationMinimum q.scale
    (T.2-T.1) q.coefficientBound q.coefficientMinimum U.withoutLongitudinal (fun i => U.field i .Z)
  (A,partIICompileThresholds (nPath n-1) (q.scale/2) ω T.1 T.2)

noncomputable section

theorem RationalXYZChain.longitudinal_decomposition {m : ℕ} (H : RationalXYZChain (m+1)) :
    xyzAddLongitudinal H.withoutLongitudinal.interpret (fun i => (H.field i .Z : ℝ))=H.interpret := by
  cases H
  unfold xyzAddLongitudinal RationalXYZChain.interpret RationalXYZChain.withoutLongitudinal
  congr 1
  funext i a
  cases a <;> simp [xyzAddLongitudinal,RationalXYZChain.interpret,RationalXYZChain.withoutLongitudinal]

theorem rationalComposeLongitudinalXYZ_promises :
    ∃ (p : PartIRationalParameters) (q : PartIILongitudinalParameters), p.positiveScales ∧ 0<q.scale ∧
      ∀ (inp : HNNInput) {a b : ℚ}, (a : ℝ)=inp.a → (b : ℝ)=inp.b →
        ∀ H : Fin (inp.n-1) → Matrix (Fin 64) (Fin 64) GaussianRat,
          (∀ e, (H e).map gaussianRatComplex=inp.bond e) →
          let R := rationalComposeLongitudinalXYZ p q inp.hn a b H
          let Q := R.1.interpret
          let T := R.2
          let B := partIRationalNormalizer p inp.n (b-a)
          Q.scalar=0 ∧ (∀ e j, Q.exchange e j=fixedPhysicalExchange e.val j) ∧
          (∀ i, Real.sqrt (∑ a, (Q.field i a)^2)<2) ∧
          (Emin inp.totalHamiltonian ≤ inp.a → Emin Q.toMatrix≤(T.1 : ℝ)) ∧
          (inp.b ≤ Emin inp.totalHamiltonian → (T.2 : ℝ)≤Emin Q.toMatrix) ∧
          (partIIEnergyScale (q.scale/2) : ℝ)*inp.δ^3/(16*(B : ℝ)^3*(nPath inp.n : ℝ)^6)≤(T.2 : ℝ)-(T.1 : ℝ) ∧
          (∃ bits : ℕ, ∀ i j, ∃ z : ℤ, Q.field i j=(z : ℝ)/2^bits) := by
  obtain ⟨p,hPositive,hI⟩ := partIRationalHandoff_spec
  obtain ⟨chart,Crot,prot,c₀,C,p₀,hc₀,hII⟩ := partIICompileXYZLongitudinal_output
  let q : PartIILongitudinalParameters := ⟨chart,Crot,prot,c₀,C,p₀⟩
  refine ⟨p,q,hPositive,hc₀,?_⟩
  intro inp a b ha hb H hH R Q T B
  let F := (partIRationalCompute p inp.hn (b-a) H).1
  let S := partIRationalNormalize F B
  let V := partIRationalThresholds F B a b
  let m := nPath inp.n-1
  let U := S.cast (pathSize_succ inp.hn).symm
  obtain ⟨hB,hS,hJ,hF,hYes,hNo,hGap⟩ := hI inp ha hb H hH
  change 1≤B at hB
  change V.2-V.1=(b-a)/(2*B) at hGap
  have hd : ((b-a : ℚ) : ℝ)=inp.δ := by simp only [Rat.cast_sub,hb,ha,HNNInput.δ]
  have hδP : 0<b-a := Rat.cast_pos.mp (by rw [hd]; exact inp.hδ_pos)
  have hδ₁ : b-a≤1 := (Rat.cast_le (K := ℝ)).mp (by rw [hd,Rat.cast_one]; exact inp.hδ_le)
  have hBP : 0<B := zero_lt_one.trans_le hB
  have hD₀ : 0<V.2-V.1 := by rw [hGap]; exact div_pos hδP (by positivity)
  have hD₁ : V.2-V.1≤1 := by
    rw [hGap]
    refine div_le_one_of_le₀ (hδ₁.trans ?_) (by positivity)
    linarith only [hB]
  have hUS : U.scalar=0 := (cast_rationalXYZ_scalar _ S).trans hS
  obtain ⟨hUJ,hUF⟩ := cast_rationalXYZ_coefficients (pathSize_succ inp.hn).symm S
    (fun e j => by exact_mod_cast hJ e j) (fun i j => by exact_mod_cast hF i j)
  have hBG (i a) : |U.withoutLongitudinal.field i a|≤1 := by
    by_cases h : a=.Z
    · simp [RationalXYZChain.withoutLongitudinal,h]
    · simpa only [RationalXYZChain.withoutLongitudinal,ite_eq_right h] using hUF i a
  have hSpec := hII hD₀ hD₁ U.withoutLongitudinal hUS hUJ hBG (fun i => U.field i .Z) (fun i => hUF i .Z)
  dsimp only at hSpec
  rw [U.longitudinal_decomposition,cast_rationalXYZ_energy] at hSpec
  obtain ⟨hYes',hNo',hMargin⟩ := partIICompileThresholds_of_spec (div_pos hc₀ (by norm_num)) (sub_pos.mp hD₀) _ _ _ hSpec
  have hMargin' : (partIIEnergyScale (q.scale/2) : ℝ)*inp.δ^3/(16*(B : ℝ)^3*(nPath inp.n : ℝ)^6)≤(T.2 : ℝ)-(T.1 : ℝ) := by
    refine le_trans ?_ hMargin
    have hc : (m+1 : ℝ)=(nPath inp.n : ℝ) := by exact_mod_cast pathSize_succ inp.hn
    have hV : (V.2 : ℝ)-(V.1 : ℝ)=inp.δ/(2*(B : ℝ)) := by
      rw [← Rat.cast_sub,hGap]
      simp only [Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,hd]
    rw [hV,hc]
    apply le_of_eq
    have hB₀ : (B : ℝ)≠0 := (Rat.cast_pos.mpr hBP).ne'
    dsimp only [q]
    field_simp [hB₀] <;> ring
  refine ⟨hSpec.scalar_zero,hSpec.exchange_word,hSpec.local_field_length,
    fun h => hYes' (hYes h),fun h => hNo' (hNo h),hMargin',?_⟩
  obtain ⟨bits,_,hmesh⟩ := hSpec.common_dyadic_mesh
  exact ⟨bits,hmesh⟩

end
end QMA1D

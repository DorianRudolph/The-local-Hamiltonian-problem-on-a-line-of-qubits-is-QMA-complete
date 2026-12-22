import QMA1D.RationalPartIHandoff
import QMA1D.RationalPartIGrowth
import QMA1D.RationalPartIIXYZ

/-! Compose the two executable coefficient maps and their rational thresholds. -/

namespace QMA1D

open Matrix

def RationalXYZChain.cast {n n' : ℕ} (e : n=n') (H : RationalXYZChain n) : RationalXYZChain n' :=
  e ▸ H

theorem pathSize_succ {n : ℕ} (hn : 2≤n) : nPath n-1+1=nPath n := by
  unfold nPath
  omega

def rationalComposeXYZ {n : ℕ} (p : PartIRationalParameters) (c₀ : ℚ) (C p₀ : ℕ) (hn : 2≤n) (a b : ℚ)
    (H : Fin (n-1) → Matrix (Fin 64) (Fin 64) GaussianRat) :
    RationalXYZChain (referenceChainLength (nPath n-1)) × (ℚ × ℚ) :=
  let (F,B) := partIRationalCompute p hn (b-a) H
  let T := partIRationalThresholds F B a b
  let Q := (partIRationalNormalize F B).cast (pathSize_succ hn).symm
  let (A,ω) := partIICompileXYZ c₀ (T.2-T.1) C p₀ Q
  (A,partIICompileThresholds (nPath n-1) c₀ ω T.1 T.2)

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem cast_rationalXYZ_scalar {n n' : ℕ} (e : n=n') (Q : RationalXYZChain n) :
    (Q.cast e).scalar=Q.scalar := by cases e; rfl

theorem cast_rationalXYZ_coefficients {n n' : ℕ} (e : n=n') (Q : RationalXYZChain n)
    (hJ : ∀ i j, |Q.exchange i j|≤1) (hF : ∀ i j, |Q.field i j|≤1) :
    (∀ i j, |(Q.cast e).exchange i j|≤1) ∧ (∀ i j, |(Q.cast e).field i j|≤1) := by
  cases e
  exact ⟨hJ,hF⟩

theorem cast_rationalXYZ_energy {n n' : ℕ} (e : n=n') (Q : RationalXYZChain n) :
    Emin (Q.cast e).interpret.toMatrix=Emin Q.interpret.toMatrix := by cases e; rfl

theorem rationalComposeXYZ_promises :
    ∃ (p : PartIRationalParameters) (c₀ : ℚ) (C p₀ : ℕ), p.positiveScales ∧ 0<c₀ ∧
      ∀ (inp : HNNInput) {a b : ℚ}, (a : ℝ)=inp.a → (b : ℝ)=inp.b →
        ∀ H : Fin (inp.n-1) → Matrix (Fin 64) (Fin 64) GaussianRat,
          (∀ e, (H e).map gaussianRatComplex=inp.bond e) →
          let R := rationalComposeXYZ p c₀ C p₀ inp.hn a b H
          let Q := R.1.interpret
          let T := R.2
          let B := partIRationalNormalizer p inp.n (b-a)
          Q.scalar=0 ∧ (∀ e j, Q.exchange e j=fixedPhysicalExchange e.val j) ∧
          (∀ i, Real.sqrt (∑ a, (Q.field i a)^2)<2) ∧
          (Emin inp.totalHamiltonian ≤ inp.a → Emin Q.toMatrix≤(T.1 : ℝ)) ∧
          (inp.b ≤ Emin inp.totalHamiltonian → (T.2 : ℝ)≤Emin Q.toMatrix) ∧
          (partIIEnergyScale c₀ : ℝ)*inp.δ^3/(16*(B : ℝ)^3*(nPath inp.n : ℝ)^6)≤(T.2 : ℝ)-(T.1 : ℝ) ∧
          (∃ bits : ℕ, ∀ i j, ∃ z : ℤ, Q.field i j=(z : ℝ)/2^bits) := by
  obtain ⟨p,hPositive,hI⟩ := partIRationalHandoff_spec
  obtain ⟨c₀,C,p₀,hc₀,hII⟩ := partIICompileXYZ_output
  refine ⟨p,c₀,C,p₀,hPositive,hc₀,?_⟩
  intro inp a b ha hb H hH R Q T B
  let F := (partIRationalCompute p inp.hn (b-a) H).1
  let U := partIRationalNormalize F B
  let V := partIRationalThresholds F B a b
  obtain ⟨hB,hS,hJ,hF,hYes,hNo,hGap⟩ := hI inp ha hb H hH
  change 1≤B at hB
  change V.2-V.1=(b-a)/(2*B) at hGap
  have hd : ((b-a : ℚ) : ℝ)=inp.δ := by simp only [Rat.cast_sub,hb,ha,HNNInput.δ]
  have hδP : 0<b-a := Rat.cast_pos.mp (by rw [hd]; exact inp.hδ_pos)
  have hδ₁ : b-a≤1 := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [hd,Rat.cast_one]
    exact inp.hδ_le
  have hBP : 0<B := zero_lt_one.trans_le hB
  have hD₀ : 0<V.2-V.1 := by rw [hGap]; exact div_pos hδP (by positivity)
  have hD₁ : V.2-V.1≤1 := by
    rw [hGap]
    refine div_le_one_of_le₀ (hδ₁.trans ?_) (by positivity)
    linarith only [hB]
  let m := nPath inp.n-1
  let P := U.cast (pathSize_succ inp.hn).symm
  have hPS : P.scalar=0 := (cast_rationalXYZ_scalar _ U).trans hS
  obtain ⟨hPJ,hPF⟩ := cast_rationalXYZ_coefficients (pathSize_succ inp.hn).symm U
    (fun e j => by exact_mod_cast hJ e j) (fun i j => by exact_mod_cast hF i j)
  have hPE : Emin P.interpret.toMatrix=Emin U.interpret.toMatrix := cast_rationalXYZ_energy _ _
  have hSpec := hII hD₀ hD₁ P hPS hPJ hPF
  obtain ⟨hY,hN,hBGap⟩ := partIICompileXYZ_decision_of_spec hc₀ (sub_pos.mp hD₀) P hSpec
  have hBGap' : (partIIEnergyScale c₀ : ℝ)*inp.δ^3/(16*(B : ℝ)^3*(nPath inp.n : ℝ)^6)≤(T.2 : ℝ)-(T.1 : ℝ) := by
    refine le_trans ?_ hBGap
    have hc : (m+1 : ℝ)=(nPath inp.n : ℝ) := by
      exact_mod_cast pathSize_succ inp.hn
    have hV : (V.2 : ℝ)-(V.1 : ℝ)=inp.δ/(2*(B : ℝ)) := by
      rw [← Rat.cast_sub,hGap]
      simp only [Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,hd]
    rw [hV,hc]
    apply le_of_eq
    have hB₀ : (B : ℝ)≠0 := (Rat.cast_pos.mpr hBP).ne'
    field_simp [hB₀] <;> ring
  refine ⟨hSpec.scalar_zero,hSpec.exchange_word,hSpec.local_field_length,?_,?_,hBGap',?_⟩
  · intro h
    apply hY
    rw [hPE]
    exact hYes h
  · intro h
    apply hN
    rw [hPE]
    exact hNo h
  · obtain ⟨bits,_,hmesh⟩ := hSpec.common_dyadic_mesh
    exact ⟨bits,hmesh⟩

end
end QMA1D

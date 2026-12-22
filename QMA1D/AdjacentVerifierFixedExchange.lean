import QMA1D.AdjacentVerifierReduction
import QMA1D.PaperPartII

/-! Compose the explicit eight-state circuit Hamiltonian with both physical reductions. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

noncomputable section

/-- The spectral decision promises of any adjacent circuit reduce to the fixed-exchange chain
with the paper's linear enlargement and a uniform inverse-polynomial promise margin. -/
theorem adjacentVerifier_fixedExchange_reduction :
    ∃ c : ℝ, 0<c ∧ ∃ d : ℕ,
      ∀ {width : ℕ} (hw : 2≤width) (ancillas : ℕ) (ha : ancillas≤width)
        (gates : List (Fin (width-1) × Matrix (Fin 4) (Fin 4) ℂ)),
        (∀ g∈gates, g.2ᴴ*g.2=1) →
        let L := 2*width*(gates.length+1)
        ∃ (n : ℕ) (H : XYZChain n) (a b : ℚ),
          n=54977*L-54896 ∧ H.scalar=0 ∧
          (∀ e axis, H.exchange e axis=fixedPhysicalExchange e.val axis) ∧
          (∀ i, Real.sqrt (∑ axis, (H.field i axis)^2)<2) ∧
          (adjacentVerifierAccepts ancillas gates → Emin H.toMatrix≤(a : ℝ)) ∧
          (adjacentVerifierRejects ancillas gates → (b : ℝ)≤Emin H.toMatrix) ∧
          c/(L : ℝ)^d≤(b : ℝ)-(a : ℝ) ∧
          ∃ p : ℕ, ∀ i axis, ∃ z : ℤ, H.field i axis=(z : ℝ)/2^p := by
  obtain ⟨C,hC,hNorm⟩ := hnnCompileNormalizer_poly
  obtain ⟨U,hU,q,hPath⟩ := exists_pathNormalization_polynomial
  obtain ⟨σ,hσ,hReduction⟩ := composed_decision_reduction_from_chart
    (fun t ht => (certifiedPhysicalResponseChart t ht).1.exists)
  let k := 3*q+9
  let κ : ℝ := (σ : ℝ)/(16*U^3*(4229 : ℝ)^6)
  have hσR : 0<(σ : ℝ) := Rat.cast_pos.mpr hσ
  have hκ : 0<κ := div_pos hσR (by positivity)
  have hCR : 0<(C : ℝ) := Rat.cast_pos.mpr hC
  refine ⟨κ/(168*(C : ℝ))^k,by positivity,21*k,?_⟩
  intro width hw ancillas ha gates hGate L
  let rounds := gates.length+1
  let N := (hnnCompiledClockTrace width rounds).length+1
  let B := hnnCompileNormalizer L N
  obtain ⟨K,hSize,hδ,hYes,hNo⟩ := hnnAdjacentVerifier_reduction hw ancillas ha gates hGate
  have hL : 1≤L := by
    change 1≤2*width*rounds
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.succ_pos _)
  have hLR : 0<(L : ℝ) := Nat.cast_pos.mpr hL
  have hN : N≤hnnClockScanLimit L+1 := Nat.succ_le_succ (hnnCompiledClockTrace_length_le width rounds)
  have hB : (B : ℝ)≤(C : ℝ)*(L : ℝ)^17 := by
    have h := Rat.cast_le (K := ℝ).mpr (hNorm L N hL hN)
    simpa only [B,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast] using h
  have hδLower : 1/(168*(C : ℝ)*(L : ℝ)^20)≤K.δ := by
    refine le_trans ?_ hδ
    apply div_le_div_of_nonneg_left (by norm_num) (by dsimp only [B,hnnCompileNormalizer]; push_cast; positivity)
    calc
      168*(L : ℝ)^3*(B : ℝ) ≤ 168*(L : ℝ)^3*((C : ℝ)*(L : ℝ)^17) := by gcongr
      _ = _ := by ring
  have hX : (K.n : ℝ)/K.δ≤(168*(C : ℝ))*(L : ℝ)^21 := by
    have hDen : 0<168*(C : ℝ)*(L : ℝ)^20 := by positivity
    have hδP : 0<K.δ := K.hδ_pos
    rw [hSize]
    calc
      _ ≤ (L : ℝ)/(1/(168*(C : ℝ)*(L : ℝ)^20)) :=
        div_le_div_of_nonneg_left hLR.le (one_div_pos.mpr hDen) hδLower
      _ = _ := by rw [div_div_eq_mul_div,div_one]; ring
  obtain ⟨p,hP,hPB,hExchange,hField⟩ := hPath K
  obtain ⟨H,ω,T,hSpec,hYes',hNo',hGap⟩ := hReduction K ((2 : ℝ)^p) hP hExchange hField
  have hGrow := (composedPromiseGrowth K hP hU hσR hPB).trans hGap
  have hnK : 0<(K.n : ℝ) := by rw [hSize]; exact hLR
  have hXpos : 0<(K.n : ℝ)/K.δ := div_pos hnK K.hδ_pos
  have hFinal : (κ/(168*(C : ℝ))^k)/(L : ℝ)^(21*k)≤(T.2 : ℝ)-(T.1 : ℝ) := by
    refine le_trans ?_ hGrow
    calc
      _ = κ/((168*(C : ℝ))^k*(L : ℝ)^(21*k)) := div_div _ _ _
      _ = κ/((168*(C : ℝ))*(L : ℝ)^21)^k := by simp only [mul_pow,pow_mul,mul_assoc]
      _ ≤ _ := div_le_div_of_nonneg_left hκ.le (pow_pos hXpos _)
        (pow_le_pow_left₀ (div_nonneg hnK.le K.hδ_pos.le) hX k)
  have hCount : referenceChainLength (nPath K.n-1)=54977*L-54896 := by
    rw [composedReduction_qubit_count,hSize]
  obtain ⟨hScalar,hExchangeWord,_,hLength,_,_,_,hMesh⟩ := hSpec
  obtain ⟨s,_,hS⟩ := hMesh
  exact ⟨_,H,T.1,T.2,hCount,hScalar,hExchangeWord,hLength,fun h => hYes' (hYes h),
    fun h => hNo' (hNo h),hFinal,⟨s,hS⟩⟩

end
end QMA1D

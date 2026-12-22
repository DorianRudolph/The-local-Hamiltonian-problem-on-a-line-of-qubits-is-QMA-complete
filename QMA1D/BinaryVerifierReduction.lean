import QMA1D.BinaryHNNComposition
import QMA1D.RationalVerifierReduction

/-! The finite verifier feeds the binary implementations of both fixed-exchange reductions. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def binaryHNNComposeXYZ {w : ℕ} (p : PartIRationalParameters) (c₀ : ℚ) (C p₀ : ℕ)
    (hw : 2≤w) (ancillas : ℕ) (g : FiniteAdjacentCircuit w) :
    BinaryFixedExchangeInstance (referenceChainLength (nPath (2*w*(g.length+1))-1)) × ℕ :=
  binaryHNNMapOfVerifier (binaryComposeXYZ p (binaryEncodeRational c₀) C p₀) hw ancillas g

theorem binaryComposeXYZ_certified (p : PartIRationalParameters) (hp : p.positiveScales) (c₀ : ℚ) (C p₀ : ℕ) :
    BinaryHNNMap.Certified (binaryComposeXYZ p (binaryEncodeRational c₀) C p₀) (rationalComposeXYZ p c₀ C p₀) := by
  obtain ⟨A,D,h⟩ := binaryComposeXYZ_spec p hp C p₀
  obtain ⟨c,hC⟩ := finiteRatEntryBits (fun _ : Unit => c₀)
  refine ⟨A*(c+1)^D,D,?_⟩
  intro x w u g a b H hg hge hGap ha hb hH R Q
  let k := binaryEncodeRational c₀
  have hk : k.Canonical ∧ RatFitsBits (u+c) k.value := ⟨binaryEncodeRational_canonical _,
    (binaryEncodeRational_exact _).symm ▸ ratFitsBits_mono (Nat.le_add_left ..) (hC ())⟩
  obtain ⟨hQ,hT,hA,hB,hF,hJ,hCost⟩ := h x w (u+c) k g a b H hk hg hge hGap
    ⟨ha.1,ratFitsBits_mono (Nat.le_add_right ..) ha.2⟩ ⟨hb.1,ratFitsBits_mono (Nat.le_add_right ..) hb.2⟩ hH
  have hVal : k.value=c₀ := binaryEncodeRational_exact _
  refine ⟨?_,?_,hA,hB,hF,hJ,?_⟩
  · rw [hVal] at hQ
    exact hQ
  · rw [hVal] at hT
    exact hT
  · let s := binaryComposeXYZSize (x,w,u)
    have hSize : binaryComposeXYZSize (x,w,u+c)+1≤(c+1)*(s+1) := by
      change partIBinaryInputMeasure x w+(u+c)+1≤_
      have hs : s=partIBinaryInputMeasure x w+u := rfl
      calc
        _ = (s+1)+c := by omega
        _ ≤ (s+1)+c*(s+1) := Nat.add_le_add_left (Nat.le_mul_of_pos_right c (Nat.succ_pos _)) _
        _ = _ := by ring
    exact hCost.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSize D)).trans_eq (by rw [mul_pow,Nat.mul_assoc]))

theorem binaryHNNComposeXYZ_spec (p : PartIRationalParameters) (hp : p.positiveScales) (c₀ : ℚ) (C p₀ : ℕ) :
    ∃ c d : ℕ, ∀ {w : ℕ} (hw : 2≤w) (ancillas : ℕ) (_ha : ancillas≤w) (g : FiniteAdjacentCircuit w),
      let R := binaryHNNComposeXYZ p c₀ C p₀ hw ancillas g
      let Q := hnnCompileFixedExchange p c₀ C p₀ hw ancillas g
      R.1.chain.value=Q.1 ∧ (R.1.lower.value,R.1.upper.value)=Q.2 ∧
        R.1.lower.Canonical ∧ R.1.upper.Canonical ∧
        (∀ i a, (R.1.chain.field i a).Canonical) ∧ (∀ i a, (R.1.chain.exchange i a).Canonical) ∧
        R.2≤c*(w+g.length+1)^d := by
  obtain ⟨c,d,h⟩ := binaryHNNMapOfVerifier_spec _ _ (binaryComposeXYZ_certified p hp c₀ C p₀)
  exact ⟨c,d,fun hw anc _ g => h hw anc g⟩

noncomputable section

theorem binaryHNNCompileFixedExchange_promises :
    ∃ (p : PartIRationalParameters) (c₀ : ℚ) (C p₀ : ℕ) (c : ℝ) (d A D : ℕ),
      0<c ∧ ∀ {w : ℕ} (hw : 2≤w) (ancillas : ℕ), ancillas≤w → ∀ g : FiniteAdjacentCircuit w,
        let L := 2*w*(g.length+1)
        let R := binaryHNNComposeXYZ p c₀ C p₀ hw ancillas g
        let Q := R.1.chain.value.interpret
        referenceChainLength (nPath L-1)=54977*L-54896 ∧ Q.scalar=0 ∧
        (∀ e a, Q.exchange e a=fixedPhysicalExchange e.val a) ∧
        (∀ i, Real.sqrt (∑ a, (Q.field i a)^2)<2) ∧
        (adjacentVerifierAccepts ancillas (hnnExactAdjacentCircuit g) → Emin Q.toMatrix≤(R.1.lower.value : ℝ)) ∧
        (adjacentVerifierRejects ancillas (hnnExactAdjacentCircuit g) → (R.1.upper.value : ℝ)≤Emin Q.toMatrix) ∧
        c/(L : ℝ)^d≤(R.1.upper.value : ℝ)-(R.1.lower.value : ℝ) ∧
        (∃ bits : ℕ, ∀ i j, ∃ z : ℤ, Q.field i j=(z : ℝ)/2^bits) ∧
        R.2≤A*(w+g.length+1)^D := by
  obtain ⟨p,c₀,C,p₀,c,d,hp,_,hc,h⟩ := hnnCompileFixedExchange_promises
  obtain ⟨A,D,hBin⟩ := binaryHNNComposeXYZ_spec p hp c₀ C p₀
  refine ⟨p,c₀,C,p₀,c,d,A,D,hc,?_⟩
  intro w hw anc ha g L Out Q
  obtain ⟨he,hT,_,_,_,_,hCost⟩ := hBin hw anc ha g
  obtain ⟨hL,hS,hEx,hF,hY,hN,hGap,hMesh⟩ := h hw anc ha g
  let S := hnnCompileFixedExchange p c₀ C p₀ hw anc g
  have hTa : Out.1.lower.value=S.2.1 := congrArg Prod.fst hT
  have hTb : Out.1.upper.value=S.2.2 := congrArg Prod.snd hT
  have hQ : Q=S.1.interpret := congrArg RationalXYZChain.interpret he
  refine ⟨hL,?_,?_,?_,?_,?_,?_,?_,hCost⟩
  · exact hQ.symm ▸ hS
  · exact hQ.symm ▸ hEx
  · exact hQ.symm ▸ hF
  · rw [hQ,hTa]; exact hY
  · rw [hQ,hTb]; exact hN
  · rw [hTa,hTb]; exact hGap
  · exact hQ.symm ▸ hMesh

end

end QMA1D

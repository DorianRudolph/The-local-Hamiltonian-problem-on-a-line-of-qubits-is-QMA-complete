import QMA1D.BinaryComposedLongitudinal
import QMA1D.BinaryHNNComposition
import QMA1D.BinaryPairVerifierReduction
import QMA1D.RationalLongitudinalVerifier
import QMA1D.RationalComposedLongitudinalSupport

/-! Polynomial charged verifier reduction with the designated longitudinal field support. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def binaryHNNCompileLongitudinal {w : ℕ} (p : PartIRationalParameters) (q : PartIILongitudinalParameters)
    (hw : 2≤w) (ancillas : ℕ) (g : FiniteAdjacentCircuit w) :
    BinaryFixedExchangeInstance (referenceChainLength (nPath (2*w*(g.length+1))-1)) × ℕ :=
  binaryHNNMapOfVerifier (binaryComposeLongitudinalXYZ p q) hw ancillas g

theorem binaryComposeLongitudinalXYZ_certified (p : PartIRationalParameters) (hp : p.positiveScales) (q : PartIILongitudinalParameters) :
    BinaryHNNMap.Certified (binaryComposeLongitudinalXYZ p q) (rationalComposeLongitudinalXYZ p q) :=
  binaryComposeLongitudinalXYZ_spec p hp q

theorem binaryComposeLongitudinalXYZ_fixedSupport (p : PartIRationalParameters) (hp : p.positiveScales)
    (q : PartIILongitudinalParameters) (x : PartIRationalSize) (w u : ℕ) (g a b a' b' : BinaryRational)
    (H K : Fin (x.length-1) → Matrix (Fin 64) (Fin 64) BinaryGaussianRat)
    (hg : g.Canonical) (hge : g.value=x.gap) (hδ : b.value-a.value=x.gap) (hδ' : b'.value-a'.value=x.gap)
    (ha : a.Canonical ∧ RatFitsBits u a.value) (hb : b.Canonical ∧ RatFitsBits u b.value)
    (ha' : a'.Canonical ∧ RatFitsBits u a'.value) (hb' : b'.Canonical ∧ RatFitsBits u b'.value)
    (hH : ∀ e i j, (H e i j).fits w) (hK : ∀ e i j, (K e i j).fits w)
    (i : Fin (referenceChainLength (nPath x.length-1))) (j : PauliAxis)
    (hout : ∀ e, i≠referenceLongitudinalSite e ∨ j≠.Z) :
    ((binaryComposeLongitudinalXYZ p q x.length_ge g a b H).1.chain.field i j).value=
      ((binaryComposeLongitudinalXYZ p q x.length_ge g a' b' K).1.chain.field i j).value := by
  obtain ⟨_,_,h⟩ := binaryComposeLongitudinalXYZ_spec p hp q
  have h₁ := congrArg (fun (Z : RationalXYZChain _) => Z.field i j) (h x w u g a b H hg hge hδ ha hb hH).1
  have h₂ := congrArg (fun (Z : RationalXYZChain _) => Z.field i j) (h x w u g a' b' K hg hge hδ' ha' hb' hK).1
  exact h₁.trans ((rationalComposeLongitudinalXYZ_fixedSupport p q x.length_ge a.value b.value a'.value b'.value
    (hδ.trans hδ'.symm) (fun e => (H e).map BinaryGaussianRat.value) (fun e => (K e).map BinaryGaussianRat.value) i j hout).trans h₂.symm)

noncomputable section

theorem binaryHNNCompileLongitudinal_promises :
    ∃ (p : PartIRationalParameters) (q : PartIILongitudinalParameters) (c : ℝ) (d A D : ℕ),
      p.positiveScales ∧ 0<q.scale ∧ 0<c ∧ ∀ {w : ℕ} (hw : 2≤w) (ancillas : ℕ), ancillas≤w → ∀ g : FiniteAdjacentCircuit w,
        let L := 2*w*(g.length+1)
        let R := binaryHNNCompileLongitudinal p q hw ancillas g
        let Q := R.1.chain.value.interpret
        referenceChainLength (nPath L-1)=54977*L-54896 ∧ Q.scalar=0 ∧
        (∀ e a, Q.exchange e a=fixedPhysicalExchange e.val a) ∧
        (∀ i, Real.sqrt (∑ a, (Q.field i a)^2)<2) ∧
        (adjacentVerifierAccepts ancillas (hnnExactAdjacentCircuit g) → Emin Q.toMatrix≤(R.1.lower.value : ℝ)) ∧
        (adjacentVerifierRejects ancillas (hnnExactAdjacentCircuit g) → (R.1.upper.value : ℝ)≤Emin Q.toMatrix) ∧
        c/(L : ℝ)^d≤(R.1.upper.value : ℝ)-(R.1.lower.value : ℝ) ∧
        (∃ bits : ℕ, ∀ i j, ∃ z : ℤ, Q.field i j=(z : ℝ)/2^bits) ∧
        R.2≤A*(w+g.length+1)^D := by
  obtain ⟨p,q,c,d,hp,hq,hc,h⟩ := hnnCompileLongitudinal_promises
  obtain ⟨A,D,hBin⟩ := binaryHNNMapOfVerifier_spec _ _ (binaryComposeLongitudinalXYZ_certified p hp q)
  refine ⟨p,q,c,d,A,D,hp,hq,hc,?_⟩
  intro w hw anc ha g L Out Q
  obtain ⟨he,hT,_,_,_,_,hCost⟩ := hBin hw anc g
  obtain ⟨hL,hS,hEx,hF,hY,hN,hGap,hMesh⟩ := h hw anc ha g
  let S := hnnCompileLongitudinal p q hw anc g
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

def binaryCompilePairLongitudinalVerifier (p : PartIRationalParameters) (q : PartIILongitudinalParameters) :
    BinaryPairVerifierCompiler :=
  routeBinaryVerifier (binaryHNNCompileLongitudinal p q)

theorem binaryCompilePairLongitudinalVerifier_promises :
    ∃ (p : PartIRationalParameters) (q : PartIILongitudinalParameters) (c : ℝ) (d A D : ℕ),
      p.positiveScales ∧ 0<q.scale ∧ 0<c ∧
        BinaryPairVerifierCompiler.Promises (binaryCompilePairLongitudinalVerifier p q) c d A D := by
  obtain ⟨p,q,c,d,a,d₀,hp,hq,hc,h⟩ := binaryHNNCompileLongitudinal_promises
  obtain ⟨A,D,h'⟩ := routeBinaryVerifier_promises (binaryHNNCompileLongitudinal p q) hc h
  exact ⟨p,q,c,d,A,D,hp,hq,hc,h'⟩

end

end QMA1D

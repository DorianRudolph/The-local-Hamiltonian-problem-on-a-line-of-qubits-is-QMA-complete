import QMA1D.RationalVerifierReduction
import QMA1D.RationalComposedLongitudinal

/-! The effective finite-verifier reduction using the longitudinal fixed-exchange family. -/

namespace QMA1D

def hnnCompileLongitudinal {w : ℕ} (p : PartIRationalParameters) (q : PartIILongitudinalParameters)
    (hw : 2≤w) (ancillas : ℕ) (g : FiniteAdjacentCircuit w) :
    RationalXYZChain (referenceChainLength (nPath (2*w*(g.length+1))-1)) × (ℚ × ℚ) :=
  hnnComposeRationalMap (rationalComposeLongitudinalXYZ p q) hw ancillas g

noncomputable section

theorem hnnCompileLongitudinal_promises :
    ∃ (p : PartIRationalParameters) (q : PartIILongitudinalParameters) (c : ℝ) (d : ℕ),
      p.positiveScales ∧ 0<q.scale ∧ 0<c ∧
      ∀ {w : ℕ} (hw : 2≤w) (ancillas : ℕ) (_ha : ancillas≤w) (g : FiniteAdjacentCircuit w),
        let L := 2*w*(g.length+1)
        let R := hnnCompileLongitudinal p q hw ancillas g
        let Q := R.1.interpret
        let T := R.2
        referenceChainLength (nPath L-1)=54977*L-54896 ∧ Q.scalar=0 ∧
        (∀ e a, Q.exchange e a=fixedPhysicalExchange e.val a) ∧
        (∀ i, Real.sqrt (∑ a, (Q.field i a)^2)<2) ∧
        (adjacentVerifierAccepts ancillas (hnnExactAdjacentCircuit g) → Emin Q.toMatrix≤(T.1 : ℝ)) ∧
        (adjacentVerifierRejects ancillas (hnnExactAdjacentCircuit g) → (T.2 : ℝ)≤Emin Q.toMatrix) ∧
        c/(L : ℝ)^d≤(T.2 : ℝ)-(T.1 : ℝ) ∧
        (∃ bits : ℕ, ∀ i j, ∃ z : ℤ, Q.field i j=(z : ℝ)/2^bits) := by
  obtain ⟨p,q,hp,hq,h⟩ := rationalComposeLongitudinalXYZ_promises
  have hC : 0<partIIEnergyScale (q.scale/2) := by unfold partIIEnergyScale; positivity
  obtain ⟨c,d,hc,hs⟩ := hnnComposeRationalMap_promises p hp _ hC (rationalComposeLongitudinalXYZ p q) h
  exact ⟨p,q,c,d,hp,hq,hc,hs⟩

theorem compilePairLongitudinalVerifier_promises :
    ∃ (p : PartIRationalParameters) (q : PartIILongitudinalParameters) (c : ℝ) (d : ℕ),
      p.positiveScales ∧ 0<q.scale ∧ 0<c ∧
      ∀ {w : ℕ} (hw : 2≤w) (ancillas : ℕ) (_ha : ancillas≤w) (g : List (CircuitPairInstruction w)),
        let R := hnnCompileLongitudinal p q hw ancillas (routeCircuit g)
        let Q := R.1.interpret
        let T := R.2
        let L := 2*w*((routeCircuit g).length+1)
        let M := 2*w*(6*w*g.length+1)
        referenceChainLength (nPath L-1)=54977*L-54896 ∧ referenceChainLength (nPath L-1)≤54977*M ∧
        Q.scalar=0 ∧ (∀ e a, Q.exchange e a=fixedPhysicalExchange e.val a) ∧
        (∀ i, Real.sqrt (∑ a, (Q.field i a)^2)<2) ∧
        (pairVerifierAccepts ancillas g → Emin Q.toMatrix≤(T.1 : ℝ)) ∧
        (pairVerifierRejects ancillas g → (T.2 : ℝ)≤Emin Q.toMatrix) ∧
        c/(M : ℝ)^d≤(T.2 : ℝ)-(T.1 : ℝ) ∧
        (∃ bits : ℕ, ∀ i j, ∃ z : ℤ, Q.field i j=(z : ℝ)/2^bits) := by
  obtain ⟨p,q,c,d,hp,hq,hc,h⟩ := hnnCompileLongitudinal_promises
  refine ⟨p,q,c,d,hp,hq,hc,?_⟩
  intro w hw ancillas ha g R Q T L M
  obtain ⟨hSize,hS,hJ,hF,hY,hN,hGap,hMesh⟩ := h hw ancillas ha (routeCircuit g)
  have hr := pairVerifier_routing_promises ancillas g
  have hLM : L≤M := Nat.mul_le_mul_left _ (Nat.succ_le_succ (routeCircuit_length g))
  have hL : 0<L := by
    have hw' : 0<w := by omega
    dsimp only [L]
    positivity
  have hCount : referenceChainLength (nPath L-1)≤54977*M :=
    hSize.trans_le ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ hLM))
  have hMargin : c/(M : ℝ)^d≤c/(L : ℝ)^d :=
    div_le_div_of_nonneg_left hc.le (pow_pos (Nat.cast_pos.mpr hL) _)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hLM) _)
  exact ⟨hSize,hCount,hS,hJ,hF,fun a => hY (hr.1.mpr a),fun b => hN (hr.2.mpr b),hMargin.trans hGap,hMesh⟩


end
end QMA1D

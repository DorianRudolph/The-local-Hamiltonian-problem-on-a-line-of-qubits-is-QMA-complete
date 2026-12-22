import QMA1D.AdjacentCircuitRouting
import QMA1D.AdjacentVerifierFixedExchange
import QMA1D.HNNDyadicCompiler

/-! Route a finite verification circuit and apply the spectral reduction with polynomial size. -/

namespace QMA1D

open Matrix

noncomputable section

def pairVerifierAccepts {w : ℕ} (ancillas : ℕ) (g : List (CircuitPairInstruction w)) : Prop :=
  ∃ x : EuclideanSpace ℂ (Fin w → Bool), ‖x‖=1 ∧
    clockDataMask (hnnWireClean ancillas) x=x ∧
    ‖clockDataMask hnnWireReadoutRejects (evalPairCircuit g x)‖^2≤1/3

def pairVerifierRejects {w : ℕ} (ancillas : ℕ) (g : List (CircuitPairInstruction w)) : Prop :=
  ∀ x : EuclideanSpace ℂ (Fin w → Bool), clockDataMask (hnnWireClean ancillas) x=x →
    (2/3 : ℝ)*‖x‖^2≤‖clockDataMask hnnWireReadoutRejects (evalPairCircuit g x)‖^2

theorem pairVerifier_routing_promises {w : ℕ} (ancillas : ℕ) (g : List (CircuitPairInstruction w)) :
    (adjacentVerifierAccepts ancillas (hnnExactAdjacentCircuit (routeCircuit g)) ↔ pairVerifierAccepts ancillas g) ∧
    (adjacentVerifierRejects ancillas (hnnExactAdjacentCircuit (routeCircuit g)) ↔ pairVerifierRejects ancillas g) := by
  simp only [adjacentVerifierAccepts,adjacentVerifierRejects,pairVerifierAccepts,pairVerifierRejects,routeCircuit_exact,and_self]

theorem pairVerifier_fixedExchange_reduction :
    ∃ c : ℝ, 0<c ∧ ∃ d : ℕ, ∀ {w : ℕ} (hw : 2≤w) (ancillas : ℕ) (ha : ancillas≤w)
      (g : List (CircuitPairInstruction w)),
      let L := 2*w*((routeCircuit g).length+1)
      let M := 2*w*(6*w*g.length+1)
      ∃ (n : ℕ) (H : XYZChain n) (a b : ℚ),
        n=54977*L-54896 ∧ n≤54977*M ∧ H.scalar=0 ∧
        (∀ e axis, H.exchange e axis=fixedPhysicalExchange e.val axis) ∧
        (∀ i, Real.sqrt (∑ axis, (H.field i axis)^2)<2) ∧
        (pairVerifierAccepts ancillas g → Emin H.toMatrix≤(a : ℝ)) ∧
        (pairVerifierRejects ancillas g → (b : ℝ)≤Emin H.toMatrix) ∧
        c/(M : ℝ)^d≤(b : ℝ)-(a : ℝ) ∧
        ∃ p : ℕ, ∀ i axis, ∃ z : ℤ, H.field i axis=(z : ℝ)/2^p := by
  obtain ⟨c,hc,d,h⟩ := adjacentVerifier_fixedExchange_reduction
  refine ⟨c,hc,d,?_⟩
  intro w hw ancillas ha g L M
  let G := hnnExactAdjacentCircuit (routeCircuit g)
  have hG : ∀ a∈G, a.2ᴴ*a.2=1 := by
    intro a ha
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    exact circuitAdjacentGate_isometry u.2
  obtain ⟨n,H,a,b,hN,hScalar,hEx,hFields,hYes,hNo,hGap,hMesh⟩ := h hw ancillas ha G hG
  have he : G.length=(routeCircuit g).length := hnnExactAdjacentCircuit_length _
  rw [he] at hN hGap
  have hLM : L≤M := Nat.mul_le_mul_left _ (Nat.succ_le_succ (routeCircuit_length g))
  have hL : 0<L := by
    have hw' : 0<w := by omega
    dsimp only [L]
    positivity
  have hCount : n≤54977*M := hN.trans_le ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ hLM))
  have hp := pairVerifier_routing_promises ancillas g
  have hDef : c/(M : ℝ)^d≤c/(L : ℝ)^d := by
    apply div_le_div_of_nonneg_left hc.le (pow_pos (Nat.cast_pos.mpr hL) _)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hLM) _
  exact ⟨n,H,a,b,hN,hCount,hScalar,hEx,hFields,fun h => hYes (hp.1.mpr h),fun h => hNo (hp.2.mpr h),
    hDef.trans hGap,hMesh⟩

end
end QMA1D

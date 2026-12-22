import QMA1D.BinaryVerifierReduction
import QMA1D.BinaryCircuitRouting

/-! Polynomial charged reduction from finite arbitrary-wire verifiers. -/

namespace QMA1D

/-- Use the schedule and work count from the same execution of the router. -/
def routedVerifierSchedule {w : ℕ} (g : List (CircuitPairInstruction w)) : FiniteAdjacentCircuit w :=
  (routeCircuitWithWork g).1

theorem routedVerifierSchedule_eq {w : ℕ} (g : List (CircuitPairInstruction w)) :
    routedVerifierSchedule g = routeCircuit g :=
  (routeCircuitWithWork_spec g).1

abbrev BinaryAdjacentVerifierCompiler :=
  ∀ {w : ℕ}, 2 ≤ w → ℕ → (g : FiniteAdjacentCircuit w) →
    BinaryFixedExchangeInstance (referenceChainLength (nPath (2*w*(g.length+1))-1)) × ℕ

def routeBinaryVerifier (f : BinaryAdjacentVerifierCompiler) {w : ℕ} (hw : 2 ≤ w) (ancillas : ℕ)
    (g : List (CircuitPairInstruction w)) :
    BinaryFixedExchangeInstance (referenceChainLength (nPath (2*w*((routedVerifierSchedule g).length+1))-1)) × ℕ :=
  let r := routeCircuitWithWork g
  let R := f hw ancillas r.1
  (R.1,R.2+r.2)

def binaryCompilePairVerifier (p : PartIRationalParameters) (c₀ : ℚ) (C p₀ : ℕ) :
    ∀ {w : ℕ}, (hw : 2 ≤ w) → (ancillas : ℕ) → (g : List (CircuitPairInstruction w)) →
      BinaryFixedExchangeInstance (referenceChainLength (nPath (2*w*((routedVerifierSchedule g).length+1))-1)) × ℕ :=
  routeBinaryVerifier (binaryHNNComposeXYZ p c₀ C p₀)

theorem binaryPairVerifierBudget_polynomial (a d : ℕ) :
    PolynomialResourceBound (fun i : ℕ×ℕ => i.1+i.2)
      (fun i => a*(i.1+6*i.1*i.2+1)^d+32*(i.1+1)^2*(i.2+1)) := by
  let input (i : ℕ×ℕ) := i.1+i.2
  have hw : PolynomialResourceBound input (fun i => i.1) :=
    PolynomialResourceBound.linear 1 (by intro i; unfold input; omega)
  have hg : PolynomialResourceBound input (fun i => i.2) :=
    PolynomialResourceBound.linear 1 (by intro i; unfold input; omega)
  change PolynomialResourceBound input _
  solve_polynomial_resource

noncomputable section

/-- Input specification for the adjacent-gate compiler used by the router. -/
def BinaryAdjacentVerifierCompiler.Promises (f : BinaryAdjacentVerifierCompiler)
    (c : ℝ) (d A D : ℕ) : Prop :=
  ∀ {w : ℕ} (hw : 2≤w) (ancillas : ℕ), ancillas≤w → ∀ g : FiniteAdjacentCircuit w,
    let L := 2*w*(g.length+1)
    let R := f hw ancillas g
    let Q := R.1.chain.value.interpret
    referenceChainLength (nPath L-1)=54977*L-54896 ∧ Q.scalar=0 ∧
    (∀ e a, Q.exchange e a=fixedPhysicalExchange e.val a) ∧
    (∀ i, Real.sqrt (∑ a, (Q.field i a)^2)<2) ∧
    (adjacentVerifierAccepts ancillas (hnnExactAdjacentCircuit g) → Emin Q.toMatrix≤(R.1.lower.value : ℝ)) ∧
    (adjacentVerifierRejects ancillas (hnnExactAdjacentCircuit g) → (R.1.upper.value : ℝ)≤Emin Q.toMatrix) ∧
    c/(L : ℝ)^d≤(R.1.upper.value : ℝ)-(R.1.lower.value : ℝ) ∧
    (∃ bits : ℕ, ∀ i j, ∃ z : ℤ, Q.field i j=(z : ℝ)/2^bits) ∧
    R.2≤A*(w+g.length+1)^D

def BinaryPairVerifierCompiler :=
  ∀ {w : ℕ}, 2 ≤ w → ℕ → (g : List (CircuitPairInstruction w)) →
    BinaryFixedExchangeInstance (referenceChainLength (nPath (2*w*((routedVerifierSchedule g).length+1))-1)) × ℕ

def BinaryPairVerifierCompiler.Promises (f : BinaryPairVerifierCompiler) (c : ℝ) (d A D : ℕ) : Prop :=
  ∀ {w : ℕ} (hw : 2≤w) (ancillas : ℕ), ancillas≤w → ∀ g : List (CircuitPairInstruction w),
    let R := f hw ancillas g
    let Q := R.1.chain.value.interpret
    let L := 2*w*((routedVerifierSchedule g).length+1)
    let M := 2*w*(6*w*g.length+1)
    referenceChainLength (nPath L-1)=54977*L-54896 ∧ referenceChainLength (nPath L-1)≤54977*M ∧
    Q.scalar=0 ∧ (∀ e a, Q.exchange e a=fixedPhysicalExchange e.val a) ∧
    (∀ i, Real.sqrt (∑ a, (Q.field i a)^2)<2) ∧
    (pairVerifierAccepts ancillas g → Emin Q.toMatrix≤(R.1.lower.value : ℝ)) ∧
    (pairVerifierRejects ancillas g → (R.1.upper.value : ℝ)≤Emin Q.toMatrix) ∧
    c/(M : ℝ)^d≤(R.1.upper.value : ℝ)-(R.1.lower.value : ℝ) ∧
    (∃ bits : ℕ, ∀ i j, ∃ z : ℤ, Q.field i j=(z : ℝ)/2^bits) ∧
    R.2≤A*(w+g.length+1)^D

theorem routeBinaryVerifier_promises (f : BinaryAdjacentVerifierCompiler) {c : ℝ} {d a d₀ : ℕ}
    (hc : 0<c) (h : f.Promises c d a d₀) :
    ∃ A D, BinaryPairVerifierCompiler.Promises (routeBinaryVerifier f) c d A D := by
  obtain ⟨A,D,hCost⟩ := binaryPairVerifierBudget_polynomial a d₀
  refine ⟨A,D,?_⟩
  intro w hw anc ha g R Q L M
  let s := routedVerifierSchedule g
  have hs : s=routeCircuit g := routedVerifierSchedule_eq g
  have hlen : s.length≤6*w*g.length := by rw [hs]; exact routeCircuit_length g
  obtain ⟨hSize,hS,hJ,hF,hY,hN,hGap,hMesh,hW⟩ := h hw anc ha s
  have hr := pairVerifier_routing_promises anc g
  rw [← hs] at hr
  have hLM : L≤M := Nat.mul_le_mul_left (2*w) (Nat.succ_le_succ hlen)
  have hL : 0<L := by
    have hw' : 0<w := by omega
    dsimp only [L]
    positivity
  have hCount : referenceChainLength (nPath L-1)≤54977*M :=
    hSize.trans_le ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ hLM))
  have hMargin : c/(M : ℝ)^d≤c/(L : ℝ)^d :=
    div_le_div_of_nonneg_left hc.le (pow_pos (Nat.cast_pos.mpr hL) _)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hLM) _)
  have hB : a*(w+s.length+1)^d₀≤a*(w+6*w*g.length+1)^d₀ :=
    Nat.mul_le_mul_left a (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left hlen w) 1) d₀)
  have hZ := (routeCircuitWithWork_spec g).2
  have hFinal : a*(w+6*w*g.length+1)^d₀+32*(w+1)^2*(g.length+1)≤A*(w+g.length+1)^D := hCost (w,g.length)
  have hWork : R.2≤A*(w+g.length+1)^D := by
    change (f hw anc s).2+(routeCircuitWithWork g).2≤_
    exact (Nat.add_le_add (hW.trans hB) hZ).trans hFinal
  exact ⟨hSize,hCount,hS,hJ,hF,fun a => hY (hr.1.mpr a),fun b => hN (hr.2.mpr b),
    hMargin.trans hGap,hMesh,hWork⟩

theorem binaryCompilePairVerifier_promises :
    ∃ (p : PartIRationalParameters) (c₀ : ℚ) (C p₀ : ℕ) (c : ℝ) (d A D : ℕ),
      0<c ∧ BinaryPairVerifierCompiler.Promises (binaryCompilePairVerifier p c₀ C p₀) c d A D := by
  obtain ⟨p,c₀,C,p₀,c,d,a,d₀,hc,h⟩ := binaryHNNCompileFixedExchange_promises
  obtain ⟨A,D,h'⟩ := routeBinaryVerifier_promises (binaryHNNComposeXYZ p c₀ C p₀) hc h
  exact ⟨p,c₀,C,p₀,c,d,A,D,hc,h'⟩

end
end QMA1D

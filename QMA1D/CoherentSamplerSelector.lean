import QMA1D.ReversibleSamplerFlags
import QMA1D.CoherentSamplerBranches

/-! Include the fair-coin branch in the coherent sampler's reversible selector. -/

namespace QMA1D

open Matrix

theorem ReversibleBitGate.run_involutive {w : ℕ} (g : ReversibleBitGate) (h : g.valid w) :
    Function.Involutive g.run := by
  intro x
  cases g with
  | flip i => simp [ReversibleBitGate.run,Function.update_idem,Function.update_eq_self]
  | copy i j =>
    have hij := h.2.2
    simp only [ReversibleBitGate.run,Function.update_of_ne hij,Function.update_self,Function.update_idem]
    rw [show xor (x i) (xor (x i) (x j))=x j by cases x i <;> cases x j <;> decide,Function.update_eq_self]
  | andInto i j k =>
    have hik := h.2.2.2.2.1
    have hjk := h.2.2.2.2.2
    simp only [ReversibleBitGate.run,Function.update_of_ne hik,Function.update_of_ne hjk,
      Function.update_self,Function.update_idem]
    rw [show xor (x i && x j) (xor (x i && x j) (x k))=x k by
      cases x i <;> cases x j <;> cases x k <;> decide,Function.update_eq_self]

theorem reversibleBitCircuitRun_reverse {w : ℕ} (g : List ReversibleBitGate) (h : ∀ a ∈ g, a.valid w)
    (x : ℕ → Bool) : reversibleBitCircuitRun g.reverse (reversibleBitCircuitRun g x) = x := by
  induction g generalizing x with
  | nil => rfl
  | cons a g ih =>
    simp only [reversibleBitCircuitRun,List.foldl_cons,List.reverse_cons,List.foldl_append,List.foldl_nil]
    change a.run (reversibleBitCircuitRun g.reverse (reversibleBitCircuitRun g (a.run x))) = x
    rw [ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    exact a.run_involutive (h a (List.mem_cons_self ..)) x

def completeSamplerWeights (weights : List ℕ) (D : ℕ) : List ℕ := weights ++ [D - weights.sum]

theorem completeSamplerWeights_sum (weights : List ℕ) (D : ℕ) (hD : weights.sum ≤ D) :
    (completeSamplerWeights weights D).sum = D := by
  simp only [completeSamplerWeights,List.sum_append,List.sum_singleton]
  omega

theorem completeSamplerWeights_select (weights : List ℕ) (D x : ℕ) (hx : x < D) :
    sampleIntegerWeights (completeSamplerWeights weights D) x =
      some ((sampleIntegerWeights weights x).getD weights.length) := by
  induction weights generalizing D x with
  | nil => simp [completeSamplerWeights,sampleIntegerWeights,hx]
  | cons a weights ih =>
    have hList : completeSamplerWeights (a::weights) D = a::completeSamplerWeights weights (D-a) := by
      simp only [completeSamplerWeights,List.cons_append,List.sum_cons]
      rw [Nat.sub_sub]
    rw [hList,sampleIntegerWeights,sampleIntegerWeights]
    by_cases h : x<a
    · simp [h]
    · have h' : x-a<D-a := by omega
      simp only [h,ite_false,ih _ _ h']
      cases sampleIntegerWeights weights (x-a) <;> rfl

theorem compileSamplerFlags_withFallback (weights : List ℕ) (p w : ℕ)
    (hW : p+1≤w) (hS : weights.sum≤2^p) :
    let R := compileSamplerFlags (completeSamplerWeights weights (2^p)) p w
    let B := (weights.length+1)*(4+6*(p+1))
    R.next=w+B ∧ R.gates.length≤3*B ∧ R.outputs.length=weights.length+1 ∧
    (∀ g∈R.gates, g.valid R.next) ∧
    ∀ x : ℕ → Bool, (∀ i≥w, x i=false) →
      let c := binaryValueLE (indexedBoolWord x (p+1) 0)
      c<2^p →
      R.outputs.map (reversibleBitCircuitRun R.gates x) =
        (List.range (weights.length+1)).map (fun i => decide ((sampleIntegerWeights weights c).getD weights.length=i)) := by
  intro R B
  have hL : (completeSamplerWeights weights (2^p)).length=weights.length+1 := by
    simp [completeSamplerWeights]
  obtain ⟨hN,hG,hO⟩ := compileSamplerFlags_size (completeSamplerWeights weights (2^p)) p w
  simp only [hL] at hN hG hO
  obtain ⟨_,_,hValid,h⟩ := compileSamplerFlags_exact (completeSamplerWeights weights (2^p)) p w hW
    (completeSamplerWeights_sum weights _ hS).le
  refine ⟨hN,hG,hO,hValid,?_⟩
  intro x hx c hc
  have he := (h x hx).1
  change R.outputs.map (reversibleBitCircuitRun R.gates x)=_ at he
  have hSel := completeSamplerWeights_select weights (2^p) (binaryValueLE (indexedBoolWord x (p+1) 0)) hc
  simp only [hL,hSel,Option.some.injEq] at he
  exact he

def coherentSamplerReadoutCircuit {w : ℕ} {out : Fin w} (bs : List (CoherentPauliBranch out))
    (fair : Fin w) (hf : fair ≠ out) : List (CircuitPairInstruction w) :=
  bs.flatMap CoherentPauliBranch.circuit ++ controlledHadamardCircuit fair out hf

theorem coherentSamplerReadoutCircuit_selected {w : ℕ} {out : Fin w} (fair : Fin w) (hf : fair ≠ out)
    (before after : List (CoherentPauliBranch out)) (b : CoherentPauliBranch out)
    (x : (Fin w → Bool) → ℂ) (z : Fin w → Bool)
    (hfair : z fair=false) (hb : z b.flag=true) (hOff : ∀ c ∈ before ++ after, z c.flag=false)
    (hDisjoint : ∀ c ∈ before, ∀ s ∈ b.sites, c.flag ≠ s.wire) :
    pairCircuitVector (coherentSamplerReadoutCircuit (before ++ b::after) fair hf) x z = b.activeAmplitude x z := by
  rw [coherentSamplerReadoutCircuit,pairCircuitVector_append,controlledHadamardCircuit_exact,hfair]
  exact coherentPauliBranches_selected before after b x z hb hOff hDisjoint

theorem coherentSamplerReadoutCircuit_fair {w : ℕ} {out : Fin w} (bs : List (CoherentPauliBranch out))
    (fair : Fin w) (hf : fair ≠ out) (x : (Fin w → Bool) → ℂ) (z : Fin w → Bool)
    (hFair : z fair=true) (hOff : ∀ c ∈ bs, z c.flag=false) :
    pairCircuitVector (coherentSamplerReadoutCircuit bs fair hf) x z =
      (circuitPairTransform (hadamardInstruction out fair hf.symm) *ᵥ x) z := by
  rw [coherentSamplerReadoutCircuit,pairCircuitVector_append,controlledHadamardCircuit_exact,if_pos hFair]
  let F := pairCircuitVector (bs.flatMap CoherentPauliBranch.circuit) x
  have h (b : Bool) : F (Function.update z out b)=x (Function.update z out b) :=
    coherentPauliBranches_inactive bs x _ (fun c hc => (Function.update_of_ne c.flag_ne_out _ _).trans (hOff c hc))
  have hF := wirePairMatrix_left_mulVec (circuitSingleGate .hadamard) out fair hf.symm F z
  have hX := wirePairMatrix_left_mulVec (circuitSingleGate .hadamard) out fair hf.symm x z
  change (circuitPairTransform (hadamardInstruction out fair hf.symm) *ᵥ F) z = _ at hF
  change (circuitPairTransform (hadamardInstruction out fair hf.symm) *ᵥ x) z = _ at hX
  rw [hF,hX,h false,h true]

end QMA1D

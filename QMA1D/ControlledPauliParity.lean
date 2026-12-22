import QMA1D.ControlledPauliWordCircuit

/-! Compute the signed Pauli parity on the readout wire. -/

namespace QMA1D

open Matrix

def pauliWordParity {w : ℕ} {flag : Fin w} (z : Fin w → Bool) : List (ControlledPauliSite flag) → Bool
  | [] => false
  | s::ss => xor (z s.wire) (pauliWordParity z ss)

theorem pauliWordParity_update_of_disjoint {w : ℕ} {flag out : Fin w} (z : Fin w → Bool) (b : Bool)
    (sites : List (ControlledPauliSite flag)) (h : ∀ s∈sites, s.wire≠out) :
    pauliWordParity (Function.update z out b) sites=pauliWordParity z sites := by
  induction sites with
  | nil => rfl
  | cons s ss ih =>
    simp only [pauliWordParity,Function.update_of_ne (h s (List.mem_cons_self ..)),
      ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]

def controlledWordParityCircuit {w : ℕ} (flag out : Fin w) (hfo : flag≠out) :
    (sites : List (ControlledPauliSite flag)) → (∀ s∈sites, s.wire≠out) → List (CircuitPairInstruction w)
  | [], _ => []
  | s::ss, h => controlledWordParityCircuit flag out hfo ss (fun i hi => h i (List.mem_cons_of_mem _ hi)) ++
      applyControlledReadoutBit flag s.wire out s.wellPlaced.symm hfo (h s (List.mem_cons_self ..))

theorem controlledWordParityCircuit_exact {w : ℕ} {flag out : Fin w} (hfo : flag≠out)
    (sites : List (ControlledPauliSite flag)) (h : ∀ s∈sites, s.wire≠out)
    (x : (Fin w → Bool) → ℂ) (z : Fin w → Bool) :
    pairCircuitVector (controlledWordParityCircuit flag out hfo sites h) x z=
      x (Function.update z out (xor (z flag && pauliWordParity z sites) (z out))) := by
  induction sites generalizing z with
  | nil => simp [controlledWordParityCircuit,pairCircuitVector,pauliWordParity]
  | cons s ss ih =>
    let tail := controlledWordParityCircuit flag out hfo ss (fun i hi => h i (List.mem_cons_of_mem _ hi))
    change pairCircuitVector (tail ++ applyControlledReadoutBit flag s.wire out s.wellPlaced.symm hfo (h s (List.mem_cons_self ..))) x z=_
    rw [pairCircuitVector_append,applyControlledReadoutBit_exact]
    let k := xor (z flag && z s.wire) (z out)
    rw [show pairCircuitVector tail x (Function.update z out k)=_ from ih _ _]
    simp only [Function.update_of_ne hfo,Function.update_self,
      pauliWordParity_update_of_disjoint z k ss (fun i hi => h i (List.mem_cons_of_mem _ hi)),
      Function.update_idem,pauliWordParity]
    cases hz : z flag <;> cases hs : z s.wire <;> cases ht : pauliWordParity z ss <;> cases ho : z out <;>
      simp [k,hz,hs,ht,ho]

def controlledSignedPauliWordCircuit {w : ℕ} {flag out : Fin w} (hfo : flag≠out)
    (sites : List (ControlledPauliSite flag)) (h : ∀ s∈sites, s.wire≠out) (negative : Bool) : List (CircuitPairInstruction w) :=
  sites.flatMap ControlledPauliSite.controlled ++ controlledWordParityCircuit flag out hfo sites h ++
    (if negative then [cnotInstruction flag out hfo] else [])

theorem controlledSignedPauliWordCircuit_exact {w : ℕ} {flag out : Fin w} (hfo : flag≠out)
    (sites : List (ControlledPauliSite flag)) (h : ∀ s∈sites, s.wire≠out) (negative : Bool)
    (x : (Fin w → Bool) → ℂ) (z : Fin w → Bool) :
    pairCircuitVector (controlledSignedPauliWordCircuit hfo sites h negative) x z=
      if z flag then pairCircuitVector (sites.flatMap ControlledPauliSite.uncontrolled) x
        (Function.update z out (xor (xor negative (pauliWordParity z sites)) (z out))) else x z := by
  let F := pairCircuitVector (sites.flatMap ControlledPauliSite.controlled) x
  let U := pairCircuitVector (sites.flatMap ControlledPauliSite.uncontrolled) x
  let P := pairCircuitVector (controlledWordParityCircuit flag out hfo sites h) F
  have hP (z : Fin w → Bool) : P z=F (Function.update z out (xor (z flag && pauliWordParity z sites) (z out))) :=
    controlledWordParityCircuit_exact hfo sites h F z
  have hF (y : Fin w → Bool) : F y=if y flag then U y else x y := controlledPauliWordCircuit_exact sites x y
  simp only [controlledSignedPauliWordCircuit,pairCircuitVector_append]
  change pairCircuitVector (if negative then [cnotInstruction flag out hfo] else []) P z=_
  cases negative
  · change P z=if z flag then U (Function.update z out (xor (xor false (pauliWordParity z sites)) (z out))) else x z
    rw [hP,hF,Function.update_of_ne hfo]
    cases hz : z flag <;> simp [hz]
  · simp only [ite_true]
    change (wirePairMatrix (circuitAdjacentGate .cnot) flag out *ᵥ P) z=_
    rw [wirePairMatrix_cnot_mulVec hfo]
    let k := xor (z flag) (z out)
    change P (Function.update z out k)=_
    rw [hP,hF,Function.update_of_ne hfo,Function.update_of_ne hfo,Function.update_self,
      pauliWordParity_update_of_disjoint z k sites h,Function.update_idem]
    cases hz : z flag <;> cases hp : pauliWordParity z sites <;> cases ho : z out <;> simp [hz,hp,ho,k,U]
    all_goals rw [← ho,Function.update_eq_self]

end QMA1D

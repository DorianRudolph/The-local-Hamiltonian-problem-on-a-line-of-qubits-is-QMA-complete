import QMA1D.ControlledHadamard
import QMA1D.PauliMeasurementGates

/-! Conditional Pauli basis changes and parity readout in the finite gate alphabet. -/

namespace QMA1D

open Matrix

def controlledPauliReadout {w : ℕ} (a : PauliAxis) (control target : Fin w) (h : control≠target) :
    List (CircuitPairInstruction w) :=
  match a with
  | .X => controlledHadamardCircuit control target h
  | .Y => controlledPhaseSquaredCircuit control target h true ++ controlledHadamardCircuit control target h
  | .Z => []

def pauliReadoutCircuit {w : ℕ} (a : PauliAxis) (target spare : Fin w) (h : target≠spare) :
    List (CircuitPairInstruction w) :=
  match a with
  | .X => [hadamardInstruction target spare h]
  | .Y => [phaseInstruction target spare h true,phaseInstruction target spare h true,hadamardInstruction target spare h]
  | .Z => []

theorem controlledPauliReadout_length {w : ℕ} (a : PauliAxis) (control target : Fin w) (h : control≠target) :
    (controlledPauliReadout a control target h).length≤22 := by
  cases a <;> simp [controlledPauliReadout,controlledPhaseSquaredCircuit]

theorem controlledPauliReadout_exact {w : ℕ} (a : PauliAxis) (control target : Fin w) (h : control≠target)
    (x : (Fin w → Bool) → ℂ) (z : Fin w → Bool) :
    pairCircuitVector (controlledPauliReadout a control target h) x z =
      if z control then pairCircuitVector (pauliReadoutCircuit a target control h.symm) x z else x z := by
  cases a with
  | X => exact controlledHadamardCircuit_exact control target h x z
  | Z => simp [controlledPauliReadout,pauliReadoutCircuit,pairCircuitVector]
  | Y =>
    rw [controlledPauliReadout,pairCircuitVector_append,controlledHadamardCircuit_exact]
    by_cases hc : z control=true
    · simp only [if_pos hc]
      let g := hadamardInstruction target control h.symm
      let S := (wirePairMatrix_left_mulVec (circuitSingleGate .hadamard) target control h.symm)
      let V := pairCircuitVector (controlledPhaseSquaredCircuit control target h true) x
      let W := pairCircuitVector [phaseInstruction target control h.symm true,phaseInstruction target control h.symm true] x
      have hList : pauliReadoutCircuit .Y target control h.symm =
          [phaseInstruction target control h.symm true,phaseInstruction target control h.symm true] ++ [g] := rfl
      have hVec (y : Fin w → Bool) (hy : y control=true) : V y=W y := by
        have hV := controlledPhaseSquaredCircuit_exact control target h true x y
        change V y=_ at hV
        rw [hV]
        simp only [W,pairCircuitVector,List.foldl_cons,List.foldl_nil,phaseInstruction_mulVec,ite_true,hy,Bool.true_and]
        cases ht : y target
        · simp [ht]
        · have hs : (phaseValue⁻¹)^2=-Complex.I := by rw [inv_pow,phaseValue_sq,Complex.inv_I]
          simp only [ht,ite_true,← mul_assoc,← pow_two,hs]
      rw [hList,pairCircuitVector_append]
      change (circuitPairTransform g *ᵥ V) z = (circuitPairTransform g *ᵥ W) z
      have hleft := S V z
      have hright := S W z
      change (circuitPairTransform g *ᵥ V) z=_ at hleft
      change (circuitPairTransform g *ᵥ W) z=_ at hright
      rw [hleft,hright,hVec _ (by rw [Function.update_of_ne h,hc]),hVec _ (by rw [Function.update_of_ne h,hc])]
    · have hFalse : z control=false := Bool.eq_false_of_not_eq_true hc
      simp [hFalse,controlledPhaseSquaredCircuit_exact]

def applyControlledReadoutBit {w : ℕ} (control data out : Fin w) (hc : control≠data) (ho : control≠out)
    (hd : data≠out) : List (CircuitPairInstruction w) := toffoliCircuit control data out hc ho hd

theorem applyControlledReadoutBit_exact {w : ℕ} (control data out : Fin w) (hc : control≠data) (ho : control≠out)
    (hd : data≠out) (x : (Fin w → Bool) → ℂ) (z : Fin w → Bool) :
    pairCircuitVector (applyControlledReadoutBit control data out hc ho hd) x z=
      x (Function.update z out (xor (z control && z data) (z out))) :=
  toffoliCircuit_exact control data out hc ho hd x z

end QMA1D

import QMA1D.ControlledPauliReadout

/-! Controlled basis changes across a Pauli word act only within the selected branch. -/

namespace QMA1D

open Matrix

structure ControlledPauliSite {w : ℕ} (flag : Fin w) where
  axis : PauliAxis
  wire : Fin w
  wellPlaced : wire≠flag

def ControlledPauliSite.controlled {w : ℕ} {flag : Fin w} (s : ControlledPauliSite flag) : List (CircuitPairInstruction w) :=
  controlledPauliReadout s.axis flag s.wire s.wellPlaced.symm

def ControlledPauliSite.uncontrolled {w : ℕ} {flag : Fin w} (s : ControlledPauliSite flag) : List (CircuitPairInstruction w) :=
  pauliReadoutCircuit s.axis s.wire flag s.wellPlaced

private theorem hadamardInstruction_localSlice {w : ℕ} (i flag : Fin w) (h : i≠flag)
    (x y : (Fin w → Bool) → ℂ) (z : Fin w → Bool) (hAgree : ∀ t, t flag=z flag → x t=y t) :
    pairCircuitVector [hadamardInstruction i flag h] x z=pairCircuitVector [hadamardInstruction i flag h] y z := by
  have hx := wirePairMatrix_left_mulVec (circuitSingleGate .hadamard) i flag h x z
  have hy := wirePairMatrix_left_mulVec (circuitSingleGate .hadamard) i flag h y z
  change pairCircuitVector [hadamardInstruction i flag h] x z=_ at hx
  change pairCircuitVector [hadamardInstruction i flag h] y z=_ at hy
  rw [hx,hy,hAgree _ (Function.update_of_ne h.symm _ _),hAgree _ (Function.update_of_ne h.symm _ _)]

private theorem phaseInstruction_localSlice {w : ℕ} (i flag : Fin w) (h : i≠flag) (b : Bool)
    (x y : (Fin w → Bool) → ℂ) (z : Fin w → Bool) (hAgree : ∀ t, t flag=z flag → x t=y t) :
    pairCircuitVector [phaseInstruction i flag h b] x z=pairCircuitVector [phaseInstruction i flag h b] y z := by
  change (circuitPairTransform (phaseInstruction i flag h b) *ᵥ x) z=_
  change _=(circuitPairTransform (phaseInstruction i flag h b) *ᵥ y) z
  rw [phaseInstruction_mulVec,phaseInstruction_mulVec,hAgree z rfl]

private theorem localSlice_append {w : ℕ} (flag : Fin w) (A B : List (CircuitPairInstruction w))
    (hA : ∀ x y z, (∀ t, t flag=z flag → x t=y t) → pairCircuitVector A x z=pairCircuitVector A y z)
    (hB : ∀ x y z, (∀ t, t flag=z flag → x t=y t) → pairCircuitVector B x z=pairCircuitVector B y z)
    (x y : (Fin w → Bool) → ℂ) (z : Fin w → Bool) (hAgree : ∀ t, t flag=z flag → x t=y t) :
    pairCircuitVector (A++B) x z=pairCircuitVector (A++B) y z := by
  rw [pairCircuitVector_append,pairCircuitVector_append]
  exact hB _ _ _ (fun t ht => hA _ _ t (fun s hs => hAgree s (hs.trans ht)))

theorem ControlledPauliSite.uncontrolled_localSlice {w : ℕ} {flag : Fin w} (s : ControlledPauliSite flag)
    (x y : (Fin w → Bool) → ℂ) (z : Fin w → Bool) (hAgree : ∀ t, t flag=z flag → x t=y t) :
    pairCircuitVector s.uncontrolled x z=pairCircuitVector s.uncontrolled y z := by
  rcases s with ⟨axis,i,hi⟩
  cases axis with
  | X => exact hadamardInstruction_localSlice i flag hi x y z hAgree
  | Y =>
    change pairCircuitVector ([phaseInstruction i flag hi true]++[phaseInstruction i flag hi true]++
      [hadamardInstruction i flag hi]) x z=pairCircuitVector _ y z
    apply localSlice_append flag _ _ _ (hadamardInstruction_localSlice i flag hi) x y z hAgree
    intro x y z h
    exact localSlice_append flag _ _ (phaseInstruction_localSlice i flag hi true)
      (phaseInstruction_localSlice i flag hi true) x y z h
  | Z => exact hAgree z rfl

theorem controlledPauliWordCircuit_exact {w : ℕ} {flag : Fin w} (sites : List (ControlledPauliSite flag))
    (x : (Fin w → Bool) → ℂ) (z : Fin w → Bool) :
    pairCircuitVector (sites.flatMap ControlledPauliSite.controlled) x z=
      if z flag then pairCircuitVector (sites.flatMap ControlledPauliSite.uncontrolled) x z else x z := by
  induction sites generalizing x z with
  | nil => simp [pairCircuitVector]
  | cons s sites ih =>
    simp only [List.flatMap_cons,pairCircuitVector_append,ih]
    by_cases hz : z flag=true
    · simp only [if_pos hz]
      have hSlice (us : List (ControlledPauliSite flag)) (a b : (Fin w → Bool) → ℂ) (y : Fin w → Bool)
          (h : ∀ t, t flag=y flag → a t=b t) :
          pairCircuitVector (us.flatMap ControlledPauliSite.uncontrolled) a y=
            pairCircuitVector (us.flatMap ControlledPauliSite.uncontrolled) b y := by
        induction us generalizing a b y with
        | nil => exact h y rfl
        | cons i is hi =>
          rw [List.flatMap_cons]
          exact localSlice_append flag _ _ i.uncontrolled_localSlice hi a b y h
      apply hSlice
      intro t ht
      have ht' := ht.trans hz
      simpa only [ControlledPauliSite.controlled,ControlledPauliSite.uncontrolled,controlledPauliReadout_exact,if_pos ht']
    · simp only [if_neg hz]
      simp only [ControlledPauliSite.controlled,controlledPauliReadout_exact,if_neg hz]

theorem controlledPauliWordCircuit_length {w : ℕ} {flag : Fin w} (sites : List (ControlledPauliSite flag)) :
    (sites.flatMap ControlledPauliSite.controlled).length≤22*sites.length := by
  induction sites with
  | nil => simp
  | cons s sites ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    have h := controlledPauliReadout_length s.axis flag s.wire s.wellPlaced.symm
    change s.controlled.length≤22 at h
    omega

end QMA1D

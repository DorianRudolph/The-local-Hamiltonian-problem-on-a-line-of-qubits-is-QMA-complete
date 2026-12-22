import QMA1D.ControlledPauliParity

/-! A sequence of controlled readouts implements exactly the selected Pauli word. -/

namespace QMA1D

open Matrix

private theorem pairCircuitVector_append_slice {w : ℕ} (p : (Fin w → Bool) → Prop)
    (A B : List (CircuitPairInstruction w))
    (hA : ∀ x y, (∀ z, p z → x z = y z) → ∀ z, p z → pairCircuitVector A x z = pairCircuitVector A y z)
    (hB : ∀ x y, (∀ z, p z → x z = y z) → ∀ z, p z → pairCircuitVector B x z = pairCircuitVector B y z)
    (x y : (Fin w → Bool) → ℂ) (h : ∀ z, p z → x z = y z) (z : Fin w → Bool) (hz : p z) :
    pairCircuitVector (A ++ B) x z = pairCircuitVector (A ++ B) y z := by
  rw [pairCircuitVector_append, pairCircuitVector_append]
  exact hB _ _ (hA _ _ h) z hz

private theorem uncontrolledSite_slice {w : ℕ} {flag : Fin w} (s : ControlledPauliSite flag)
    (p : (Fin w → Bool) → Prop)
    (hp : ∀ z, p z → ∀ b, p (Function.update z s.wire b))
    (x y : (Fin w → Bool) → ℂ) (h : ∀ z, p z → x z = y z) (z : Fin w → Bool) (hz : p z) :
    pairCircuitVector s.uncontrolled x z = pairCircuitVector s.uncontrolled y z := by
  obtain ⟨axis, i, hi⟩ := s
  have hH (x y : (Fin w → Bool) → ℂ) (h : ∀ z, p z → x z = y z) (z : Fin w → Bool) (hz : p z) :
      pairCircuitVector [hadamardInstruction i flag hi] x z = pairCircuitVector [hadamardInstruction i flag hi] y z := by
    have hx := wirePairMatrix_left_mulVec (circuitSingleGate .hadamard) i flag hi x z
    have hy := wirePairMatrix_left_mulVec (circuitSingleGate .hadamard) i flag hi y z
    change pairCircuitVector [hadamardInstruction i flag hi] x z = _ at hx
    change pairCircuitVector [hadamardInstruction i flag hi] y z = _ at hy
    rw [hx,hy,h _ (hp z hz false),h _ (hp z hz true)]
  have hPhase (x y : (Fin w → Bool) → ℂ) (h : ∀ z, p z → x z = y z) (z : Fin w → Bool) (hz : p z) :
      pairCircuitVector [phaseInstruction i flag hi true] x z = pairCircuitVector [phaseInstruction i flag hi true] y z := by
    change (circuitPairTransform (phaseInstruction i flag hi true) *ᵥ x) z =
      (circuitPairTransform (phaseInstruction i flag hi true) *ᵥ y) z
    rw [phaseInstruction_mulVec, phaseInstruction_mulVec, h z hz]
  cases axis with
  | X => exact hH x y h z hz
  | Y =>
    change pairCircuitVector ([phaseInstruction i flag hi true] ++ [phaseInstruction i flag hi true] ++
      [hadamardInstruction i flag hi]) x z = pairCircuitVector _ y z
    exact pairCircuitVector_append_slice p _ _ (pairCircuitVector_append_slice p _ _ hPhase hPhase) hH x y h z hz
  | Z => exact h z hz

private theorem uncontrolledWord_slice {w : ℕ} {flag : Fin w} (sites : List (ControlledPauliSite flag))
    (p : (Fin w → Bool) → Prop)
    (hp : ∀ s ∈ sites, ∀ z, p z → ∀ b, p (Function.update z s.wire b))
    (x y : (Fin w → Bool) → ℂ) (h : ∀ z, p z → x z = y z) (z : Fin w → Bool) (hz : p z) :
    pairCircuitVector (sites.flatMap ControlledPauliSite.uncontrolled) x z =
      pairCircuitVector (sites.flatMap ControlledPauliSite.uncontrolled) y z := by
  induction sites generalizing x y z with
  | nil => exact h z hz
  | cons s ss ih =>
    rw [List.flatMap_cons]
    exact pairCircuitVector_append_slice p _ _ (uncontrolledSite_slice s p (hp s (List.mem_cons_self ..)))
      (ih (fun t ht => hp t (List.mem_cons_of_mem _ ht))) x y h z hz

structure CoherentPauliBranch {w : ℕ} (out : Fin w) where
  flag : Fin w
  flag_ne_out : flag ≠ out
  sites : List (ControlledPauliSite flag)
  sites_ne_out : ∀ s ∈ sites, s.wire ≠ out
  negative : Bool

def CoherentPauliBranch.circuit {w : ℕ} {out : Fin w} (b : CoherentPauliBranch out) :
    List (CircuitPairInstruction w) := controlledSignedPauliWordCircuit b.flag_ne_out b.sites b.sites_ne_out b.negative

noncomputable def CoherentPauliBranch.activeAmplitude {w : ℕ} {out : Fin w} (b : CoherentPauliBranch out)
    (x : (Fin w → Bool) → ℂ) (z : Fin w → Bool) : ℂ :=
  pairCircuitVector (b.sites.flatMap ControlledPauliSite.uncontrolled) x
    (Function.update z out (xor (xor b.negative (pauliWordParity z b.sites)) (z out)))

theorem CoherentPauliBranch.circuit_exact {w : ℕ} {out : Fin w} (b : CoherentPauliBranch out)
    (x : (Fin w → Bool) → ℂ) (z : Fin w → Bool) :
    pairCircuitVector b.circuit x z = if z b.flag then b.activeAmplitude x z else x z :=
  controlledSignedPauliWordCircuit_exact b.flag_ne_out b.sites b.sites_ne_out b.negative x z

private theorem controlledWordParityCircuit_length {w : ℕ} {flag out : Fin w} (hfo : flag ≠ out)
    (sites : List (ControlledPauliSite flag)) (h : ∀ s ∈ sites, s.wire ≠ out) :
    (controlledWordParityCircuit flag out hfo sites h).length = 19 * sites.length := by
  induction sites with
  | nil => rfl
  | cons s ss ih =>
    rw [controlledWordParityCircuit, List.length_append, ih, List.length_cons, Nat.mul_succ]
    rfl

theorem CoherentPauliBranch.circuit_length {w : ℕ} {out : Fin w} (b : CoherentPauliBranch out) :
    b.circuit.length ≤ 41 * b.sites.length + 1 := by
  unfold CoherentPauliBranch.circuit controlledSignedPauliWordCircuit
  simp only [List.length_append, controlledWordParityCircuit_length]
  have h := controlledPauliWordCircuit_length b.sites
  cases b.negative <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.length_nil, List.length_singleton] <;> omega

theorem CoherentPauliBranch.activeAmplitude_slice {w : ℕ} {out : Fin w} (b : CoherentPauliBranch out)
    (p : (Fin w → Bool) → Prop)
    (hp : ∀ s ∈ b.sites, ∀ z, p z → ∀ v, p (Function.update z s.wire v))
    (ho : ∀ z, p z → ∀ v, p (Function.update z out v))
    (x y : (Fin w → Bool) → ℂ) (h : ∀ z, p z → x z = y z) (z : Fin w → Bool) (hz : p z) :
    b.activeAmplitude x z = b.activeAmplitude y z :=
  uncontrolledWord_slice b.sites p hp x y h _ (ho z hz _)

theorem coherentPauliBranches_inactive {w : ℕ} {out : Fin w} (bs : List (CoherentPauliBranch out))
    (x : (Fin w → Bool) → ℂ) (z : Fin w → Bool) (hz : ∀ b ∈ bs, z b.flag = false) :
    pairCircuitVector (bs.flatMap CoherentPauliBranch.circuit) x z = x z := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons, pairCircuitVector_append, ih _ (fun b hb => hz b (List.mem_cons_of_mem _ hb)),
      b.circuit_exact, hz b (List.mem_cons_self ..)]
    rfl

theorem coherentPauliBranches_selected {w : ℕ} {out : Fin w} (before after : List (CoherentPauliBranch out))
    (b : CoherentPauliBranch out) (x : (Fin w → Bool) → ℂ) (z : Fin w → Bool)
    (hb : z b.flag = true) (hOff : ∀ c ∈ before ++ after, z c.flag = false)
    (hDisjoint : ∀ c ∈ before, ∀ s ∈ b.sites, c.flag ≠ s.wire) :
    pairCircuitVector ((before ++ b :: after).flatMap CoherentPauliBranch.circuit) x z = b.activeAmplitude x z := by
  rw [List.flatMap_append, List.flatMap_cons, pairCircuitVector_append, pairCircuitVector_append,
    coherentPauliBranches_inactive after _ _ (fun c hc => hOff c (List.mem_append_right _ hc)),
    b.circuit_exact, if_pos hb]
  let p (z : Fin w → Bool) := ∀ c ∈ before, z c.flag = false
  refine b.activeAmplitude_slice p (fun s hs z hz v c hc => ?_)
    (fun z hz v c hc => ?_) _ _ (fun y hy => coherentPauliBranches_inactive before x y hy) z
    (fun c hc => hOff c (List.mem_append_left _ hc))
  · rw [Function.update_of_ne (hDisjoint c hc s hs)]
    exact hz c hc
  · rw [Function.update_of_ne c.flag_ne_out]
    exact hz c hc

end QMA1D

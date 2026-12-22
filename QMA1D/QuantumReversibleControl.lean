import QMA1D.ReversibleBooleanFormula

/-! Lift reversible Boolean control to the finite quantum gate alphabet. -/

namespace QMA1D

private def controlWire (w i : ℕ) (h : i<w) : Fin (w+1) := ⟨i,by omega⟩

private def controlSpare (w : ℕ) : Fin (w+1) := ⟨w,by omega⟩

def ReversibleBitGate.toPairCircuit (w : ℕ) (g : ReversibleBitGate) (h : g.valid w) :
    List (CircuitPairInstruction (w+1)) :=
  match g, h with
  | .flip i, hi =>
    bitFlipCircuit (controlWire w i hi) (controlSpare w) (fun h => hi.ne (congrArg Fin.val h))
  | .copy i j, ⟨hi,hj,he⟩ =>
    [⟨controlWire w i hi,controlWire w j hj,fun h => he (congrArg Fin.val h),.cnot⟩]
  | .andInto i j k, ⟨hi,hj,hk,hij,hik,hjk⟩ =>
    toffoliCircuit (controlWire w i hi) (controlWire w j hj) (controlWire w k hk)
      (fun h => hij (congrArg Fin.val h)) (fun h => hik (congrArg Fin.val h)) (fun h => hjk (congrArg Fin.val h))

private def upperZeroExtension {w : ℕ} (x : Fin (w+1) → Bool) (i : ℕ) : Bool :=
  if h : i<w+1 then x ⟨i,h⟩ else false

private def ReversibleBitGate.runFin {w : ℕ} (g : ReversibleBitGate) (x : Fin (w+1) → Bool) :
    Fin (w+1) → Bool := fun i => g.run (upperZeroExtension x) i.val

private theorem finUpdate_fromExtension {w : ℕ} (x : Fin (w+1) → Bool) (i : Fin (w+1)) (b : Bool) :
    (fun j : Fin (w+1) => Function.update (upperZeroExtension x) i.val b j.val)=Function.update x i b := by
  funext j
  by_cases h : j=i
  · subst j
    simp only [Function.update_self]
  · have hn : j.val≠i.val := fun h' => h (Fin.ext h')
    rw [Function.update_of_ne h,Function.update_of_ne hn]
    exact dif_pos j.isLt

noncomputable section

private theorem reversibleGate_quantum_exact (w : ℕ) (g : ReversibleBitGate) (h : g.valid w)
    (x : (Fin (w+1) → Bool) → ℂ) (z : Fin (w+1) → Bool) :
    pairCircuitVector (g.toPairCircuit w h) x z=x (g.runFin z) := by
  cases g with
  | flip i =>
    let a := controlWire w i h
    simp only [ReversibleBitGate.toPairCircuit,bitFlipCircuit_exact]
    change x (Function.update z a (!z a))=x (fun j => Function.update (upperZeroExtension z) i (!upperZeroExtension z i) j.val)
    have he : upperZeroExtension z i=z a := dif_pos a.isLt
    rw [he]
    exact congrArg x (finUpdate_fromExtension z a _).symm
  | copy i j =>
    obtain ⟨hi,hj,hij⟩ := h
    let a := controlWire w i hi
    let b := controlWire w j hj
    have hb : upperZeroExtension z j=z b := dif_pos b.isLt
    have ha : upperZeroExtension z i=z a := dif_pos a.isLt
    simp only [ReversibleBitGate.toPairCircuit,pairCircuitVector,List.foldl_cons,List.foldl_nil,circuitPairTransform]
    rw [wirePairMatrix_cnot_mulVec (i := a) (j := b) (fun h => hij (congrArg Fin.val h))]
    change x (Function.update z b (xor (z a) (z b))) =
      x (fun k => Function.update (upperZeroExtension z) j (xor (upperZeroExtension z i) (upperZeroExtension z j)) k.val)
    rw [ha,hb]
    exact congrArg x (finUpdate_fromExtension z b _).symm
  | andInto i j k =>
    obtain ⟨hi,hj,hk,hij,hik,hjk⟩ := h
    let a := controlWire w i hi
    let b := controlWire w j hj
    let c := controlWire w k hk
    have ha : upperZeroExtension z i=z a := dif_pos a.isLt
    have hb : upperZeroExtension z j=z b := dif_pos b.isLt
    have hc : upperZeroExtension z k=z c := dif_pos c.isLt
    simp only [ReversibleBitGate.toPairCircuit,toffoliCircuit_exact,toffoliUpdate]
    change x (Function.update z c (xor (z a && z b) (z c)))=
      x (fun n => Function.update (upperZeroExtension z) k
        (xor (upperZeroExtension z i && upperZeroExtension z j) (upperZeroExtension z k)) n.val)
    rw [ha,hb,hc]
    exact congrArg x (finUpdate_fromExtension z c _).symm

def pairedControlProgram (w : ℕ) : (gs : List ReversibleBitGate) →
    (∀ g∈gs, g.valid w) → List (CircuitPairInstruction (w+1))
  | [], _ => []
  | g::gs, h => (g.toPairCircuit w (h g (List.mem_cons_self ..))) ++
      pairedControlProgram w gs (fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem pairedControlProgram_length (w : ℕ) (gs : List ReversibleBitGate) (h : ∀ g∈gs, g.valid w) :
    (pairedControlProgram w gs h).length≤19*gs.length := by
  have hGate (g : ReversibleBitGate) (h : g.valid w) : (g.toPairCircuit w h).length≤19 := by
    cases g with
    | flip i => change 6≤19; decide
    | copy i j => obtain ⟨hi,hj,he⟩ := h; change 1≤19; decide
    | andInto i j k => obtain ⟨hi,hj,hk,hij,hik,hjk⟩ := h; change 19≤19; decide
  induction gs with
  | nil => simp [pairedControlProgram]
  | cons g gs ih =>
    rw [pairedControlProgram,List.length_append,List.length_cons,Nat.mul_succ]
    exact (Nat.add_le_add (hGate _ _) (ih _)).trans_eq (Nat.add_comm ..)

private theorem reversibleGate_runFin_apply {w : ℕ} (g : ReversibleBitGate) (h : g.valid w)
    (x : Fin (w+1) → Bool) :
    upperZeroExtension (g.runFin x)=g.run (upperZeroExtension x) := by
  funext i
  by_cases hi : i<w+1
  · simp only [upperZeroExtension,dif_pos hi,ReversibleBitGate.runFin]
  have hEq : g.run (upperZeroExtension x) i=upperZeroExtension x i := by
    cases g <;> simp only [ReversibleBitGate.valid,ReversibleBitGate.run] at *
    · exact Function.update_of_ne (by omega) _ _
    · exact Function.update_of_ne (by omega) _ _
    · exact Function.update_of_ne (by omega) _ _
  rw [hEq]
  simp only [upperZeroExtension,dif_neg hi]

private theorem reversibleBitCircuitRun_fin {w : ℕ} (gs : List ReversibleBitGate) (h : ∀ g∈gs, g.valid w)
    (x : Fin (w+1) → Bool) :
    upperZeroExtension (gs.foldl (fun (x : Fin (w+1) → Bool) g => g.runFin x) x)=
      reversibleBitCircuitRun gs (upperZeroExtension x) := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons,reversibleBitCircuitRun]
    rw [ih (fun g hg => h g (List.mem_cons_of_mem _ hg)),reversibleGate_runFin_apply g (h g (List.mem_cons_self ..))]
    rfl

theorem pairedControlProgram_pullback (w : ℕ) (gs : List ReversibleBitGate) (h : ∀ g∈gs, g.valid w)
    (x : (Fin (w+1) → Bool) → ℂ) (z : Fin (w+1) → Bool) :
    pairCircuitVector (pairedControlProgram w gs h) x z=
      x (fun i => reversibleBitCircuitRun gs.reverse (upperZeroExtension z) i.val) := by
  have hR : ∀ g∈gs.reverse, g.valid w := fun g hg => h g (List.mem_reverse.mp hg)
  have he (y : Fin (w+1) → Bool) (i : Fin (w+1)) : upperZeroExtension y i.val=y i := dif_pos i.isLt
  suffices hh : pairCircuitVector (pairedControlProgram w gs h) x z =
      x (gs.reverse.foldl (fun y g => g.runFin y) z) by
    rw [hh]
    apply congrArg x
    funext i
    rw [← reversibleBitCircuitRun_fin _ hR]
    exact (he _ i).symm
  induction gs generalizing x z with
  | nil => rfl
  | cons g gs ih =>
    rw [pairedControlProgram,pairCircuitVector_append]
    have hTail (a : ReversibleBitGate) (ha : a∈gs.reverse) : a.valid w :=
      h a (List.mem_cons_of_mem _ (List.mem_reverse.mp ha))
    rw [ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) _ _ hTail]
    rw [reversibleGate_quantum_exact w g (h g (List.mem_cons_self ..))]
    rw [List.reverse_cons,List.foldl_append]
    rfl

end
end QMA1D


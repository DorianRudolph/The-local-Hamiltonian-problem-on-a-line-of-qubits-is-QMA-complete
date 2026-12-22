import QMA1D.CoherentSamplerSelector
import QMA1D.QuantumReversibleControl
import QMA1D.ReversibleAcceptanceCount

/-! Running the reversible threshold circuit coherently preserves the computational-basis
probability of the threshold event, including for entangled input registers. -/

namespace QMA1D

def zeroExtendBitRegister {w : ℕ} (x : Fin w → Bool) (i : ℕ) : Bool :=
  if h : i<w then x ⟨i,h⟩ else false

def reversibleRegisterRun {w : ℕ} (g : List ReversibleBitGate) (x : Fin w → Bool) : Fin w → Bool :=
  fun i => reversibleBitCircuitRun g (zeroExtendBitRegister x) i.val

private theorem reversibleRun_fixedAbove (g : List ReversibleBitGate) {w : ℕ}
    (h : ∀ a ∈ g, a.valid w) (x : ℕ → Bool) (i : ℕ) (hi : w ≤ i) :
    reversibleBitCircuitRun g x i = x i := by
  induction g generalizing x with
  | nil => rfl
  | cons a g ih =>
    have hv := h a (List.mem_cons_self ..)
    change reversibleBitCircuitRun g (a.run x) i = x i
    rw [ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    cases a <;> simp only [ReversibleBitGate.valid,ReversibleBitGate.run] at *
    · exact Function.update_of_ne (by omega) _ _
    · have h' := hv.2.1
      exact Function.update_of_ne (by omega) _ _
    · have h' := hv.2.2.1
      exact Function.update_of_ne (by omega) _ _

private theorem zeroExtendBitRegister_run {w : ℕ} (g : List ReversibleBitGate)
    (h : ∀ a ∈ g, a.valid w) (x : Fin w → Bool) :
    zeroExtendBitRegister (reversibleRegisterRun g x) = reversibleBitCircuitRun g (zeroExtendBitRegister x) := by
  funext i
  by_cases hi : i<w
  · simp only [zeroExtendBitRegister,reversibleRegisterRun,dif_pos hi]
  · rw [reversibleRun_fixedAbove g h _ _ (by omega)]
    simp only [zeroExtendBitRegister,dif_neg hi]

def reversibleRegisterEquiv {w : ℕ} (g : List ReversibleBitGate) (h : ∀ a ∈ g, a.valid w) :
    (Fin w → Bool) ≃ (Fin w → Bool) where
  toFun := reversibleRegisterRun g
  invFun := reversibleRegisterRun g.reverse
  left_inv x := by
    funext i
    simp only [reversibleRegisterRun,zeroExtendBitRegister_run g h,reversibleBitCircuitRun_reverse g h]
    exact dif_pos i.isLt
  right_inv x := by
    have hr : ∀ a ∈ g.reverse, a.valid w := fun a ha => h a (List.mem_reverse.mp ha)
    funext i
    change reversibleBitCircuitRun g (zeroExtendBitRegister (reversibleRegisterRun g.reverse x)) i.val = x i
    rw [zeroExtendBitRegister_run g.reverse hr]
    simpa only [List.reverse_reverse,zeroExtendBitRegister,dif_pos i.isLt] using
      congrFun (reversibleBitCircuitRun_reverse g.reverse hr (zeroExtendBitRegister x)) i.val

theorem pairedControlProgram_onForward {w : ℕ} (g : List ReversibleBitGate) (h : ∀ a ∈ g, a.valid w)
    (x : (Fin (w+1) → Bool) → ℂ) (z : Fin (w+1) → Bool) :
    pairCircuitVector (pairedControlProgram w g h) x (reversibleRegisterRun g z) = x z := by
  have hw : ∀ a ∈ g, a.valid (w+1) := fun a ha => ReversibleBitGate.valid_mono (Nat.le_succ w) (h a ha)
  have he := pairedControlProgram_pullback w g h x (reversibleRegisterRun g z)
  change _ = x (reversibleRegisterRun g.reverse (reversibleRegisterRun g z)) at he
  exact he.trans (congrArg x ((reversibleRegisterEquiv g hw).left_inv z))

def coherentAcceptanceCountOutput (bits : List ℕ) (threshold w : ℕ) (hb : ∀ i∈bits, i<w) :
    Fin ((compileAcceptanceCount bits threshold w).next+1) :=
  ⟨_,(compileAcceptanceCount_exact bits threshold w hb).1.trans (Nat.lt_succ_self _)⟩

def coherentAcceptanceCountGates (bits : List ℕ) (threshold w : ℕ) (hb : ∀ i∈bits, i<w) :
    List (CircuitPairInstruction ((compileAcceptanceCount bits threshold w).next+1)) :=
  let R := compileAcceptanceCount bits threshold w
  pairedControlProgram R.next R.gates (compileAcceptanceCount_exact bits threshold w hb).2.1

/-- Acceptance after compiling the count is exactly the probability of the count event
on the initial vector with fresh counter wires. -/
theorem coherentAcceptanceCount_exact (bits : List ℕ) (threshold w : ℕ) (hb : ∀ i∈bits, i<w) :
    let R := compileAcceptanceCount bits threshold w
    let out := coherentAcceptanceCountOutput bits threshold w hb
    let g := coherentAcceptanceCountGates bits threshold w hb
    g.length ≤ 19*(1+15*(bits.length*bits.length)) ∧
    ∀ x : (Fin (R.next+1) → Bool) → ℂ,
      (∀ z, (∃ i : Fin (R.next+1), w ≤ i.val ∧ z i=true) → x z=0) →
      (∑ z, if z out then Complex.normSq (pairCircuitVector g x z) else 0) =
        ∑ z, if threshold≤((bits.map (zeroExtendBitRegister z)).map Bool.toNat).sum
          then Complex.normSq (x z) else 0 := by
  intro R out g
  obtain ⟨hO,hG,hC⟩ := compileAcceptanceCount_exact bits threshold w hb
  let e := reversibleRegisterEquiv R.gates (fun a ha => ReversibleBitGate.valid_mono (Nat.le_succ _) (hG a ha))
  refine ⟨(pairedControlProgram_length _ _ _).trans (Nat.mul_le_mul_left _ (compileAcceptanceCount_size ..).2),?_⟩
  intro x hx
  classical
  rw [← Fintype.sum_equiv e _ _ (fun z => rfl)]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hAct : pairCircuitVector g x (e z)=x z := pairedControlProgram_onForward _ _ _ _
  rw [hAct]
  by_cases h : ∀ i≥w, zeroExtendBitRegister z i=false
  · have hRead : e z out=decide (threshold≤((bits.map (zeroExtendBitRegister z)).map Bool.toNat).sum) := hC _ h
    simp only [hRead,decide_eq_true_eq]
  · push_neg at h
    obtain ⟨i,hi,ht⟩ := h
    by_cases hw : i<R.next+1
    · have hz : zeroExtendBitRegister z i=z ⟨i,hw⟩ := dif_pos hw
      rw [hz] at ht
      have hZero : x z=0 := hx z ⟨⟨i,hw⟩,hi,Bool.eq_true_of_not_eq_false ht⟩
      simp only [hZero,Complex.normSq_zero,ite_self]
    · exfalso
      exact ht (dif_neg hw)

end QMA1D

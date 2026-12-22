import QMA1D.CoherentRepeatedCircuit
import QMA1D.CoherentRepeatedEffect
import QMA1D.CoherentThreshold

/-! A single finite gate list for independent trial circuits and a final threshold readout. -/

namespace QMA1D

open Matrix

def repeatedRegisterAddress (w : ℕ) : (m : ℕ) → Fin m → Fin w → Fin (repeatedRegisterWidth w m)
  | 0, i, _ => i.elim0
  | m+1, i, j =>
    Fin.cases (Fin.castAdd (repeatedRegisterWidth w m) j)
      (fun a => Fin.natAdd w (repeatedRegisterAddress w m a j)) i

theorem repeatedRegisterEquiv_at (w m : ℕ) (z : Fin (repeatedRegisterWidth w m) → Bool)
    (i : Fin m) (j : Fin w) :
    repeatedRegisterEquiv w m z i j=z (repeatedRegisterAddress w m i j) := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    refine Fin.cases rfl (fun a => ?_) i
    exact ih ((pairCircuitRegisterSplit w (repeatedRegisterWidth w m) z).2) a

def repeatedReadoutSlots {w : ℕ} (m : ℕ) (out : Fin w) : List ℕ :=
  List.ofFn fun i : Fin m => (repeatedRegisterAddress w m i out).val

theorem repeatedReadoutSlots_below {w : ℕ} (m : ℕ) (out : Fin w) :
    ∀ i∈repeatedReadoutSlots m out, i<repeatedRegisterWidth w m := by
  intro i hi
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
  exact (repeatedRegisterAddress w m j out).isLt

def repeatedReadoutCounter {w : ℕ} (m T : ℕ) (out : Fin w) : ReversibleFormulaProgram :=
  compileAcceptanceCount (repeatedReadoutSlots m out) T (repeatedRegisterWidth w m)

def coherentVerifierWidth {w : ℕ} (m T : ℕ) (out : Fin w) : ℕ :=
  (repeatedReadoutCounter m T out).next+1

def coherentVerifierOutput {w : ℕ} (m T : ℕ) (out : Fin w) : Fin (coherentVerifierWidth m T out) :=
  coherentAcceptanceCountOutput _ _ _ (repeatedReadoutSlots_below m out)

theorem repeatedRegisterWidth_le_counterWidth {w : ℕ} (m T : ℕ) (out : Fin w) :
    repeatedRegisterWidth w m ≤ coherentVerifierWidth m T out := by
  unfold coherentVerifierWidth repeatedReadoutCounter compileAcceptanceCount
  split_ifs
  · exact Nat.le_add_right_of_le (Nat.le_succ _)
  · exact Nat.le_add_right_of_le (Nat.le_succ _)
  · have h := compileThresholdCount_spec (repeatedRegisterWidth w m) (repeatedReadoutSlots m out)
      (List.replicate T (repeatedRegisterWidth w m+1)) (repeatedRegisterWidth w m+2) (by omega)
      (fun i hi => (repeatedReadoutSlots_below m out i hi).trans (by omega))
      (fun i hi => by rw [List.eq_of_mem_replicate hi]; omega)
    exact (by omega : repeatedRegisterWidth w m≤repeatedRegisterWidth w m+2).trans (h.1.trans (Nat.le_succ _))

def coherentVerifierTail {w : ℕ} (m T : ℕ) (out : Fin w) : ℕ :=
  coherentVerifierWidth m T out-repeatedRegisterWidth w m

def coherentVerifierLayout {w : ℕ} (m T : ℕ) (out : Fin w) :
    Fin (repeatedRegisterWidth w m+coherentVerifierTail m T out) ≃ Fin (coherentVerifierWidth m T out) :=
  finCongr (Nat.add_sub_of_le (repeatedRegisterWidth_le_counterWidth m T out))

def coherentVerifierCounterGates {w : ℕ} (m T : ℕ) (out : Fin w) :
    List (CircuitPairInstruction (coherentVerifierWidth m T out)) :=
  coherentAcceptanceCountGates _ _ _ (repeatedReadoutSlots_below m out)

def coherentVerifierCircuit {w : ℕ} (g : List (CircuitPairInstruction w)) (m T : ℕ) (out : Fin w) :
    List (CircuitPairInstruction (coherentVerifierWidth m T out)) :=
  ((repeatedPairCircuit g m).map (CircuitPairInstruction.liftLeft (coherentVerifierTail m T out))).map
    (CircuitPairInstruction.relabel (coherentVerifierLayout m T out)) ++ coherentVerifierCounterGates m T out

theorem coherentVerifierCircuit_size {w : ℕ} (g : List (CircuitPairInstruction w)) (m T : ℕ) (out : Fin w) :
    coherentVerifierWidth m T out≤m*w+3+5*(m*m) ∧
      (coherentVerifierCircuit g m T out).length≤m*g.length+19*(1+15*(m*m)) := by
  have h := compileAcceptanceCount_size (repeatedReadoutSlots m out) T (repeatedRegisterWidth w m)
  have hl : (repeatedReadoutSlots m out).length=m := List.length_ofFn
  simp only [hl,repeatedRegisterWidth_eq] at h
  have hwidth : (repeatedReadoutCounter m T out).next≤m*w+2+5*(m*m) := by
    simpa only [repeatedReadoutCounter,repeatedRegisterWidth_eq] using h.1
  have hLen : (repeatedReadoutCounter m T out).gates.length≤1+15*(m*m) := by
    simpa only [repeatedReadoutCounter,repeatedRegisterWidth_eq] using h.2
  have hCounter : (coherentVerifierCounterGates m T out).length≤19*(1+15*(m*m)) :=
    (pairedControlProgram_length ..).trans (Nat.mul_le_mul_left 19 hLen)
  refine ⟨by unfold coherentVerifierWidth; omega,?_⟩
  simp only [coherentVerifierCircuit,List.length_append,List.length_map,repeatedPairCircuit_length]
  exact Nat.add_le_add_left hCounter _

def coherentVerifierSplit {w : ℕ} (m T : ℕ) (out : Fin w) :
    (Fin (coherentVerifierWidth m T out) → Bool) ≃
      (Fin (repeatedRegisterWidth w m) → Bool) × (Fin (coherentVerifierTail m T out) → Bool) :=
  (Equiv.arrowCongr (coherentVerifierLayout m T out).symm (Equiv.refl Bool)).trans
    (pairCircuitRegisterSplit (repeatedRegisterWidth w m) (coherentVerifierTail m T out))

noncomputable def coherentVerifierExtend {w : ℕ} (m T : ℕ) (out : Fin w)
    (x : (Fin (repeatedRegisterWidth w m) → Bool) → ℂ) (z : Fin (coherentVerifierWidth m T out) → Bool) : ℂ :=
  let v := coherentVerifierSplit m T out z
  if ∀ i, v.2 i=false then x v.1 else 0

private theorem pairCircuitVector_zero {w : ℕ} (g : List (CircuitPairInstruction w)) :
    pairCircuitVector g 0=0 := by
  induction g with
  | nil => rfl
  | cons g gs ih =>
    change pairCircuitVector gs (circuitPairTransform g *ᵥ 0)=0
    simpa only [Matrix.mulVec_zero] using ih

theorem coherentVerifierBeforeCounter {w : ℕ} (g : List (CircuitPairInstruction w)) (m T : ℕ) (out : Fin w)
    (x : (Fin (repeatedRegisterWidth w m) → Bool) → ℂ) :
    let gs := (((repeatedPairCircuit g m).map (CircuitPairInstruction.liftLeft (coherentVerifierTail m T out))).map
      (CircuitPairInstruction.relabel (coherentVerifierLayout m T out)))
    pairCircuitVector gs (coherentVerifierExtend m T out x)=
      coherentVerifierExtend m T out (pairCircuitVector (repeatedPairCircuit g m) x) := by
  intro gs
  funext z
  change pairCircuitVector (((repeatedPairCircuit g m).map (CircuitPairInstruction.liftLeft (coherentVerifierTail m T out))).map
    (CircuitPairInstruction.relabel (coherentVerifierLayout m T out))) _ z=_
  rw [pairCircuitVector_relabel]
  let S := pairCircuitRegisterSplit (repeatedRegisterWidth w m) (coherentVerifierTail m T out)
  let e := coherentVerifierLayout m T out
  let y := S (z ∘ e)
  have hy : z ∘ e=S.symm y := (S.symm_apply_apply _).symm
  rw [hy,pairCircuitVector_liftLeft]
  have h (u : Fin (repeatedRegisterWidth w m) → Bool) :
      coherentVerifierSplit m T out (S.symm (u,y.2) ∘ e.symm)=(u,y.2) :=
    (coherentVerifierSplit m T out).apply_symm_apply _
  have hz : coherentVerifierSplit m T out z=y := rfl
  by_cases hb : ∀ i, y.2 i=false
  · have hh (u) : coherentVerifierExtend m T out x (S.symm (u,y.2) ∘ e.symm)=x u := by
      simp only [coherentVerifierExtend,h,if_pos hb]
    have hx : (fun u => coherentVerifierExtend m T out x (S.symm (u,y.2) ∘ e.symm))=x := funext hh
    change pairCircuitVector (repeatedPairCircuit g m) (fun u =>
      coherentVerifierExtend m T out x (S.symm (u,y.2) ∘ e.symm)) y.1 =_
    rw [hx]
    simp only [coherentVerifierExtend,hz,if_pos hb]
  · have hh (u) : coherentVerifierExtend m T out x (S.symm (u,y.2) ∘ e.symm)=0 := by
      simp only [coherentVerifierExtend,h,hb,ite_false]
    rw [show (fun u => coherentVerifierExtend m T out x (S.symm (u,y.2) ∘ e.symm))=0 from funext hh,
      pairCircuitVector_zero]
    simp only [coherentVerifierExtend,hz,hb,ite_false,Pi.zero_apply]

theorem coherentVerifierExtend_clean {w : ℕ} (m T : ℕ) (out : Fin w)
    (x : (Fin (repeatedRegisterWidth w m) → Bool) → ℂ) (z : Fin (coherentVerifierWidth m T out) → Bool)
    (hz : ∃ i : Fin (coherentVerifierWidth m T out), repeatedRegisterWidth w m ≤ i.val ∧ z i=true) :
    coherentVerifierExtend m T out x z=0 := by
  obtain ⟨i,hi,hb⟩ := hz
  let j : Fin (coherentVerifierTail m T out) :=
    ⟨i.val-repeatedRegisterWidth w m,by
      have hh := i.isLt
      unfold coherentVerifierTail
      omega⟩
  have he : coherentVerifierLayout m T out (Fin.natAdd (repeatedRegisterWidth w m) j)=i := by
    apply Fin.ext
    change repeatedRegisterWidth w m+(i.val-repeatedRegisterWidth w m)=i.val
    omega
  have hj : (coherentVerifierSplit m T out z).2 j=true := by
    change z (coherentVerifierLayout m T out (Fin.natAdd (repeatedRegisterWidth w m) j))=true
    rw [he,hb]
  have hh : ¬∀ i, (coherentVerifierSplit m T out z).2 i=false := fun h =>
    (by decide : true≠false) (hj.symm.trans (h j))
  simp only [coherentVerifierExtend,hh,ite_false]

theorem coherentVerifier_threshold {w : ℕ} (g : List (CircuitPairInstruction w)) (m T : ℕ) (out : Fin w)
    (x : (Fin (repeatedRegisterWidth w m) → Bool) → ℂ) :
    (∑ z, if z (coherentVerifierOutput m T out) then
      Complex.normSq (pairCircuitVector (coherentVerifierCircuit g m T out) (coherentVerifierExtend m T out x) z) else 0) =
    ∑ z, if T≤(((repeatedReadoutSlots m out).map (zeroExtendBitRegister z)).map Bool.toNat).sum then
      Complex.normSq (coherentVerifierExtend m T out (pairCircuitVector (repeatedPairCircuit g m) x) z) else 0 := by
  have h := coherentAcceptanceCount_exact (repeatedReadoutSlots m out) T _ (repeatedReadoutSlots_below m out)
  simp only [coherentVerifierCircuit,pairCircuitVector_append,coherentVerifierBeforeCounter]
  exact h.2 _ (fun z hz => coherentVerifierExtend_clean m T out _ z hz)

end QMA1D

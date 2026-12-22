import CslibFrontier.Computability.Circuit.Quantum.PhaseCode
import CslibFrontier.Computability.Circuit.Quantum.Input

/-! Real simulation splits the acceptance of an arbitrary complex witness
into the acceptance of two states in the original Hilbert space. -/

namespace QMA1D

open Cslib.Quantum Finset

private noncomputable def decodeRealPart {n : ℕ} (v : Qubits (n+1)) (imaginary : Bool) :
    Qubits n :=
  WithLp.toLp 2 fun x =>
    let a := v.ofLp (Fin.snoc x false)
    let b := v.ofLp (Fin.snoc x true)
    if imaginary then ⟨a.im,b.im⟩ else ⟨a.re,b.re⟩

private theorem splitRealState {n : ℕ} (v : Qubits (n+1)) :
    v = realEncode (decodeRealPart v false) + Complex.I • realEncode (decodeRealPart v true) := by
  ext x
  rw [← Fin.snoc_init_self x]
  cases x (Fin.last n) <;>
    simp only [WithLp.ofLp_add,WithLp.ofLp_smul,Pi.add_apply,Pi.smul_apply,realEncode_apply_snoc,
      decodeRealPart,Bool.false_eq_true,ite_true,ite_false,smul_eq_mul] <;>
    rw [mul_comm Complex.I,Complex.re_add_im]

private theorem measureProb_realParts {n : ℕ} (a b : Qubits n)
    (S : Finset (Fin (n+1) → Bool)) :
    measureProb (realEncode a + Complex.I • realEncode b) S =
      measureProb (realEncode a) S + measureProb (realEncode b) S := by
  rw [measureProb,measureProb,measureProb,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  simp only [WithLp.ofLp_add,WithLp.ofLp_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    realEncode_apply]
  cases x (Fin.last n) <;>
    simp [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im] <;> ring

/-- Every state in the larger register decomposes into two original states,
with additive squared norms and additive measurement probabilities. -/
theorem realSimulation_witnessSplit {n : ℕ} {R : Circuit (n+1)} {C : Circuit n}
    (h : R.RealSimulates C) (v : Qubits (n+1)) (S : Finset (Fin n → Bool)) :
    ∃ a b : Qubits n, ‖v‖^2 = ‖a‖^2 + ‖b‖^2 ∧
      measureProb (R.eval v) (univ.filter fun z => Fin.init z ∈ S) =
        measureProb (C.eval a) S + measureProb (C.eval b) S := by
  let a := decodeRealPart v false
  let b := decodeRealPart v true
  have hv : v = realEncode a + Complex.I • realEncode b := splitRealState v
  refine ⟨a,b,?_,?_⟩
  · rw [← measureProb_univ v,hv,measureProb_realParts]
    have hnorm (q : Qubits n) : measureProb (realEncode q) univ = ‖q‖^2 := by
      simpa [measureProb_univ] using measureProb_realEncode q univ
    rw [hnorm,hnorm]
  · rw [hv,map_add,map_smul,h a,h b,measureProb_realParts,
      measureProb_realEncode,measureProb_realEncode]

/-- Soundness of the real gate translation accounts for every complex state
on the enlarged register, including states entangled with the phase qubit. -/
theorem phaseCodes_witnessSplit {n : ℕ} {gs : List PhaseGateCode}
    (h : ∀ c ∈ gs, c.WellFormed n) (v : Qubits (n+1)) (S : Finset (Fin n → Bool)) :
    ∃ a b : Qubits n, ‖v‖^2 = ‖a‖^2 + ‖b‖^2 ∧
      measureProb (Circuit.eval (Circuit.ofCodes (n+1) (PhaseGateCode.toRealCodes n gs)) v)
        (univ.filter fun z => Fin.init z ∈ S) =
      measureProb (Circuit.eval (Circuit.ofPhaseCodes n gs) a) S +
        measureProb (Circuit.eval (Circuit.ofPhaseCodes n gs) b) S :=
  realSimulation_witnessSplit (PhaseGateCode.realSimulates_toRealCodes h) v S

/-- Extend a witness register by the final wire of the full circuit. -/
def phaseWitnessWires {w n : ℕ} (e : Fin w ↪ Fin n) : Fin (w+1) ↪ Fin (n+1) where
  toFun := Fin.lastCases (Fin.last n) fun i => (e i).castSucc
  inj' := by
    intro a b
    refine Fin.lastCases ?_ (fun a => ?_) a
    · refine Fin.lastCases ?_ (fun b => ?_) b
      · simp
      · simp only [Fin.lastCases_last,Fin.lastCases_castSucc]
        exact fun h => (Fin.castSucc_ne_last _ h.symm).elim
    · refine Fin.lastCases ?_ (fun b => ?_) b
      · simp
      · simp

@[simp] theorem phaseWitnessWires_last {w n : ℕ} (e : Fin w ↪ Fin n) :
    phaseWitnessWires e (Fin.last w) = Fin.last n := by
  change Fin.lastCases (motive := fun _ : Fin (w+1) => Fin (n+1))
    (Fin.last n) (fun i : Fin w => (e i).castSucc) (Fin.last w) = _
  simp

@[simp] theorem phaseWitnessWires_castSucc {w n : ℕ} (e : Fin w ↪ Fin n) (i : Fin w) :
    phaseWitnessWires e i.castSucc = (e i).castSucc := by
  change Fin.lastCases (motive := fun _ : Fin (w+1) => Fin (n+1))
    (Fin.last n) (fun j : Fin w => (e j).castSucc) i.castSucc = _
  simp

private theorem phaseWitnessWires_comp {w n : ℕ} (e : Fin w ↪ Fin n) (y : Fin n → Bool) (b : Bool) :
    (Fin.snoc y b) ∘ phaseWitnessWires e = Fin.snoc (y ∘ e) b := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [Function.comp_apply]

private theorem phaseWitnessWires_agree {w n : ℕ} (e : Fin w ↪ Fin n) (x y : Fin n → Bool)
    (b : Bool) :
    AgreeOff (phaseWitnessWires e) (Fin.snoc y b) (Fin.snoc x false) ↔ AgreeOff e y x := by
  constructor
  · intro h j hj
    have hJ (i : Fin (w+1)) : phaseWitnessWires e i ≠ j.castSucc := by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp [eq_comm]
      · simpa using hj i
    simpa using h j.castSucc hJ
  · intro h j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · intro hj
      exact (hj (Fin.last w) (phaseWitnessWires_last e)).elim
    · intro hj
      have hJ (i : Fin w) : e i≠j := by
        intro he
        exact hj i.castSucc (by simp [he])
      simpa using h j hJ

private theorem decodeRealPart_embed {w n : ℕ} (e : Fin w ↪ Fin n) (x : Fin n → Bool)
    (v : Qubits (w+1)) (b : Bool) :
    decodeRealPart (embedState (phaseWitnessWires e) (Fin.snoc x false) v) b =
      embedState e x (decodeRealPart v b) := by
  ext y
  simp only [decodeRealPart,WithLp.ofLp_toLp]
  simp only [embedState_apply,phaseWitnessWires_comp,phaseWitnessWires_agree]
  by_cases h : AgreeOff e y x <;> cases b <;> simp [h,Complex.ext_iff]

private theorem realEncode_embed {w n : ℕ} (e : Fin w ↪ Fin n) (x : Fin n → Bool)
    (v : Qubits w) :
    realEncode (embedState e x v) =
      embedState (phaseWitnessWires e) (Fin.snoc x false) (realEncode v) := by
  ext z
  rw [← Fin.snoc_init_self z]
  simp only [realEncode_apply_snoc,embedState_apply,phaseWitnessWires_agree,phaseWitnessWires_comp]
  by_cases h : AgreeOff e (Fin.init z) x <;> cases z (Fin.last n) <;> simp [h]

/-- The real encoding of a witness produces exactly its original acceptance
probability, including when the verifier has classical inputs and clean ancillas. -/
theorem phaseCodes_cleanWitness_exact {w n : ℕ} {gs : List PhaseGateCode}
    (h : ∀ c ∈ gs, c.WellFormed n) (e : Fin w ↪ Fin n) (x : Fin n → Bool)
    (v : Qubits w) (S : Finset (Fin n → Bool)) :
    ‖realEncode v‖ = ‖v‖ ∧
      measureProb (Circuit.eval (Circuit.ofCodes (n+1) (PhaseGateCode.toRealCodes n gs))
        (embedState (phaseWitnessWires e) (Fin.snoc x false) (realEncode v)))
        (univ.filter fun z => Fin.init z ∈ S) =
      measureProb (Circuit.eval (Circuit.ofPhaseCodes n gs) (embedState e x v)) S := by
  constructor
  · simpa [measureProb_univ] using measureProb_realEncode v univ
  · rw [← realEncode_embed,PhaseGateCode.realSimulates_toRealCodes h,measureProb_realEncode]

/-- Realifying the phase gates preserves the acceptance bounds on witnesses
with fixed classical input bits and fixed clean ancillas. -/
theorem phaseCodes_cleanWitnessSplit {w n : ℕ} {gs : List PhaseGateCode}
    (h : ∀ c ∈ gs, c.WellFormed n) (e : Fin w ↪ Fin n) (x : Fin n → Bool)
    (v : Qubits (w+1)) (S : Finset (Fin n → Bool)) :
    ∃ a b : Qubits w, ‖v‖^2 = ‖a‖^2 + ‖b‖^2 ∧
      measureProb (Circuit.eval (Circuit.ofCodes (n+1) (PhaseGateCode.toRealCodes n gs))
        (embedState (phaseWitnessWires e) (Fin.snoc x false) v))
        (univ.filter fun z => Fin.init z ∈ S) =
      measureProb (Circuit.eval (Circuit.ofPhaseCodes n gs) (embedState e x a)) S +
        measureProb (Circuit.eval (Circuit.ofPhaseCodes n gs) (embedState e x b)) S := by
  let R := Circuit.ofCodes (n+1) (PhaseGateCode.toRealCodes n gs)
  let C := Circuit.ofPhaseCodes n gs
  let W := embedState (phaseWitnessWires e) (Fin.snoc x false) v
  have hr : R.RealSimulates C := PhaseGateCode.realSimulates_toRealCodes h
  refine ⟨decodeRealPart v false,decodeRealPart v true,?_,?_⟩
  · conv_lhs => rw [← measureProb_univ v,splitRealState v,measureProb_realParts]
    have hnorm (q : Qubits w) : measureProb (realEncode q) univ = ‖q‖^2 := by
      simpa [measureProb_univ] using measureProb_realEncode q univ
    rw [hnorm,hnorm]
  · change measureProb (R.eval W) _ = _
    rw [splitRealState W,map_add,map_smul,hr,hr,measureProb_realParts,
      measureProb_realEncode,measureProb_realEncode]
    simp only [W,C,decodeRealPart_embed]

end QMA1D

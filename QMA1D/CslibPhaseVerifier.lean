import CslibFrontier.Computability.Complexity.Classes.QMA
import QMA1D.CslibRealWitness

/-! Compile uniform verifiers with controlled phase gates to the Cslib
PromiseQMA gate set, with the phase qubit accounted for in the witness. -/

namespace QMA1D

open Cslib.Quantum Cslib.Quantum.GateCode Cslib.Complexity Turing.MultiTapeTM Finset

structure UniformPhaseVerifierFamily extends UniformPhaseCircuitFamily where
  witnessLength : ℕ → ℕ
  computableInPolyTime_witnessLength : ComputableInPolyTime witnessLength encUnary encUnary
  add_witnessLength_le : ∀ n, n+witnessLength n≤width n

namespace UniformPhaseVerifierFamily

private def phaseSwap (p m : ℕ) : List GateCode :=
  if p=m then [] else swapWireCodes p m

private theorem phaseSwap_classical {p m : ℕ} (h : p≤m) : IsClassical (m+1) (phaseSwap p m) := by
  unfold phaseSwap
  split
  · intro _ hg
    simp at hg
  · exact isClassical_swapWireCodes ‹p≠m› (by omega) (by omega)

/-- Uniform realification with the extra witness qubit moved to the phase wire. -/
def realify (V : UniformPhaseVerifierFamily) : UniformVerifierFamily where
  width n := V.width n+1
  gates n := phaseSwap (n+V.witnessLength n) (V.width n) ++
    PhaseGateCode.toRealCodes (V.width n) (V.gates n)
  computableInPolyTime_width := by
    have := V.computableInPolyTime_width
    fun_prop
  computableInPolyTime_gates := by
    have := V.computableInPolyTime_width
    have := V.computableInPolyTime_witnessLength
    have := PhaseGateCode.computableInPolyTime_toRealCodes
      V.computableInPolyTime_width V.computableInPolyTime_gates
    unfold phaseSwap swapWireCodes
    fun_prop
  le_width n := (V.le_width n).trans (Nat.le_succ _)
  width_pos _ := Nat.succ_pos _
  wellFormed n _ hg := by
    rcases List.mem_append.mp hg with h | h
    · exact (phaseSwap_classical (V.add_witnessLength_le n) _ h).2
    · exact PhaseGateCode.wellFormed_toRealCodes (V.wellFormed n) _ h
  witnessLength n := V.witnessLength n+1
  computableInPolyTime_witnessLength := by
    have := V.computableInPolyTime_witnessLength
    fun_prop
  add_witnessLength_le n := by
    have := V.add_witnessLength_le n
    omega

private theorem phaseSwap_run {p m : ℕ} (hp : p≤m) (y : Fin (m+1) → Bool) :
    classicalRun (phaseSwap p m) y = y ∘ Equiv.swap ⟨p,by omega⟩ (Fin.last m) := by
  let a : Fin (m+1) := ⟨p,by omega⟩
  let b := Fin.last m
  by_cases h : p=m
  · subst p
    simp [phaseSwap,classicalRun,Fin.last]
  · unfold phaseSwap
    rw [ite_eq_right h]
    have hNe : m≠p := fun he => h he.symm
    funext j
    change classicalRun (swapWireCodes p m) y j = y (Equiv.swap a b j)
    by_cases hj : j=a
    · subst j
      rw [Equiv.swap_apply_left,← readBit_fin (classicalRun (swapWireCodes p m) y) a]
      change readBit (classicalRun (swapWireCodes p m) y) p = y b
      rw [readBit_classicalRun_swapWireCodes h (by omega) (by omega)]
      exact readBit_fin y b
    · by_cases hj' : j=b
      · subst j
        rw [Equiv.swap_apply_right,← readBit_fin (classicalRun (swapWireCodes p m) y) b]
        change readBit (classicalRun (swapWireCodes p m) y) m = y a
        rw [← readBit_fin y a]
        change readBit (classicalRun (swapWireCodes p m) y) m = readBit y p
        simp [swapWireCodes,readBit_classicalStep,show p < m+1 by omega,hNe]
        cases readBit y p <;> cases readBit y m <;> rfl
      · have hL : j.val≠p := fun he => hj (Fin.ext he)
        have hR : j.val≠m := fun he => hj' (Fin.ext he)
        rw [Equiv.swap_apply_of_ne_of_ne hj hj',← readBit_fin (classicalRun (swapWireCodes p m) y) j,
          readBit_classicalRun_swapWireCodes_of_ne hL hR,readBit_fin]

private theorem glue_after_swap {w m : ℕ} (e e' : Fin w ↪ Fin m) (P : Equiv.Perm (Fin m))
    (he : ∀ i, P (e' i)=e i) (x y : Fin m → Bool) (hx : x ∘ P=y) (z : Fin w → Bool) :
    glue e z x ∘ P=glue e' z y := by
  funext j
  by_cases h : ∃ i, e' i=j
  · obtain ⟨i,rfl⟩ := h
    rw [Function.comp_apply,he,glue_apply_emb,glue_apply_emb]
  · have hj : ∀ i, e' i≠j := fun i hi => h ⟨i,hi⟩
    rw [Function.comp_apply,glue_of_not _ _ _ (fun i hi => hj i (P.injective ((he i).trans hi))),
      glue_of_not _ _ _ hj]
    exact congrFun hx j

private theorem phaseSwap_input {m w : ℕ} (x : List Bool) (h : x.length+w≤m) (v : Qubits (w+1)) :
    let e := blockEmb x.length h
    let E := blockEmb (N := m+1) x.length (show x.length+(w+1)≤m+1 by omega)
    (Circuit.ofCodes (m+1) (phaseSwap (x.length+w) m)).eval (embedState E (inputState (m+1) x) v) =
      embedState (phaseWitnessWires e) (Fin.snoc (inputState m x) false) v := by
  intro e E
  apply Circuit.eval_ofCodes_embedState (phaseSwap_classical h)
  intro z
  rw [phaseSwap_run h]
  let a : Fin (m+1) := ⟨x.length+w,by omega⟩
  let b := Fin.last m
  apply glue_after_swap E (phaseWitnessWires e) (Equiv.swap a b)
  · intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [phaseWitnessWires_last,Equiv.swap_apply_right]
      apply Fin.ext
      simp [a,E,blockEmb_apply_val,Nat.add_comm]
    · rw [phaseWitnessWires_castSucc,Equiv.swap_apply_of_ne_of_ne]
      · apply Fin.ext
        rfl
      · intro he
        have he' := congrArg Fin.val he
        simp only [e,a,Fin.val_castSucc,blockEmb_apply_val] at he'
        omega
      · exact Fin.castSucc_ne_last _
  · rw [← inputState_succ (by omega : x.length≤m)]
    funext j
    have ha : inputState (m+1) x a = false := by
      rw [← readBit_fin (inputState (m+1) x) a]
      exact readBit_inputState_of_le (by dsimp [a]; omega)
    have hb : inputState (m+1) x b = false := by
      rw [← readBit_fin (inputState (m+1) x) b]
      exact readBit_inputState_of_le (by dsimp [b]; omega)
    change inputState (m+1) x (Equiv.swap a b j) = inputState (m+1) x j
    by_cases hj : j=a
    · rw [hj,Equiv.swap_apply_left,ha,hb]
    · by_cases hj' : j=b
      · rw [hj',Equiv.swap_apply_right,ha,hb]
      · rw [Equiv.swap_apply_of_ne_of_ne hj hj']

noncomputable def acceptProb (V : UniformPhaseVerifierFamily) (x : List Bool)
    (v : Qubits (V.witnessLength x.length)) : ℝ :=
  let m := V.width x.length
  let e := blockEmb x.length (V.add_witnessLength_le x.length)
  measureProb ((Circuit.ofPhaseCodes m (V.gates x.length)).eval (embedState e (inputState m x) v)) (accepting m)

private theorem accepting_last {m : ℕ} (h : 0<m) :
    accepting (m+1) = univ.filter (fun z : Fin (m+1) → Bool => Fin.init z∈accepting m) := by
  ext z
  simp only [mem_accepting h,mem_accepting (Nat.succ_pos m),mem_filter,mem_univ,true_and]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem realify_acceptProb_exact (V : UniformPhaseVerifierFamily) (x : List Bool)
    (v : Qubits (V.witnessLength x.length)) :
    ‖realEncode v‖=‖v‖ ∧ V.realify.acceptProb x (realEncode v)=V.acceptProb x v := by
  simp only [UniformVerifierFamily.acceptProb,UniformVerifierFamily.witnessQubits,realify]
  rw [Circuit.ofCodes_append,Circuit.eval_append,phaseSwap_input,
    accepting_last (V.width_pos x.length)]
  exact phaseCodes_cleanWitness_exact (V.wellFormed _) _ _ _ _

set_option backward.isDefEq.respectTransparency false in
theorem realify_acceptProb_split (V : UniformPhaseVerifierFamily) (x : List Bool)
    (v : Qubits (V.realify.witnessLength x.length)) :
    ∃ a b : Qubits (V.witnessLength x.length), ‖v‖^2=‖a‖^2+‖b‖^2 ∧
      V.realify.acceptProb x v=V.acceptProb x a+V.acceptProb x b := by
  simp only [UniformVerifierFamily.acceptProb,UniformVerifierFamily.witnessQubits,realify]
  rw [Circuit.ofCodes_append,Circuit.eval_append,phaseSwap_input,
    accepting_last (V.width_pos x.length)]
  exact phaseCodes_cleanWitnessSplit (V.wellFormed _) _ _ _ _

private theorem acceptProb_scaled (V : UniformPhaseVerifierFamily) (x : List Bool)
    {s : ℝ} (h : ∀ v, ‖v‖=1 → V.acceptProb x v≤s)
    (v : Qubits (V.witnessLength x.length)) :
    V.acceptProb x v≤s*‖v‖^2 := by
  by_cases hv : ‖v‖=0
  · have hz := norm_eq_zero.mp hv
    subst v
    simp [acceptProb,measureProb]
  · let r : ℂ := ‖v‖
    let u : Qubits (V.witnessLength x.length) := r⁻¹ • v
    have hr : r≠0 := by
      dsimp only [r]
      exact_mod_cast hv
    have hR : ‖r‖=‖v‖ := by simp [r,Complex.norm_real]
    have hu : ‖u‖=1 := by
      dsimp only [u]
      rw [norm_smul,norm_inv,hR,inv_mul_cancel₀ hv]
    have hv' : r • u=v := by
      dsimp only [u]
      rw [smul_smul,mul_inv_cancel₀ hr,one_smul]
    have hmul : V.acceptProb x (r • u)=‖r‖^2 * V.acceptProb x u := by
      simp [acceptProb,map_smul,measureProb_smul]
    rw [hv',hR] at hmul
    rw [hmul,mul_comm s]
    exact mul_le_mul_of_nonneg_left (h u hu) (sq_nonneg _)

/-- Convert any established phase-verifier promise bounds to Cslib's definition. -/
theorem realify_isQMAVerifier (V : UniformPhaseVerifierFamily) {α : Type}
    (enc : α ↪ List Bool) (P : Cslib.Complexity.PromiseProblem α) (c s : ℕ → ℝ)
    (h : ∀ a,
      (a∈P.yes → ∃ v, ‖v‖=1 ∧ c (enc a).length≤V.acceptProb (enc a) v) ∧
      (a∈P.no → ∀ v, ‖v‖=1 → V.acceptProb (enc a) v≤s (enc a).length)) :
    P.IsQMAVerifier enc c s V.realify := by
  intro a
  constructor
  · intro ha
    obtain ⟨v,hv,hYes⟩ := (h a).1 ha
    obtain ⟨hn,hp⟩ := V.realify_acceptProb_exact (enc a) v
    exact ⟨realEncode v,hn.trans hv,hp.symm ▸ hYes⟩
  · intro ha v hv
    obtain ⟨u,w,hn,hp⟩ := V.realify_acceptProb_split (enc a) v
    rw [hv,one_pow] at hn
    rw [hp]
    calc
      _ ≤ s (enc a).length*‖u‖^2 + s (enc a).length*‖w‖^2 := add_le_add
        (acceptProb_scaled V (enc a) ((h a).2 ha) u) (acceptProb_scaled V (enc a) ((h a).2 ha) w)
      _ = _ := by rw [← mul_add,← hn,mul_one]

end UniformPhaseVerifierFamily
end QMA1D

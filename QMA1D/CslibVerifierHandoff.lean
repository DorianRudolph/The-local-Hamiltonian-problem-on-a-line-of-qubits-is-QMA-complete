import CslibFrontier.Computability.Circuit.Quantum.Verifier
import QMA1D.CslibCircuitGates
import QMA1D.CslibWitnessPlacement
import QMA1D.XYZPromiseReduction

/-! Gate and register semantics of the original Cslib verifier in the Part I
circuit format. -/

namespace QMA1D

open Cslib.Quantum Cslib.Quantum.GateCode Finset

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem glue_nested {r m N : ℕ} (e : Fin r ↪ Fin m) (f : Fin m ↪ Fin N)
    (z : Fin r → Bool) (x : Fin m → Bool) (y : Fin N → Bool) :
    glue f (glue e z x) y = glue (e.trans f) z (glue f x y) := by
  funext j
  by_cases hj : ∃ i, f i=j
  · obtain ⟨i,rfl⟩ := hj
    rw [glue_apply_emb]
    by_cases hi : ∃ k, e k=i
    · obtain ⟨k,rfl⟩ := hi
      rw [glue_apply_emb]
      exact (glue_apply_emb (e.trans f) z (glue f x y) k).symm
    · rw [glue_of_not e _ _ (by simpa using hi)]
      rw [glue_of_not (e.trans f) _ _,glue_apply_emb]
      intro k hk
      exact hi ⟨k,f.injective hk⟩
  · have hJ (i : Fin m) : f i≠j := fun h => hj ⟨i,h⟩
    rw [glue_of_not f _ _ hJ,glue_of_not (e.trans f) _ _ (fun i => hJ (e i)),glue_of_not f _ _ hJ]

theorem embedState_nested {r m N : ℕ} (e : Fin r ↪ Fin m) (f : Fin m ↪ Fin N)
    (x : Fin m → Bool) (y : Fin N → Bool) (v : Qubits r) :
    embedState f y (embedState e x v) = embedState (e.trans f) (glue f x y) v := by
  rw [embedState_eq_sum e,embedState_eq_sum (e.trans f),map_sum]
  simp only [map_smul,embedState_ket,glue_nested]

theorem measureProb_embedState_pullback {m N : ℕ} (e : Fin m ↪ Fin N)
    (x : Fin N → Bool) (ψ : Qubits m) (S : Finset (Fin m → Bool)) :
    measureProb (embedState e x ψ) (univ.filter fun y => y ∘ e ∈ S) = measureProb ψ S := by
  unfold measureProb
  rw [sum_filter]
  calc
    _ = ∑ y, if AgreeOff e y x then (if y ∘ e ∈ S then ‖ψ.ofLp (y ∘ e)‖^2 else 0) else 0 := by
      apply sum_congr rfl
      intro y _
      rw [embedState_apply]
      by_cases h : AgreeOff e y x <;> by_cases hy : y ∘ e ∈ S <;> simp [h,hy]
    _ = _ := by
      rw [sum_agreeOff e x]
      simp only [glue_comp,← sum_filter,filter_mem_eq_inter,univ_inter]

private theorem measureProb_embedState_accepting {m N : ℕ} (h : m≤N) (hm : 0<m)
    (ψ : Qubits m) :
    measureProb (embedState (blockEmb 0 (by omega : 0+m≤N)) (fun _ => false) ψ) (accepting N) =
      measureProb ψ (accepting m) := by
  let e : Fin m ↪ Fin N := blockEmb 0 (by omega)
  have he : accepting N = univ.filter (fun y => y ∘ e ∈ accepting m) := by
    ext y
    rw [mem_accepting (by omega : 0<N),mem_filter,mem_accepting hm]
    simp only [mem_univ,true_and,Function.comp_apply]
    have hi : e ⟨0,hm⟩ = ⟨0,by omega⟩ := Fin.ext rfl
    rw [hi]
  rw [he]
  exact measureProb_embedState_pullback e _ _ _

private abbrev verifierCoreWidth (V : UniformVerifierFamily) (x : List Bool) : ℕ := V.width x.length
private abbrev verifierWitnessWidth (V : UniformVerifierFamily) (x : List Bool) : ℕ := V.witnessLength x.length
private abbrev verifierAncillas (V : UniformVerifierFamily) (x : List Bool) : ℕ := verifierCoreWidth V x+2
private abbrev verifierPaddedWidth (V : UniformVerifierFamily) (x : List Bool) : ℕ :=
  verifierAncillas V x+verifierWitnessWidth V x

private def verifierPrepCodes (V : UniformVerifierFamily) (x : List Bool) : List GateCode :=
  witnessSwapCodes x.length (verifierAncillas V x) (verifierWitnessWidth V x) ++ verifierInputWriteCodes x

/-- Gate code for the arbitrary-wire circuit. It first initializes the
classical input and witness registers, then runs the verifier and moves its
output to the last wire. -/
def cslibVerifierCodes (V : UniformVerifierFamily) (x : List Bool) : List GateCode :=
  verifierPrepCodes V x ++ V.gates x.length ++ swapWireCodes (verifierPaddedWidth V x-1) 0

private theorem wellFormed_mono {m N : ℕ} (h : m≤N) (g : GateCode) :
    g.WellFormed m → g.WellFormed N := by
  obtain ⟨b,t,cs⟩ := g
  cases b
  · rintro ⟨hl,hd,hv⟩
    exact ⟨hl,hd,fun j hj => (hv j hj).trans_le h⟩
  · rintro ⟨ht,rfl⟩
    exact ⟨ht.trans_le h,rfl⟩

theorem cslibVerifierCodes_wellFormed (V : UniformVerifierFamily) (x : List Bool) :
    ∀ g∈cslibVerifierCodes V x, g.WellFormed (verifierPaddedWidth V x) := by
  have hb : x.length+verifierWitnessWidth V x≤verifierCoreWidth V x := V.add_witnessLength_le _
  have hv : 0<verifierCoreWidth V x := V.width_pos _
  let a := verifierAncillas V x
  let W := verifierPaddedWidth V x
  have hb' : x.length+verifierWitnessWidth V x≤a := by dsimp [a,verifierAncillas]; omega
  have hW : W=a+verifierWitnessWidth V x := rfl
  have hSize : 2≤W := by dsimp [W,verifierPaddedWidth,verifierAncillas]; omega
  have hCore : verifierCoreWidth V x≤W := by dsimp [W,verifierPaddedWidth,verifierAncillas]; omega
  intro g hg
  rw [cslibVerifierCodes,List.mem_append,List.mem_append] at hg
  rcases hg with (h | h) | h
  · rw [verifierPrepCodes,List.mem_append] at h
    rcases h with h | h
    · exact (witnessSwapCodes_classical hb' hW.ge g h).2
    · exact (verifierInputWriteCodes_classical x (by omega : x.length≤W) g h).2
  · exact wellFormed_mono hCore g (V.wellFormed _ g h)
  · exact (isClassical_swapWireCodes (by omega : W-1≠0) (by omega) (by omega) g h).2

/-- The selected verifier circuit with its input hardwired, in the source
format consumed by the Part I reduction. -/
def cslibVerifierCircuitInput (V : UniformVerifierFamily) (x : List Bool) : RawHNNHardnessInput :=
  let W := verifierPaddedWidth V x
  have h : 2≤W := by dsimp [W,verifierPaddedWidth,verifierAncillas]; omega
  ⟨⟨W,h,(cslibVerifierCodes V x).flatMap (lowerCslibGate h)⟩,verifierAncillas V x,
    by dsimp [W,verifierPaddedWidth]; omega⟩

private theorem verifierBeforeReadout (V : UniformVerifierFamily) (x : List Bool)
    (ψ : Qubits (verifierWitnessWidth V x)) :
    let a := verifierAncillas V x
    let m := verifierCoreWidth V x
    let W := verifierPaddedWidth V x
    let e : Fin m ↪ Fin W := blockEmb 0 (by
      dsimp only [W,verifierPaddedWidth,verifierAncillas]; omega)
    Circuit.eval (Circuit.ofCodes W (verifierPrepCodes V x ++ V.gates x.length))
      (embedState (cleanWitnessWires a (verifierWitnessWidth V x)) (fun _ => false) ψ) =
    embedState e (fun _ => false)
      (Circuit.eval (Circuit.ofCodes m (V.gates x.length))
        (embedState (V.witnessQubits x.length) (inputState m x) ψ)) := by
  intro a m W e
  have h : x.length + verifierWitnessWidth V x ≤ m := V.add_witnessLength_le _
  have hA : m≤a := by dsimp only [a,m,verifierAncillas]; omega
  have hPrep := prepareCslibVerifierInput_exact x (h.trans hA) ψ
  rw [Circuit.ofCodes_append,Circuit.eval_append]
  change Circuit.eval (Circuit.ofCodes W _) (Circuit.eval (Circuit.ofCodes W (verifierPrepCodes V x)) _) = _
  rw [show Circuit.eval (Circuit.ofCodes W (verifierPrepCodes V x))
      (embedState (cleanWitnessWires a (verifierWitnessWidth V x)) (fun _ => false) ψ) =
      _ from hPrep]
  have hMap : Circuit.ofCodes W (V.gates x.length) = (Circuit.ofCodes m (V.gates x.length)).mapWires e := by
    simpa only [show shift 0 = id from funext shift_zero,List.map_id_fun,id] using
      Circuit.ofCodes_map_shift (o := 0) (show 0+m≤W by dsimp [W,verifierPaddedWidth,verifierAncillas,m]; omega)
        (V.wellFormed x.length)
  rw [hMap,← Circuit.eval_mapWires_embedState]
  congr 1
  rw [embedState_nested]
  have he : (V.witnessQubits x.length).trans e =
      blockEmb x.length (show x.length+verifierWitnessWidth V x≤W by
        dsimp only [W,verifierPaddedWidth,a]; omega) := by
    ext j
    rfl
  have hInput : glue e (inputState m x) (fun _ => false) = inputState W x := by
    funext j
    unfold e
    rw [glue_blockEmb_apply]
    by_cases hj : j.val<m
    · have hJ : 0≤j.val ∧ j.val<0+m := by omega
      rw [dite_eq_left hJ]
      change x.getD (j.val-0) false = x.getD j.val false
      rw [Nat.sub_zero]
    · have hJ : ¬(0≤j.val ∧ j.val<0+m) := by omega
      rw [dite_eq_right hJ]
      change false = x.getD j.val false
      have hh : ¬j.val<x.length := by omega
      simp [List.getD_eq_getElem?_getD,getElem?_neg x j.val hh]
  rw [he,hInput]

private theorem readoutMask_as_measure {W : ℕ} (hW : 0<W) (v : Qubits W) :
    ‖clockDataMask hnnWireReadoutRejects v‖^2 =
      measureProb v (univ.filter (fun y : Fin W → Bool => y ⟨W-1,by omega⟩=false)) := by
  rw [clockDataMask_norm_sq,measureProb,sum_filter]
  apply sum_congr rfl
  intro y _
  have hi : W-1<W := by omega
  have he : hnnWireReadoutRejects y = (!y ⟨W-1,hi⟩) := by
    unfold hnnWireReadoutRejects
    rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hi),List.getElem_ofFn]
    cases y ⟨W-1,hi⟩ <;> rfl
  rw [he]
  cases y ⟨W-1,hi⟩ <;> simp [Complex.sq_norm]

private theorem lastSwap_rejectMeasure {W : ℕ} (hW : 2≤W) (v : Qubits W) :
    ‖clockDataMask hnnWireReadoutRejects
        (Circuit.eval (Circuit.ofCodes W (swapWireCodes (W-1) 0)) v)‖^2 =
      ‖v‖^2-measureProb v (accepting W) := by
  rw [readoutMask_as_measure (by omega)]
  have g : IsClassical W (swapWireCodes (W-1) 0) := isClassical_swapWireCodes (by omega) (by omega) (by omega)
  have hc : (accepting W)ᶜ = univ.filter (fun y => y∉accepting W) := by
    ext y
    simp
  rw [Circuit.measureProb_eval_ofCodes g,← measureProb_compl v (accepting W),hc,measureProb,sum_filter]
  apply sum_congr rfl
  intro y _
  have hy := readBit_classicalRun_swapWireCodes (left := W-1) (right := 0)
    (by omega) (by omega) (by omega) y
  rw [readBit_of_lt _ (by omega : W-1<W),readBit_of_lt _ (by omega : 0<W)] at hy
  simp only [mem_filter,mem_univ,true_and,hy,mem_accepting (by omega : 0<W)]
  cases y ⟨0,by omega⟩ <;> simp

/-- On each clean witness, the lowered circuit has exactly the rejection
probability of the original Cslib verifier. -/
theorem cslibVerifierCircuit_rejection_exact (V : UniformVerifierFamily) (x : List Bool)
    (ψ : Qubits (verifierWitnessWidth V x)) :
    let p := cslibVerifierCircuitInput V x
    let v := embedState (cleanWitnessWires (verifierAncillas V x) (verifierWitnessWidth V x))
      (fun _ => false) ψ
    ‖clockDataMask hnnWireReadoutRejects (evalPairCircuit p.circuit.gates v)‖^2 =
      ‖ψ‖^2 - V.acceptProb x ψ := by
  intro p v
  let W := verifierPaddedWidth V x
  have hW : 2≤W := by dsimp [W,verifierPaddedWidth,verifierAncillas]; omega
  have hEq : evalPairCircuit p.circuit.gates v = Circuit.eval (Circuit.ofCodes W (cslibVerifierCodes V x)) v := by
    apply WithLp.ofLp_injective
    change (evalPairCircuit ((cslibVerifierCodes V x).flatMap (lowerCslibGate hW)) (WithLp.toLp 2 v.ofLp)).ofLp = _
    rw [pairCircuitVector_exact,lowerCslibCircuit_exact hW _ (cslibVerifierCodes_wellFormed V x)]
  calc
    _ = ‖clockDataMask (hnnWireReadoutRejects (width := W))
        (Circuit.eval (Circuit.ofCodes W (cslibVerifierCodes V x)) v)‖^2 :=
      congrArg (fun q : Qubits W => ‖clockDataMask hnnWireReadoutRejects q‖^2) hEq
    _ = _ := by
      rw [cslibVerifierCodes,Circuit.ofCodes_append,Circuit.eval_append,lastSwap_rejectMeasure hW,
        verifierBeforeReadout V x ψ,measureProb_embedState_accepting]
      · simp [UniformVerifierFamily.acceptProb]
      · dsimp [W,verifierPaddedWidth,verifierAncillas]; omega
      · exact V.width_pos _

private theorem acceptProb_of_unitBound (V : UniformVerifierFamily) (x : List Bool) {s : ℝ}
    (h : ∀ ψ : Qubits (verifierWitnessWidth V x), ‖ψ‖=1 → V.acceptProb x ψ≤s)
    (ψ : Qubits (verifierWitnessWidth V x)) :
    V.acceptProb x ψ≤‖ψ‖^2*s := by
  by_cases hz : ‖ψ‖=0
  · have hh := V.acceptProb_le x ψ
    simpa only [hz,zero_pow (by decide : (2 : ℕ)≠0),zero_mul] using hh
  let z : Qubits (verifierWitnessWidth V x) := (((‖ψ‖ : ℝ) : ℂ)⁻¹) • ψ
  have hn : ‖z‖=1 := by
    dsimp only [z]
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ hz]
  have hψ : ((‖ψ‖ : ℝ) : ℂ) • z=ψ := by
    dsimp only [z]
    rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast hz),one_smul]
  have he := V.acceptProb_smul x ((‖ψ‖ : ℝ) : ℂ) z
  rw [hψ,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at he
  rw [he]
  exact mul_le_mul_of_nonneg_left (h z hn) (sq_nonneg _)

/-- The input produced from a Cslib verifier preserves its completeness
and soundness as an instance of the Part I circuit promise problem. -/
theorem cslibVerifierCircuitInput_promises (V : UniformVerifierFamily) (x : List Bool) :
    let p := cslibVerifierCircuitInput V x
    ((∃ ψ : Qubits (V.witnessLength x.length), ‖ψ‖=1 ∧ (2/3 : ℝ)≤V.acceptProb x ψ) →
      pairVerifierAccepts p.ancillas p.circuit.gates) ∧
    ((∀ ψ : Qubits (V.witnessLength x.length), ‖ψ‖=1 → V.acceptProb x ψ≤(1/3 : ℝ)) →
      pairVerifierRejects p.ancillas p.circuit.gates) := by
  intro p
  let a := verifierAncillas V x
  let w := verifierWitnessWidth V x
  let E := embedState (cleanWitnessWires a w) (fun _ => false)
  constructor
  · rintro ⟨ψ,hψ,hYes⟩
    refine ⟨E ψ,(E.norm_map ψ).trans hψ,hnnClean_embedState a w ψ,?_⟩
    have hr := cslibVerifierCircuit_rejection_exact V x ψ
    change ‖clockDataMask hnnWireReadoutRejects (evalPairCircuit p.circuit.gates (E ψ))‖^2 =
      ‖ψ‖^2 - V.acceptProb x ψ at hr
    rw [hr,hψ,one_pow]
    linarith
  · intro hNo v hv
    have hv' : clockDataMask (hnnWireClean a) v=v := hv
    obtain ⟨ψ,hNorm,hvEq⟩ := exists_hnnClean_embedState (a := a) (w := w) v hv'
    have hψ := acceptProb_of_unitBound V x hNo ψ
    have hr := cslibVerifierCircuit_rejection_exact V x ψ
    change ‖clockDataMask hnnWireReadoutRejects (evalPairCircuit p.circuit.gates (E ψ))‖^2 =
      ‖ψ‖^2 - V.acceptProb x ψ at hr
    have he : E ψ=v := hvEq
    rw [he,hNorm] at hr
    rw [hr]
    rw [hNorm] at hψ
    calc
      _ = ‖v‖^2 - ‖v‖^2 * (1/3 : ℝ) := by ring
      _ ≤ _ := sub_le_sub_left hψ _

open Turing.MultiTapeTM

private theorem bitLength_polytime : ComputableInPolyTime (List.length (α := Bool)) encBits encUnary :=
  ComputableInPolyTime.length_bits

theorem verifierInputWriteCodes_polytime :
    ComputableInPolyTime verifierInputWriteCodes encBits (encList encGateCode) := by
  have hl := bitLength_polytime
  unfold verifierInputWriteCodes flipCodes
  fun_prop

theorem witnessSwapCodes_polytime {X : Type} {enc : X ↪ List Bool} {start source count : X → ℕ}
    (hs : ComputableInPolyTime start enc encUnary) (ha : ComputableInPolyTime source enc encUnary)
    (hw : ComputableInPolyTime count enc encUnary) :
    ComputableInPolyTime (fun x => witnessSwapCodes (start x) (source x) (count x)) enc
      (encList encGateCode) := by
  unfold witnessSwapCodes swapWireCodes
  fun_prop

/-- The gate codes, including hardwired input preparation and final
readout, are generated in CSLib polynomial time from the input bits. -/
theorem cslibVerifierCodes_polytime (V : UniformVerifierFamily) :
    ComputableInPolyTime (cslibVerifierCodes V) encBits (encList encGateCode) := by
  have hl := bitLength_polytime
  have ha : ComputableInPolyTime (verifierAncillas V) encBits encUnary := by
    unfold verifierAncillas verifierCoreWidth
    have := V.computableInPolyTime_width.comp hl
    fun_prop
  have hw : ComputableInPolyTime (verifierWitnessWidth V) encBits encUnary :=
    V.computableInPolyTime_witnessLength.comp hl
  have hW : ComputableInPolyTime (verifierPaddedWidth V) encBits encUnary := by
    unfold verifierPaddedWidth
    fun_prop
  have hMain := V.computableInPolyTime_gates.comp hl
  have hPrep := witnessSwapCodes_polytime hl ha hw
  have hInput := verifierInputWriteCodes_polytime
  unfold cslibVerifierCodes verifierPrepCodes swapWireCodes
  fun_prop

end QMA1D

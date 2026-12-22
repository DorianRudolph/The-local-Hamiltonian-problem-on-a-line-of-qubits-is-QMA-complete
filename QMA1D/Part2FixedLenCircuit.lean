import QMA1D.CslibHardness
import QMA1D.RationalComposedLongitudinalSupport

/-!
# Fixed-Length Classical Input Preparation for `UniformVerifierFamily`

Replaces `verifierInputWriteCodes` with a 3-gate-per-bit classical gadget
(`fixedLenInputWriteCodes`) that uses the exact same multiset of gates for `true` and `false`
bits. As a result, for any `V : UniformVerifierFamily` and any two inputs `x, y : List Bool`
of equal length, the lowered `RawHNNHardnessInput` has the exact same width, routed gate count,
physical chain length, Part I normalizer, threshold gap, and non-longitudinal Part I background.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace QMA1D.Part2

open Cslib.Quantum Cslib.Quantum.GateCode Cslib.Complexity Turing.MultiTapeTM
open QMA1D.PromiseStatement

/-- Fixed-length classical input preparation using ancilla wire `anc` (initially `false`):
    - for `true`: `[X anc, CNOT(anc, i), X anc]` flips wire `i` and restores `anc = false`,
    - for `false`: `[CNOT(anc, i), X anc, X anc]` leaves wire `i` unchanged and restores `anc = false`.
    Both branches use the exact same multiset of gates `{X anc, X anc, CNOT(anc, i)}`. -/
def fixedLenInputWriteCodes (anc : ℕ) (xs : List Bool) : List GateCode :=
  (List.range xs.length).flatMap fun i =>
    if xs.getD i false then
      [(false, anc, []), (false, i, [anc]), (false, anc, [])]
    else
      [(false, i, [anc]), (false, anc, []), (false, anc, [])]

private lemma fixedLenBit_classical {anc i W : ℕ} (hi : i < anc) (hanc : anc < W) (b : Bool) :
    IsClassical W (if b then [(false, anc, []), (false, i, [anc]), (false, anc, [])]
                   else [(false, i, [anc]), (false, anc, []), (false, anc, [])]) := by
  have h1 : GateCode.WellFormed W (false, anc, []) := by
    refine ⟨by simp, by simp, ?_⟩
    intro j hj; simp at hj; subst hj; exact hanc
  have h2 : GateCode.WellFormed W (false, i, [anc]) := by
    refine ⟨by simp, ?_, ?_⟩
    · simp; omega
    · intro j hj; simp at hj; rcases hj with rfl | rfl <;> omega
  cases b <;> intro g hg <;> simp at hg <;> rcases hg with rfl | rfl | rfl <;> exact ⟨rfl, by assumption⟩

lemma fixedLenInputWriteCodes_classical {anc W : ℕ} (x : List Bool)
    (hx : x.length ≤ anc) (hanc : anc < W) :
    IsClassical W (fixedLenInputWriteCodes anc x) := by
  intro g hg
  obtain ⟨i, hi, hmem⟩ := List.mem_flatMap.mp hg
  have hi' : i < x.length := List.mem_range.mp hi
  exact fixedLenBit_classical (by omega) hanc (x.getD i false) g hmem

private lemma classicalRun_fixedLenBit {anc i W : ℕ} (hi : i < anc) (hanc : anc < W) (b : Bool)
    (s : Fin W → Bool) (hs_anc : s ⟨anc, hanc⟩ = false) :
    classicalRun
      (if b then [(false, anc, []), (false, i, [anc]), (false, anc, [])]
       else [(false, i, [anc]), (false, anc, []), (false, anc, [])]) s =
      Function.update s ⟨i, by omega⟩ (s ⟨i, by omega⟩ ^^ b) := by
  have hiW : i < W := by omega
  have hne : (⟨i, hiW⟩ : Fin W) ≠ ⟨anc, hanc⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hne' : (⟨anc, hanc⟩ : Fin W) ≠ ⟨i, hiW⟩ := Ne.symm hne
  cases b
  · -- false: CNOT(anc, i), X anc, X anc
    simp only [Bool.false_eq_true, ↓reduceIte, classicalRun, List.foldl_cons, List.foldl_nil,
      classicalStep, GateCode.target, GateCode.controls, hanc, hiW, dite_true,
      List.all_cons, List.all_nil, Bool.and_true, readBit_of_lt _ hanc, hs_anc, Bool.xor_false,
      Function.update_eq_self]
    funext q
    by_cases hq : q = ⟨anc, hanc⟩
    · subst hq; simp [hs_anc]
    · simp [hq]
  · -- true: X anc, CNOT(anc, i), X anc
    simp only [↓reduceIte, classicalRun, List.foldl_cons, List.foldl_nil,
      classicalStep, GateCode.target, GateCode.controls, hanc, hiW, dite_true,
      List.all_cons, List.all_nil, Bool.and_true, readBit_of_lt _ hanc]
    funext q
    by_cases hqa : q = ⟨anc, hanc⟩
    · subst hqa
      simp [Function.update_of_ne hne', hs_anc]
    · by_cases hqi : q = ⟨i, hiW⟩
      · subst hqi
        simp [Function.update_of_ne hne, hs_anc]
      · simp [hqa, hqi]

private abbrev vCoreWidth (V : UniformVerifierFamily) (x : List Bool) : ℕ := V.width x.length
private abbrev vWitnessWidth (V : UniformVerifierFamily) (x : List Bool) : ℕ := V.witnessLength x.length
private abbrev vAncillas (V : UniformVerifierFamily) (x : List Bool) : ℕ := vCoreWidth V x + 2
private abbrev vPaddedWidth (V : UniformVerifierFamily) (x : List Bool) : ℕ := vAncillas V x + vWitnessWidth V x

/-- Fixed-length gate codes for a `UniformVerifierFamily` on input `x`. -/
def cslibVerifierCodesFixedLen (V : UniformVerifierFamily) (x : List Bool) : List GateCode :=
  witnessSwapCodes x.length (vAncillas V x) (vWitnessWidth V x) ++
    fixedLenInputWriteCodes (vCoreWidth V x) x ++
    V.gates x.length ++
    swapWireCodes (vPaddedWidth V x - 1) 0

lemma cslibVerifierCodesFixedLen_wellFormed (V : UniformVerifierFamily) (x : List Bool) :
    ∀ g ∈ cslibVerifierCodesFixedLen V x, g.WellFormed (vPaddedWidth V x) := by
  have hb : x.length + vWitnessWidth V x ≤ vCoreWidth V x := V.add_witnessLength_le _
  have hv : 0 < vCoreWidth V x := V.width_pos _
  let a := vAncillas V x
  let W := vPaddedWidth V x
  have hb' : x.length + vWitnessWidth V x ≤ a := by dsimp [a, vAncillas]; omega
  have hCore : vCoreWidth V x ≤ W := by dsimp [W, vPaddedWidth, vAncillas]; omega
  intro g hg
  simp only [cslibVerifierCodesFixedLen, List.mem_append] at hg
  rcases hg with ((h | h) | h) | h
  · exact (witnessSwapCodes_classical hb' le_rfl g h).2
  · exact (fixedLenInputWriteCodes_classical x (by omega) (by dsimp [W, vPaddedWidth, vAncillas]; omega) g h).2
  · obtain ⟨b, t, cs⟩ := g
    have hwf := V.wellFormed _ (b, t, cs) h
    cases b
    · rcases hwf with ⟨hl, hd, hlt⟩
      exact ⟨hl, hd, fun j hj => (hlt j hj).trans_le hCore⟩
    · rcases hwf with ⟨ht, rfl⟩
      exact ⟨ht.trans_le hCore, rfl⟩
  · exact (isClassical_swapWireCodes (by dsimp [W, vPaddedWidth, vAncillas]; omega)
      (by dsimp [W, vPaddedWidth, vAncillas]; omega)
      (by dsimp [W, vPaddedWidth, vAncillas]; omega) g h).2

/-- Fixed-length `RawHNNHardnessInput` associated to `V : UniformVerifierFamily` and `x : List Bool`. -/
def cslibVerifierCircuitInputFixedLen (V : UniformVerifierFamily) (x : List Bool) : RawHNNHardnessInput :=
  let W := vPaddedWidth V x
  have h : 2 ≤ W := by dsimp [W, vPaddedWidth, vAncillas]; omega
  ⟨⟨W, h, (cslibVerifierCodesFixedLen V x).flatMap (lowerCslibGate h)⟩, vAncillas V x,
    by dsimp [W, vPaddedWidth]; omega⟩

private lemma prepareFixedLen_exact (V : UniformVerifierFamily) (x : List Bool)
    (ψ : Qubits (vWitnessWidth V x)) :
    let a := vAncillas V x
    let w := vWitnessWidth V x
    let W := vPaddedWidth V x
    Circuit.eval (Circuit.ofCodes W
      (witnessSwapCodes x.length a w ++ fixedLenInputWriteCodes (vCoreWidth V x) x))
      (embedState (cleanWitnessWires a w) (fun _ => false) ψ) =
    embedState (blockEmb x.length (show x.length + w ≤ W by
      have := V.add_witnessLength_le x.length; dsimp [w, W, vPaddedWidth, vAncillas, vCoreWidth, vWitnessWidth]; omega))
      (inputState W x) ψ := by
  intro a w W
  have hb : x.length + w ≤ vCoreWidth V x := V.add_witnessLength_le x.length
  have hba : x.length + w ≤ a := by dsimp [a, vAncillas]; omega
  have hW_ge : x.length + w ≤ W := by dsimp [W, vPaddedWidth, vAncillas]; omega
  have hancW : vCoreWidth V x < W := by dsimp [W, vPaddedWidth, vAncillas]; omega
  rw [Circuit.ofCodes_append, Circuit.eval_append, moveCleanWitness_exact hba]
  have hcl : IsClassical W (fixedLenInputWriteCodes (vCoreWidth V x) x) :=
    fixedLenInputWriteCodes_classical x (by omega) hancW
  apply Circuit.eval_ofCodes_embedState hcl
  intro z
  have hprefix (k : ℕ) (hk : k ≤ x.length) :
      classicalRun ((List.range k).flatMap fun i =>
        if x.getD i false then [(false, vCoreWidth V x, []), (false, i, [vCoreWidth V x]), (false, vCoreWidth V x, [])]
        else [(false, i, [vCoreWidth V x]), (false, vCoreWidth V x, []), (false, vCoreWidth V x, [])])
        (glue (blockEmb x.length hW_ge) z (fun _ => false)) =
      glue (blockEmb x.length hW_ge) z
        (fun j : Fin W => if j.val < k then x.getD j.val false else false) := by
    induction k with
    | zero => simp [classicalRun]
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, classicalRun_append,
        ih (by omega)]
      have hanc_false :
          glue (blockEmb x.length hW_ge) z
            (fun j : Fin W => if j.val < k then x.getD j.val false else false) ⟨vCoreWidth V x, hancW⟩ = false := by
        rw [glue_blockEmb_apply]
        have hnot : ¬(x.length ≤ vCoreWidth V x ∧ vCoreWidth V x < x.length + w) := by omega
        rw [dif_neg hnot]
        simp [show ¬(vCoreWidth V x < k) by omega]
      have hkW : k < W := by omega
      rw [classicalRun_fixedLenBit (by omega) hancW (x.getD k false) _ hanc_false]
      funext j
      by_cases hj : j = ⟨k, hkW⟩
      · subst hj
        rw [Function.update_self, glue_blockEmb_apply, glue_blockEmb_apply]
        have hnot : ¬(x.length ≤ k ∧ k < x.length + w) := by omega
        rw [dif_neg hnot, dif_neg hnot]
        simp
      · have hjv : j.val ≠ k := fun h => hj (Fin.ext h)
        rw [Function.update_of_ne hj, glue_blockEmb_apply, glue_blockEmb_apply]
        by_cases h1 : x.length ≤ j.val ∧ j.val < x.length + w
        · rw [dif_pos h1, dif_pos h1]
        · rw [dif_neg h1, dif_neg h1]
          simp only [show (j.val < k + 1) ↔ j.val < k by omega]
  rw [fixedLenInputWriteCodes, hprefix x.length le_rfl]
  congr 1
  funext j
  simp only [inputState]
  by_cases hj : j.val < x.length
  · simp [hj, List.getD_eq_getElem?_getD]
  · simp [hj, List.getD_eq_getElem?_getD]

/-- Same rejection probability as `cslibVerifierCircuitInput`. -/
theorem cslibVerifierCircuitFixedLen_rejection_exact (V : UniformVerifierFamily) (x : List Bool)
    (ψ : Qubits (vWitnessWidth V x)) :
    let p := cslibVerifierCircuitInputFixedLen V x
    let v := embedState (cleanWitnessWires (vAncillas V x) (vWitnessWidth V x)) (fun _ => false) ψ
    ‖clockDataMask hnnWireReadoutRejects (evalPairCircuit p.circuit.gates v)‖ ^ 2 =
      ‖ψ‖ ^ 2 - V.acceptProb x ψ := by
  intro p v
  let a := vAncillas V x
  let w := vWitnessWidth V x
  let W := vPaddedWidth V x
  have hW : 2 ≤ W := by dsimp [W, vPaddedWidth, vAncillas]; omega
  have hba : x.length + w ≤ a := by
    have := V.add_witnessLength_le x.length
    dsimp [a, vAncillas, vCoreWidth, w, vWitnessWidth]; omega
  have h1 : evalPairCircuit p.circuit.gates v =
      Circuit.eval (Circuit.ofCodes W (cslibVerifierCodesFixedLen V x)) v := by
    apply WithLp.ofLp_injective
    change (evalPairCircuit ((cslibVerifierCodesFixedLen V x).flatMap (lowerCslibGate hW))
      (WithLp.toLp 2 v.ofLp)).ofLp = _
    rw [pairCircuitVector_exact, lowerCslibCircuit_exact hW _ (cslibVerifierCodesFixedLen_wellFormed V x)]
  have h2 : Circuit.eval (Circuit.ofCodes W (cslibVerifierCodesFixedLen V x)) v =
      Circuit.eval (Circuit.ofCodes W (cslibVerifierCodes V x)) v := by
    unfold cslibVerifierCodesFixedLen cslibVerifierCodes
    simp only [Circuit.ofCodes_append, Circuit.eval_append]
    congr 2
    have hprep1 := prepareFixedLen_exact V x ψ
    have hprep2 := prepareCslibVerifierInput_exact x hba ψ
    rw [← Circuit.eval_append, ← Circuit.ofCodes_append]
    exact hprep1.trans hprep2.symm
  rw [h1, h2]
  have horig := cslibVerifierCircuit_rejection_exact V x ψ
  dsimp only at horig
  have h3 : evalPairCircuit (cslibVerifierCircuitInput V x).circuit.gates v =
      Circuit.eval (Circuit.ofCodes W (cslibVerifierCodes V x)) v := by
    apply WithLp.ofLp_injective
    change (evalPairCircuit ((cslibVerifierCodes V x).flatMap (lowerCslibGate hW))
      (WithLp.toLp 2 v.ofLp)).ofLp = _
    rw [pairCircuitVector_exact, lowerCslibCircuit_exact hW _ (cslibVerifierCodes_wellFormed V x)]
  rwa [← h3]

/-- Completeness and soundness preservation for `cslibVerifierCircuitInputFixedLen`. -/
theorem cslibVerifierCircuitInputFixedLen_promises (V : UniformVerifierFamily) (x : List Bool) :
    let p := cslibVerifierCircuitInputFixedLen V x
    ((∃ ψ : Qubits (V.witnessLength x.length), ‖ψ‖ = 1 ∧ (2 / 3 : ℝ) ≤ V.acceptProb x ψ) →
      pairVerifierAccepts p.ancillas p.circuit.gates) ∧
    ((∀ ψ : Qubits (V.witnessLength x.length), ‖ψ‖ = 1 → V.acceptProb x ψ ≤ (1 / 3 : ℝ)) →
      pairVerifierRejects p.ancillas p.circuit.gates) := by
  intro p
  let a := vAncillas V x
  let w := vWitnessWidth V x
  let E := embedState (cleanWitnessWires a w) (fun _ => false)
  constructor
  · rintro ⟨ψ, hψ, hYes⟩
    refine ⟨E ψ, (E.norm_map ψ).trans hψ, hnnClean_embedState a w ψ, ?_⟩
    have hr := cslibVerifierCircuitFixedLen_rejection_exact V x ψ
    change ‖clockDataMask hnnWireReadoutRejects (evalPairCircuit p.circuit.gates (E ψ))‖ ^ 2 =
      ‖ψ‖ ^ 2 - V.acceptProb x ψ at hr
    rw [hr, hψ, one_pow]
    linarith
  · intro hNo v hv
    have hv' : clockDataMask (hnnWireClean a) v = v := hv
    obtain ⟨ψ, hNorm, hvEq⟩ := exists_hnnClean_embedState (a := a) (w := w) v hv'
    have hψ : V.acceptProb x ψ ≤ ‖ψ‖ ^ 2 * (1 / 3 : ℝ) := by
      by_cases hz : ‖ψ‖ = 0
      · simpa only [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] using V.acceptProb_le x ψ
      · let z : Qubits w := (((‖ψ‖ : ℝ) : ℂ)⁻¹) • ψ
        have hn : ‖z‖ = 1 := by
          dsimp only [z]
          rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hz]
        have he := V.acceptProb_smul x ((‖ψ‖ : ℝ) : ℂ) z
        have hψeq : ((‖ψ‖ : ℝ) : ℂ) • z = ψ := by
          dsimp only [z]; rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hz), one_smul]
        rw [hψeq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at he
        rw [he]
        exact mul_le_mul_of_nonneg_left (hNo z hn) (sq_nonneg _)
    have hr := cslibVerifierCircuitFixedLen_rejection_exact V x ψ
    change ‖clockDataMask hnnWireReadoutRejects (evalPairCircuit p.circuit.gates (E ψ))‖ ^ 2 =
      ‖ψ‖ ^ 2 - V.acceptProb x ψ at hr
    have hgoal : (2 / 3 : ℝ) * ‖ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 - V.acceptProb x ψ := by linarith
    rw [hvEq, hNorm] at hr
    rw [hNorm] at hgoal
    exact hgoal.trans_eq hr.symm

/-- Key length-invariance property: for any two inputs `x, y : List Bool` of equal length,
    `routeCircuit` has the exact same length on `cslibVerifierCircuitInputFixedLen V x` and `y`. -/
lemma cslibVerifierCircuitInputFixedLen_same_routed_length (V : UniformVerifierFamily)
    {x y : List Bool} (hxy : x.length = y.length) :
    (routeCircuit (cslibVerifierCircuitInputFixedLen V x).circuit.gates).length =
      (routeCircuit (cslibVerifierCircuitInputFixedLen V y).circuit.gates).length := by
  have hW : vPaddedWidth V x = vPaddedWidth V y := by
    simp only [vPaddedWidth, vAncillas, vCoreWidth, vWitnessWidth, hxy]
  have hlen_flatMap : ∀ {W : ℕ} (hW' : 2 ≤ W) (gs : List GateCode),
      (routeCircuit (gs.flatMap (lowerCslibGate hW'))).length =
        (gs.map fun g => (routeCircuit (lowerCslibGate hW' g)).length).sum := by
    intro W hW' gs
    induction gs with
    | nil => simp [routeCircuit]
    | cons g gs ih =>
      simp only [List.flatMap_cons, routeCircuit, List.flatMap_append, List.length_append,
        List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
  have hroute_bit : ∀ {W : ℕ} (hW' : 2 ≤ W) (anc i : ℕ) (b₁ b₂ : Bool),
      ((if b₁ then [(false, anc, []), (false, i, [anc]), (false, anc, [])]
        else [(false, i, [anc]), (false, anc, []), (false, anc, [])]).map
        fun g => (routeCircuit (lowerCslibGate hW' g)).length).sum =
      ((if b₂ then [(false, anc, []), (false, i, [anc]), (false, anc, [])]
        else [(false, i, [anc]), (false, anc, []), (false, anc, [])]).map
        fun g => (routeCircuit (lowerCslibGate hW' g)).length).sum := by
    intro W hW' anc i b₁ b₂
    cases b₁ <;> cases b₂ <;> simp <;> omega
  have hsum_flatMap : ∀ (l : List ℕ) (f : ℕ → List ℕ),
      (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
    intro l f
    induction l with
    | nil => simp
    | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]
  have hsameW : ∀ {W : ℕ} (hW' : 2 ≤ W) (anc : ℕ),
      ((fixedLenInputWriteCodes anc x).map fun g => (routeCircuit (lowerCslibGate hW' g)).length).sum =
      ((fixedLenInputWriteCodes anc y).map fun g => (routeCircuit (lowerCslibGate hW' g)).length).sum := by
    intro W hW' anc
    unfold fixedLenInputWriteCodes
    rw [hxy, List.map_flatMap, List.map_flatMap]
    rw [hsum_flatMap (List.range y.length), hsum_flatMap (List.range y.length)]
    congr 1
    apply List.map_congr_left
    intro i _
    exact hroute_bit hW' anc i (x.getD i false) (y.getD i false)
  have hWx : 2 ≤ vPaddedWidth V x := by dsimp [vPaddedWidth, vAncillas]; omega
  have hWy : 2 ≤ vPaddedWidth V y := by dsimp [vPaddedWidth, vAncillas]; omega
  have hlower_eq : ∀ (g : GateCode),
      (routeCircuit (lowerCslibGate hWx g)).length = (routeCircuit (lowerCslibGate hWy g)).length := by
    intro g
    revert hWx hWy
    rw [hW]
    intro _ _; rfl
  have hgx : (routeCircuit (cslibVerifierCircuitInputFixedLen V x).circuit.gates).length =
      ((cslibVerifierCodesFixedLen V x).map fun g => (routeCircuit (lowerCslibGate hWx g)).length).sum :=
    hlen_flatMap hWx (cslibVerifierCodesFixedLen V x)
  have hgy : (routeCircuit (cslibVerifierCircuitInputFixedLen V y).circuit.gates).length =
      ((cslibVerifierCodesFixedLen V y).map fun g => (routeCircuit (lowerCslibGate hWy g)).length).sum :=
    hlen_flatMap hWy (cslibVerifierCodesFixedLen V y)
  rw [hgx, hgy]
  simp_rw [hlower_eq]
  unfold cslibVerifierCodesFixedLen
  simp only [List.map_append, List.sum_append]
  have h1 : witnessSwapCodes x.length (vAncillas V x) (vWitnessWidth V x) =
      witnessSwapCodes y.length (vAncillas V y) (vWitnessWidth V y) := by
    simp only [vAncillas, vCoreWidth, vWitnessWidth, hxy]
  have h2 : vCoreWidth V x = vCoreWidth V y := by simp only [vCoreWidth, hxy]
  have h3 : V.gates x.length = V.gates y.length := by rw [hxy]
  have h4 : swapWireCodes (vPaddedWidth V x - 1) 0 = swapWireCodes (vPaddedWidth V y - 1) 0 := by
    rw [hW]
  rw [h1, h2, h3, h4, hsameW]

/-- `0 < (rawHNNPartISetupInput p).gap.value ≤ 1` for every `p : RawHNNHardnessInput`. -/
lemma rawHNNPartISetupInput_gap_bounds (p : RawHNNHardnessInput) :
    0 < (rawHNNPartISetupInput p).gap.value ∧ (rawHNNPartISetupInput p).gap.value ≤ 1 := by
  obtain ⟨params, _, hP⟩ := rawPartIPhysicalAssembly_promises
  obtain ⟨hB, _, _, _, _, _, hGapEq, hGapPos⟩ := hP p
  have hpos : 0 < (hnnPairSetupRecord p.circuit).gap.value := by
    have hBpos : (0 : ℚ) < 2 * (rawPartIPhysicalAssembly params p).2 := by linarith
    have : 0 < (hnnPairSetupRecord p.circuit).gap.value / (2 * (rawPartIPhysicalAssembly params p).2) := by
      rw [← hGapEq]; exact hGapPos
    exact (div_pos_iff_of_pos_right hBpos).mp this
  have hle : (hnnPairSetupRecord p.circuit).gap.value ≤ 1 := by
    obtain ⟨_, _, hgap⟩ := rawHNNInstance_thresholds_exact p
    change (hnnPairSetupRecord p.circuit).gap.value ≤ 1
    rw [hgap]
    set N := (hnnCompiledClockTrace p.circuit.width
      ((routeCircuitWithWork p.circuit.gates).1.length + 1)).length + 1
    set L := rawHNNPhysicalLength p
    have hN_ge : (1 : ℚ) ≤ (N : ℚ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hB_ge : (1 : ℚ) ≤ hnnCompileNormalizer L N := by
      unfold hnnCompileNormalizer
      exact one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 2)
    unfold hnnCompileRationalThresholds hnnCompileRawThresholds
    dsimp only
    have hden_pos : (0 : ℚ) < 48 * (N : ℚ) * hnnCompileNormalizer L N := by positivity
    have hdiff : (5 / (12 * (N : ℚ)) - 1 / (48 * (N : ℚ))) / (2 * hnnCompileNormalizer L N) -
        (1 / (3 * (N : ℚ)) + 1 / (48 * (N : ℚ))) / (2 * hnnCompileNormalizer L N) =
        1 / (48 * (N : ℚ) * hnnCompileNormalizer L N) := by
      have h1 : (N : ℚ) ≠ 0 := by linarith
      have h2 : hnnCompileNormalizer L N ≠ 0 := by linarith
      field_simp [h1, h2]; ring
    rw [hdiff]
    exact div_le_one_of_le₀ (by nlinarith) hden_pos.le
  exact ⟨hpos, hle⟩

private lemma cast_partIRationalNormalize_compute (params : PartIRationalParameters)
    {nx ny : ℕ} (hxy : nx = ny) (hx : 2 ≤ nx) (hy : 2 ≤ ny)
    {gx gy : ℚ} (hg : gx = gy)
    (Kx : Fin (nx - 1) → Matrix (Fin 64) (Fin 64) GaussianRat) :
    (partIRationalNormalize (partIRationalCompute params hx gx Kx).1
      (partIRationalCompute params hx gx Kx).2).cast (congrArg nPath hxy) =
    partIRationalNormalize (partIRationalCompute params hy gy
      (fun e => Kx (Fin.cast (congrArg (· - 1) hxy.symm) e))).1
      (partIRationalCompute params hy gy
      (fun e => Kx (Fin.cast (congrArg (· - 1) hxy.symm) e))).2 := by
  subst hxy; subst hg; rfl

/-- `rawHNNPhysicalLength` and Part I threshold gap depend only on `x.length`. -/
lemma cslibVerifierCircuitInputFixedLen_same_partI_setup (V : UniformVerifierFamily)
    (params : PartIRationalParameters) (hp : params.positiveScales)
    {x y : List Bool} (hxy : x.length = y.length) :
    let px := cslibVerifierCircuitInputFixedLen V x
    let py := cslibVerifierCircuitInputFixedLen V y
    ∃ hlen : rawHNNPhysicalLength px = rawHNNPhysicalLength py,
      ((rawPartIThreshold params true).value px).value -
        ((rawPartIThreshold params false).value px).value =
      ((rawPartIThreshold params true).value py).value -
        ((rawPartIThreshold params false).value py).value ∧
      ((rawPartIOutputXYZ params true px).cast (congrArg nPath hlen)).withoutLongitudinal =
        (rawPartIOutputXYZ params true py).withoutLongitudinal := by
  intro px py
  have hW : px.circuit.width = py.circuit.width := by
    simp only [px, py, cslibVerifierCircuitInputFixedLen, vPaddedWidth, vAncillas, vCoreWidth, vWitnessWidth, hxy]
  have hR : (routeCircuitWithWork px.circuit.gates).1.length =
      (routeCircuitWithWork py.circuit.gates).1.length := by
    rw [(routeCircuitWithWork_spec _).1, (routeCircuitWithWork_spec _).1]
    exact cslibVerifierCircuitInputFixedLen_same_routed_length V hxy
  have hlen : rawHNNPhysicalLength px = rawHNNPhysicalLength py := by
    change 2 * px.circuit.width * ((routeCircuitWithWork px.circuit.gates).1.length + 1) =
      2 * py.circuit.width * ((routeCircuitWithWork py.circuit.gates).1.length + 1)
    rw [hR]
    exact congrArg (fun w => 2 * w * ((routeCircuitWithWork py.circuit.gates).1.length + 1)) hW
  have hclock : pairClockNumbers px.circuit = pairClockNumbers py.circuit := by
    simp only [pairClockNumbers, hW, hR]
  have hsetup : hnnPairSetupRecord px.circuit = hnnPairSetupRecord py.circuit := by
    unfold hnnPairSetupRecord
    rw [hclock]
  have hgap_raw : (rawHNNPartISetupInput px).gap.value = (rawHNNPartISetupInput py).gap.value := by
    change (hnnPairSetupRecord px.circuit).gap.value = (hnnPairSetupRecord py.circuit).gap.value
    rw [hsetup]
  obtain ⟨hPosX, hLeX⟩ := rawHNNPartISetupInput_gap_bounds px
  obtain ⟨hPosY, hLeY⟩ := rawHNNPartISetupInput_gap_bounds py
  have hAx := rawPartIPhysicalAssembly_exact params hp px hPosX hLeX
  have hAy := rawPartIPhysicalAssembly_exact params hp py hPosY hLeY
  refine ⟨hlen, ?_, ?_⟩
  · rw [rawPartIThreshold_value, rawPartIThreshold_value, rawPartIThreshold_value, rawPartIThreshold_value]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [partIRationalThresholds_gap, partIRationalThresholds_gap]
    have hD : (rawPartIPhysicalAssembly params px).2 = (rawPartIPhysicalAssembly params py).2 := by
      rw [hAx, hAy]
      exact (partIRationalCompute_normalizer (rawHNNPartISetupInput px).lengthValid
          (rawHNNPartISetupInput px).gap.value (rawPartIHNNMatrix px)).trans
        ((congrArg₂ (partIRationalNormalizer params) hlen hgap_raw).trans
          (partIRationalCompute_normalizer (rawHNNPartISetupInput py).lengthValid
            (rawHNNPartISetupInput py).gap.value (rawPartIHNNMatrix py)).symm)
    rw [hD, hsetup]
  · have hpx : rawPartIOutputXYZ params true px =
        partIRationalNormalize (partIRationalCompute params (rawHNNPartISetupInput px).lengthValid
          (rawHNNPartISetupInput px).gap.value (rawPartIHNNMatrix px)).1
          (partIRationalCompute params (rawHNNPartISetupInput px).lengthValid
          (rawHNNPartISetupInput px).gap.value (rawPartIHNNMatrix px)).2 := by
      simp [rawPartIOutputXYZ, hAx]
      rfl
    have hpy : rawPartIOutputXYZ params true py =
        partIRationalNormalize (partIRationalCompute params (rawHNNPartISetupInput py).lengthValid
          (rawHNNPartISetupInput py).gap.value (rawPartIHNNMatrix py)).1
          (partIRationalCompute params (rawHNNPartISetupInput py).lengthValid
          (rawHNNPartISetupInput py).gap.value (rawPartIHNNMatrix py)).2 := by
      simp [rawPartIOutputXYZ, hAy]
      rfl
    rw [hpx, hpy]
    let Kx : Fin (rawHNNPhysicalLength py - 1) → Matrix (Fin 64) (Fin 64) GaussianRat :=
      fun e => rawPartIHNNMatrix px (Fin.cast (congrArg (· - 1) hlen.symm) e)
    have hcast_eq :
        (partIRationalNormalize (partIRationalCompute params (rawHNNPartISetupInput px).lengthValid
          (rawHNNPartISetupInput px).gap.value (rawPartIHNNMatrix px)).1
          (partIRationalCompute params (rawHNNPartISetupInput px).lengthValid
          (rawHNNPartISetupInput px).gap.value (rawPartIHNNMatrix px)).2).cast (congrArg nPath hlen) =
        partIRationalNormalize (partIRationalCompute params (rawHNNPartISetupInput py).lengthValid
          (rawHNNPartISetupInput py).gap.value Kx).1
          (partIRationalCompute params (rawHNNPartISetupInput py).lengthValid
          (rawHNNPartISetupInput py).gap.value Kx).2 :=
      cast_partIRationalNormalize_compute params hlen (rawHNNPartISetupInput px).lengthValid
        (rawHNNPartISetupInput py).lengthValid hgap_raw (rawPartIHNNMatrix px)
    rw [hcast_eq]
    have hsupp := partIRationalNormalize_fixedSupport params (rawHNNPartISetupInput py).lengthValid
      (rawHNNPartISetupInput py).gap.value Kx (rawPartIHNNMatrix py)
    obtain ⟨hJ, hF⟩ := hsupp
    cases h1 : partIRationalNormalize (partIRationalCompute params (rawHNNPartISetupInput py).lengthValid
      (rawHNNPartISetupInput py).gap.value Kx).1
      (partIRationalCompute params (rawHNNPartISetupInput py).lengthValid
      (rawHNNPartISetupInput py).gap.value Kx).2 with | mk s1 e1 f1 =>
    cases h2 : partIRationalNormalize (partIRationalCompute params (rawHNNPartISetupInput py).lengthValid
      (rawHNNPartISetupInput py).gap.value (rawPartIHNNMatrix py)).1
      (partIRationalCompute params (rawHNNPartISetupInput py).lengthValid
      (rawHNNPartISetupInput py).gap.value (rawPartIHNNMatrix py)).2 with | mk s2 e2 f2 =>
    have hs1 : s1 = 0 := by
      have := congrArg RationalXYZChain.scalar h1
      simpa [partIRationalNormalize, RationalXYZChain.scale, RationalXYZChain.scalarless] using this.symm
    have hs2 : s2 = 0 := by
      have := congrArg RationalXYZChain.scalar h2
      simpa [partIRationalNormalize, RationalXYZChain.scale, RationalXYZChain.scalarless] using this.symm
    rw [h1, h2] at hJ hF
    unfold RationalXYZChain.withoutLongitudinal
    congr 1
    · rw [hs1, hs2]
    · funext e a; exact hJ e a
    · funext i a
      by_cases ha : a = .Z
      · simp [ha]
      · simp only [ite_eq_right ha]
        exact hF i a (fun ⟨_, _, he⟩ => ha (congrArg Prod.snd he))

/-- Polynomial-time construction of the fixed-length source tape from `x : List Bool`. -/
theorem cslibVerifierCircuitInputFixedLen_polytime (V : UniformVerifierFamily) :
    ComputableInPolyTime (cslibVerifierCircuitInputFixedLen V) encBits encCircuitVerification := by
  have hl := ComputableInPolyTime.length_bits
  have hcore : ComputableInPolyTime (vCoreWidth V) encBits encUnary := V.computableInPolyTime_width.comp hl
  have ha : ComputableInPolyTime (vAncillas V) encBits encUnary := by
    unfold vAncillas; fun_prop
  have hw : ComputableInPolyTime (vWitnessWidth V) encBits encUnary :=
    V.computableInPolyTime_witnessLength.comp hl
  have hW : ComputableInPolyTime (vPaddedWidth V) encBits encUnary := by
    unfold vPaddedWidth; fun_prop
  have hfixed : ComputableInPolyTime (fun x : List Bool => fixedLenInputWriteCodes (vCoreWidth V x) x)
      encBits (encList encGateCode) := by
    let step (p : (List Bool × ℕ) × ℕ) : List GateCode :=
      if p.1.1.getD p.2 false then
        [(false, p.1.2, []), (false, p.2, [p.1.2]), (false, p.1.2, [])]
      else
        [(false, p.2, [p.1.2]), (false, p.1.2, []), (false, p.1.2, [])]
    have hstep : ComputableInPolyTime step
        (encPair (encPair encBits encUnary) encUnary) (encList encGateCode) := by
      let E := encPair (encPair encBits encUnary) encUnary
      have hxs : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ => p.1.1) E encBits :=
        (ComputableInPolyTime.fst _ _).fst'
      have hanc : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ => p.1.2) E encUnary :=
        (ComputableInPolyTime.fst _ _).snd'
      have hi : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ => p.2) E encUnary :=
        ComputableInPolyTime.snd _ _
      have hb : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ => p.1.1.getD p.2 false) E encBool :=
        (ComputableInPolyTime.bitsGetD false).comp (hxs.prod hi)
      have hgX : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ => (false, p.1.2, ([] : List ℕ)))
          E encGateCode :=
        (ComputableInPolyTime.const false).prod (hanc.prod (ComputableInPolyTime.const []))
      have hgC : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ => (false, p.2, [p.1.2]))
          E encGateCode :=
        (ComputableInPolyTime.const false).prod
          (hi.prod ((ComputableInPolyTime.cons encUnary).comp (hanc.prod (ComputableInPolyTime.const []))))
      have hlist (a b c : (List Bool × ℕ) × ℕ → GateCode)
          (ha' : ComputableInPolyTime a E encGateCode)
          (hb' : ComputableInPolyTime b E encGateCode)
          (hc' : ComputableInPolyTime c E encGateCode) :
          ComputableInPolyTime (fun p => [a p, b p, c p]) E (encList encGateCode) :=
        (ComputableInPolyTime.cons encGateCode).comp
          (ha'.prod ((ComputableInPolyTime.cons encGateCode).comp
            (hb'.prod ((ComputableInPolyTime.cons encGateCode).comp (hc'.prod (ComputableInPolyTime.const []))))))
      exact ComputableInPolyTime.ite' hb (hlist _ _ _ hgX hgC hgX) (hlist _ _ _ hgC hgX hgX)
    have hpar : ComputableInPolyTime (fun x : List Bool => (x, vCoreWidth V x)) encBits
        (encPair encBits encUnary) :=
      (ComputableInPolyTime.id' (encIn := encBits)).prod hcore
    exact ComputableInPolyTime.flatMapWith hstep hpar (ComputableInPolyTime.range.comp hl)
  have hcodes : ComputableInPolyTime (cslibVerifierCodesFixedLen V) encBits (encList encGateCode) := by
    have hMain := V.computableInPolyTime_gates.comp hl
    have hSwap1 := witnessSwapCodes_polytime hl ha hw
    unfold cslibVerifierCodesFixedLen swapWireCodes
    fun_prop
  let tape (x : List Bool) : List (Unit ⊕ (Unit ⊕ Option CircuitPairLetter)) :=
    List.replicate (V.width x.length + 2) (.inl ()) ++
    List.replicate (V.width x.length + 2 + V.witnessLength x.length) (.inr (.inl ())) ++
    (cslibVerifierCodesFixedLen V x).flatMap fun g =>
      (lowerCslibAddresses g).flatMap fun a =>
        ((circuitPairAddressWord a.1 a.2.1 a.2.2).map fun c => .inr (.inr (some c))) ++ [.inr (.inr none)]
  have hrow_poly : ComputableInPolyTime
      (fun a : ℕ × ℕ × CircuitAdjacentGate =>
        ((circuitPairAddressWord a.1 a.2.1 a.2.2).map fun c =>
          (Sum.inr (Sum.inr (some c)) : Unit ⊕ (Unit ⊕ Option CircuitPairLetter))) ++ [.inr (.inr none)])
      (encPair encUnary (encPair encUnary (encFinite _)))
      (encList (encFinite (Unit ⊕ (Unit ⊕ Option CircuitPairLetter)))) := by
    have hTag : ComputableInPolyTime (fun a : ℕ × ℕ × CircuitAdjacentGate => (Sum.inr a.2.2 : CircuitPairLetter))
        (encPair encUnary (encPair encUnary (encFinite _))) (encFinite CircuitPairLetter) :=
      (ComputableInPolyTime.of_finite Sum.inr).comp (by fun_prop)
    have hLetter : ComputableInPolyTime
        (fun c : CircuitPairLetter => (Sum.inr (Sum.inr (some c)) : Unit ⊕ (Unit ⊕ Option CircuitPairLetter)))
        (encFinite CircuitPairLetter) (encFinite _) := ComputableInPolyTime.of_finite _
    unfold circuitPairAddressWord
    fun_prop
  have hlow_poly : ComputableInPolyTime lowerCslibAddresses encGateCode
      (encList (encPair encUnary (encPair encUnary (encFinite _)))) := by
    let encA := encPair encUnary (encPair encUnary (encFinite CircuitAdjacentGate))
    have htmpl (g : GateCode) {a b c : GateCode → ℕ}
        (ha' : ComputableInPolyTime a encGateCode encUnary)
        (hb' : ComputableInPolyTime b encGateCode encUnary)
        (hc' : ComputableInPolyTime c encGateCode encUnary) :
        ComputableInPolyTime (fun x => instantiateCslibTemplate g (a x) (b x) (c x))
          encGateCode (encList encA) := by
      have h (j : Fin 3) : ComputableInPolyTime (fun x => cslibGateSlots (a x) (b x) (c x) j)
          encGateCode encUnary := by
        fin_cases j <;> first | exact ha' | exact hb' | exact hc'
      unfold instantiateCslibTemplate
      apply ComputableInPolyTime.mapConst
      intro k _
      exact (h k.left).prod ((h k.right).prod (ComputableInPolyTime.const k.gate))
    let t (g : GateCode) := g.2.1
    let cs (g : GateCode) := g.2.2
    let s (g : GateCode) := if t g = 0 then 1 else 0
    have ht : ComputableInPolyTime t encGateCode encUnary := by unfold t; fun_prop
    have hcs : ComputableInPolyTime cs encGateCode (encList encUnary) := by unfold cs; fun_prop
    have hs : ComputableInPolyTime s encGateCode encUnary := by unfold s; fun_prop
    have h0 : ComputableInPolyTime (fun g => (cs g).getD 0 0) encGateCode encUnary := by fun_prop
    have h1 : ComputableInPolyTime (fun g => (cs g).getD 1 0) encGateCode encUnary := by fun_prop
    have hh := htmpl (true, 0, []) ht hs (ComputableInPolyTime.const 0)
    have hn := htmpl (false, 0, []) ht hs (ComputableInPolyTime.const 0)
    have hx := htmpl (false, 1, [0]) h0 ht (ComputableInPolyTime.const 0)
    have hz := htmpl (false, 2, [0, 1]) h0 h1 ht
    change ComputableInPolyTime (fun g : GateCode =>
      if g.1 then instantiateCslibTemplate (true, 0, []) (t g) (s g) 0
      else if (cs g).length = 0 then instantiateCslibTemplate (false, 0, []) (t g) (s g) 0
      else if (cs g).length = 1 then instantiateCslibTemplate (false, 1, [0]) ((cs g).getD 0 0) (t g) 0
      else instantiateCslibTemplate (false, 2, [0, 1]) ((cs g).getD 0 0) ((cs g).getD 1 0) (t g))
      encGateCode (encList encA)
    fun_prop
  have hgate_rows : ComputableInPolyTime
      (fun g : GateCode =>
        (lowerCslibAddresses g).flatMap fun a =>
          ((circuitPairAddressWord a.1 a.2.1 a.2.2).map fun c =>
            (Sum.inr (Sum.inr (some c)) : Unit ⊕ (Unit ⊕ Option CircuitPairLetter))) ++ [.inr (.inr none)])
      encGateCode (encList (encFinite (Unit ⊕ (Unit ⊕ Option CircuitPairLetter)))) :=
    ComputableInPolyTime.flatMapWithInput hlow_poly
      (hrow_poly.comp (ComputableInPolyTime.snd encGateCode _))
  have hrows : ComputableInPolyTime
      (fun x : List Bool =>
        (cslibVerifierCodesFixedLen V x).flatMap fun g =>
          (lowerCslibAddresses g).flatMap fun a =>
            ((circuitPairAddressWord a.1 a.2.1 a.2.2).map fun c =>
              (Sum.inr (Sum.inr (some c)) : Unit ⊕ (Unit ⊕ Option CircuitPairLetter))) ++ [.inr (.inr none)])
      encBits (encList (encFinite (Unit ⊕ (Unit ⊕ Option CircuitPairLetter)))) :=
    ComputableInPolyTime.flatMapWithInput hcodes
      (hgate_rows.comp (ComputableInPolyTime.snd encBits encGateCode))
  have htape : ComputableInPolyTime tape encBits
      (encList (encFinite (Unit ⊕ (Unit ⊕ Option CircuitPairLetter)))) := by
    let encS := encFinite (Unit ⊕ (Unit ⊕ Option CircuitPairLetter))
    have h1 : ComputableInPolyTime
        (fun x : List Bool => List.replicate (V.width x.length + 2)
          (Sum.inl () : Unit ⊕ (Unit ⊕ Option CircuitPairLetter))) encBits (encList encS) :=
      ComputableInPolyTime.replicate ha (ComputableInPolyTime.const (encOut := encS) (.inl ()))
    have h2 : ComputableInPolyTime
        (fun x : List Bool => List.replicate (V.width x.length + 2 + V.witnessLength x.length)
          (Sum.inr (.inl ()) : Unit ⊕ (Unit ⊕ Option CircuitPairLetter))) encBits (encList encS) :=
      ComputableInPolyTime.replicate hW (ComputableInPolyTime.const (encOut := encS) (.inr (.inl ())))
    exact (ComputableInPolyTime.listAppend encS).comp
      (((ComputableInPolyTime.listAppend encS).comp (h1.prod h2)).prod hrows)
  refine htape.of_enc_eq fun x => congrArg (encList (encFinite _)) ?_
  have hW' : 2 ≤ vPaddedWidth V x := by dsimp [vPaddedWidth, vAncillas]; omega
  have hwf := cslibVerifierCodesFixedLen_wellFormed V x
  dsimp only [tape, Function.Embedding.coeFn_mk]
  rw [show rawHNNHardnessTape (cslibVerifierCircuitInputFixedLen V x) =
    (List.replicate (V.width x.length + 2) ()).map Sum.inl ++
      ((List.replicate (V.width x.length + 2 + V.witnessLength x.length) ()).map Sum.inl ++
        (circuitPairTape ((cslibVerifierCodesFixedLen V x).flatMap (lowerCslibGate hW'))).map Sum.inr).map Sum.inr
    from rfl]
  simp only [circuitPairTape, encodedRows, List.map_replicate, List.map_append, List.map_map,
    Function.comp_def, ← List.append_assoc]
  congr 1
  rw [List.flatMap_assoc, List.map_flatMap]
  apply List.flatMap_congr
  intro g hg
  rw [lowerCslibAddresses_exact hW' g (hwf g hg), List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro a _
  simp [cslibGateAddresses, circuitPairAddressWord_exact, List.map_map, Function.comp_def]

end QMA1D.Part2

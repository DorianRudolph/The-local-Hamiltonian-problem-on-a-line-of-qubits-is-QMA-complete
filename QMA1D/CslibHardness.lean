import QMA1D.CslibVerifierHandoff
import QMA1D.CslibOpenXYZ

/-! Polynomial-time construction of the original circuit tape from a Cslib verifier. -/

namespace QMA1D.PromiseStatement

open Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private abbrev Address := ℕ × ℕ × CircuitAdjacentGate
private abbrev TapeLetter := Unit ⊕ (Unit ⊕ Option CircuitPairLetter)

private noncomputable abbrev encAddress : Address ↪ List Bool :=
  encPair encUnary (encPair encUnary (encFinite _))

private theorem instantiateCslibTemplate_polytime {X : Type} {enc : X ↪ List Bool}
    (g : GateCode) {a b c : X → ℕ}
    (ha : ComputableInPolyTime a enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => instantiateCslibTemplate g (a x) (b x) (c x))
      enc (encList encAddress) := by
  have h (j : Fin 3) : ComputableInPolyTime (fun x => cslibGateSlots (a x) (b x) (c x) j)
      enc encUnary := by
    fin_cases j <;> first | exact ha | exact hb | exact hc
  unfold instantiateCslibTemplate
  apply ComputableInPolyTime.mapConst
  intro k _
  exact (h k.left).prod ((h k.right).prod (ComputableInPolyTime.const k.gate))

private theorem lowerCslibAddresses_polytime :
    ComputableInPolyTime lowerCslibAddresses encGateCode (encList encAddress) := by
  let t (g : GateCode) := g.2.1
  let cs (g : GateCode) := g.2.2
  let s (g : GateCode) := if t g = 0 then 1 else 0
  have ht : ComputableInPolyTime t encGateCode encUnary := by unfold t; fun_prop
  have hcs : ComputableInPolyTime cs encGateCode (encList encUnary) := by unfold cs; fun_prop
  have hs : ComputableInPolyTime s encGateCode encUnary := by unfold s; fun_prop
  have h0 : ComputableInPolyTime (fun g => (cs g).getD 0 0) encGateCode encUnary := by fun_prop
  have h1 : ComputableInPolyTime (fun g => (cs g).getD 1 0) encGateCode encUnary := by fun_prop
  have hh := instantiateCslibTemplate_polytime (true,0,[]) ht hs (ComputableInPolyTime.const 0)
  have hn := instantiateCslibTemplate_polytime (false,0,[]) ht hs (ComputableInPolyTime.const 0)
  have hx := instantiateCslibTemplate_polytime (false,1,[0]) h0 ht (ComputableInPolyTime.const 0)
  have hz := instantiateCslibTemplate_polytime (false,2,[0,1]) h0 h1 ht
  change ComputableInPolyTime (fun g : GateCode =>
    if g.1 then instantiateCslibTemplate (true,0,[]) (t g) (s g) 0
    else if (cs g).length = 0 then instantiateCslibTemplate (false,0,[]) (t g) (s g) 0
    else if (cs g).length = 1 then instantiateCslibTemplate (false,1,[0]) ((cs g).getD 0 0) (t g) 0
    else instantiateCslibTemplate (false,2,[0,1]) ((cs g).getD 0 0) ((cs g).getD 1 0) (t g))
    encGateCode (encList encAddress)
  fun_prop

private def emitAddressRow (a : Address) : List TapeLetter :=
  ((circuitPairAddressWord a.1 a.2.1 a.2.2).map (fun c => .inr (.inr (some c)))) ++ [.inr (.inr none)]

private theorem emitAddressRow_polytime :
    ComputableInPolyTime emitAddressRow encAddress (encList (encFinite TapeLetter)) := by
  have hTag : ComputableInPolyTime (fun a : Address => (Sum.inr a.2.2 : CircuitPairLetter))
      encAddress (encFinite CircuitPairLetter) := by
    exact (ComputableInPolyTime.of_finite Sum.inr).comp (by fun_prop)
  have hLetter : ComputableInPolyTime (fun c : CircuitPairLetter => (Sum.inr (Sum.inr (some c)) : TapeLetter))
      (encFinite CircuitPairLetter) (encFinite TapeLetter) := ComputableInPolyTime.of_finite _
  unfold emitAddressRow circuitPairAddressWord
  fun_prop

private theorem emitAddressRow_exact {w : ℕ} (a : CircuitPairInstruction w) :
    emitAddressRow (cslibGateAddresses a) =
      ((circuitPairWord a).map some ++ [none]).map (fun x => (Sum.inr (Sum.inr x) : TapeLetter)) := by
  simp [emitAddressRow,cslibGateAddresses,circuitPairAddressWord_exact,List.map_map,Function.comp_def]

private def emitGateRows (g : GateCode) : List TapeLetter :=
  (lowerCslibAddresses g).flatMap emitAddressRow

private theorem emitGateRows_polytime :
    ComputableInPolyTime emitGateRows encGateCode (encList (encFinite TapeLetter)) := by
  unfold emitGateRows
  exact ComputableInPolyTime.flatMapWithInput lowerCslibAddresses_polytime
    (emitAddressRow_polytime.comp (ComputableInPolyTime.snd _ _))

private def cslibVerifierTape (V : UniformVerifierFamily) (x : List Bool) : List TapeLetter :=
  List.replicate (V.width x.length+2) (.inl ()) ++
  List.replicate (V.width x.length+2+V.witnessLength x.length) (.inr (.inl ())) ++
  (cslibVerifierCodes V x).flatMap emitGateRows

private theorem cslibVerifierTape_exact (V : UniformVerifierFamily) (x : List Bool) :
    cslibVerifierTape V x = rawHNNHardnessTape (cslibVerifierCircuitInput V x) := by
  have hW : 2≤V.width x.length+2+V.witnessLength x.length := by omega
  have hw := cslibVerifierCodes_wellFormed V x
  unfold cslibVerifierTape
  rw [show rawHNNHardnessTape (cslibVerifierCircuitInput V x) =
    (List.replicate (V.width x.length+2) ()).map Sum.inl ++
      ((List.replicate (V.width x.length+2+V.witnessLength x.length) ()).map Sum.inl ++
        (circuitPairTape ((cslibVerifierCodes V x).flatMap (lowerCslibGate hW))).map Sum.inr).map Sum.inr
    from rfl]
  simp only [circuitPairTape,encodedRows,List.map_replicate,List.map_append,List.map_map,
    Function.comp_def,← List.append_assoc]
  congr 1
  rw [List.flatMap_assoc,List.map_flatMap]
  apply List.flatMap_congr
  intro g hg
  rw [emitGateRows,lowerCslibAddresses_exact hW g (hw g hg),List.flatMap_map,List.map_flatMap]
  exact List.flatMap_congr (fun a _ => emitAddressRow_exact a)

/-- The machine emits the framed source tape, including both unary
register sizes and every addressed gate, from the original input bits. -/
theorem cslibVerifierCircuitInput_polytime (V : UniformVerifierFamily) :
    ComputableInPolyTime (cslibVerifierCircuitInput V) encBits encCircuitVerification := by
  have hl := ComputableInPolyTime.length_bits
  have hw := V.computableInPolyTime_width.comp hl
  have hv := V.computableInPolyTime_witnessLength.comp hl
  have hg := cslibVerifierCodes_polytime V
  have hrows : ComputableInPolyTime (fun x => (cslibVerifierCodes V x).flatMap emitGateRows)
      encBits (encList (encFinite TapeLetter)) :=
    ComputableInPolyTime.flatMapWithInput hg
      (emitGateRows_polytime.comp (ComputableInPolyTime.snd _ _))
  have ht : ComputableInPolyTime (cslibVerifierTape V) encBits (encList (encFinite TapeLetter)) := by
    unfold cslibVerifierTape
    fun_prop
  apply ht.of_enc_eq
  intro x
  exact congrArg (encList (encFinite TapeLetter)) (cslibVerifierTape_exact V x).symm

/-- Every Cslib Frontier PromiseQMA problem at the stated gap reduces to the exact
binary encoding of the open-chain XYZ promise problem. -/
theorem cslibOpenXYZ_hard {α : Type} (enc : α ↪ List Bool)
    (P : Cslib.Complexity.PromiseProblem α)
    (hp : P ∈ PromiseQMA (fun _ => 2/3) (fun _ => 1/3) enc) :
    Cslib.Complexity.PromiseProblem.PolyTimeReducible enc encOpenXYZBits P cslibOpenXYZ := by
  obtain ⟨V,hV⟩ := hp
  have hbits : ComputableInPolyTime enc enc encBits := ComputableInPolyTime.of_eq fun _ => rfl
  have hsrc : Cslib.Complexity.PromiseProblem.PolyTimeReducible enc encCircuitVerification
      P cslibCircuitVerification := by
    refine ⟨cslibVerifierCircuitInput V ∘ enc,(cslibVerifierCircuitInput_polytime V).comp hbits,?_,?_⟩
    · intro a ha
      exact (cslibVerifierCircuitInput_promises V (enc a)).1 ((hV a).1 ha)
    · intro a ha
      exact (cslibVerifierCircuitInput_promises V (enc a)).2 ((hV a).2 ha)
  exact hsrc.trans cslibCircuitVerification_reduces_openXYZ

theorem openXYZ_complete_iff_mem :
    OpenXYZIsPromiseQMAComplete ↔ cslibOpenXYZ ∈ PromiseQMA (fun _ => 2/3) (fun _ => 1/3) encOpenXYZBits :=
  ⟨And.left,fun h => ⟨h,cslibOpenXYZ_hard⟩⟩

end QMA1D.PromiseStatement

import CslibFrontier.Computability.Circuit.Quantum.Input
import QMA1D.HNNWireVerifier

/-! The HNN clean-ancilla promise is the range of CSLib's witness embedding. -/

namespace QMA1D

open Cslib.Quantum

def cleanWitnessWires (ancillas witness : ℕ) : Fin witness ↪ Fin (ancillas+witness) :=
  blockEmb ancillas le_rfl

private theorem not_witness_iff {a w : ℕ} (i : Fin (a+w)) :
    (∀ j, cleanWitnessWires a w j≠i) ↔ i.val < a := by
  constructor
  · intro hn
    by_contra! h
    refine hn ⟨i.val-a,by have := i.isLt; omega⟩ (Fin.ext ?_)
    change i.val-a+a=i.val
    omega
  · intro hi j hj
    have H := congrArg Fin.val hj
    change j.val+a=i.val at H
    omega

private theorem hnnWireClean_iff {a w : ℕ} (x : Fin (a+w) → Bool) :
    hnnWireClean a x = true ↔ AgreeOff (cleanWitnessWires a w) x (fun _ => false) := by
  unfold hnnWireClean AgreeOff
  rw [List.all_eq_true]
  constructor
  · intro h q hq
    have hi : q.val<a := (not_witness_iff q).mp hq
    have H := h q.val (List.mem_range.mpr hi)
    have hget : (List.ofFn x)[q.val]? = some (x q) := by
      rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using q.isLt),List.getElem_ofFn]
    rw [hget] at H
    cases hx : x q
    · rfl
    · simp [hx] at H
  · intro h q hq
    have hi := List.mem_range.mp hq
    have hlt : q<a+w := by omega
    let j : Fin (a+w) := ⟨q,hlt⟩
    have H := h j ((not_witness_iff j).mpr hi)
    change x j=false at H
    have hget : (List.ofFn x)[q]? = some (x j) := by
      rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hlt),List.getElem_ofFn]
    simp [hget,H]

/-- Every embedded witness satisfies the HNN clean-register constraint. -/
theorem hnnClean_embedState (a w : ℕ) (ψ : Qubits w) :
    clockDataMask (hnnWireClean a) (embedState (cleanWitnessWires a w) (fun _ => false) ψ) =
      embedState (cleanWitnessWires a w) (fun _ => false) ψ := by
  ext x
  rw [clockDataMask_apply]
  by_cases h : hnnWireClean a x = true
  · simp [h]
  · have hh := mt (hnnWireClean_iff x).mpr h
    change (if hnnWireClean a x then _ else 0) = (embedState (cleanWitnessWires a w) (fun _ => false) ψ).ofLp x
    rw [embedState_apply]
    simp only [h,hh,Bool.false_eq_true,ite_false]

/-- Every HNN witness satisfying the clean constraint comes from the same
CSLib embedding, with its norm preserved. -/
theorem exists_hnnClean_embedState {a w : ℕ} (v : Qubits (a+w))
    (hv : clockDataMask (hnnWireClean a) v=v) :
    ∃ ψ : Qubits w, ‖ψ‖=‖v‖ ∧
      embedState (cleanWitnessWires a w) (fun _ => false) ψ=v := by
  let e := cleanWitnessWires a w
  let ψ : Qubits w := WithLp.toLp 2 fun z => v.ofLp (glue e z (fun _ => false))
  have he : embedState e (fun _ => false) ψ=v := by
    ext x
    change (embedState e (fun _ => false) ψ).ofLp x=v.ofLp x
    rw [embedState_apply]
    by_cases h : AgreeOff e x (fun _ => false)
    · rw [ite_eq_left h]
      change v.ofLp (glue e (x ∘ e) (fun _ => false))=v.ofLp x
      rw [glue_comp_of_agreeOff h]
    · have hFalse : ¬ hnnWireClean a x = true := mt (hnnWireClean_iff x).mp h
      have hh := congrArg (fun y : Qubits (a+w) => y x) hv
      rw [clockDataMask_apply] at hh
      simpa only [h,hFalse,Bool.false_eq_true,ite_false] using hh
  exact ⟨ψ,((embedState e (fun _ => false)).norm_map ψ).symm.trans (congrArg norm he),he⟩

end QMA1D

import CslibFrontier.Computability.Circuit.Quantum.Output
import QMA1D.CslibCleanWitness

/-! Move the clean HNN witness block to the register expected by a CSLib
verifier and write its classical input into the preceding qubits. -/

namespace QMA1D

open Cslib.Quantum Cslib.Quantum.GateCode

def witnessSwapCodes (start source count : ℕ) : List GateCode :=
  (List.range count).flatMap fun i => swapWireCodes (start+i) (source+i)

private theorem witnessSwapCodes_succ (start source count : ℕ) :
    witnessSwapCodes start source (count+1) =
      witnessSwapCodes start source count ++ swapWireCodes (start+count) (source+count) := by
  simp [witnessSwapCodes,List.range_succ]

theorem witnessSwapCodes_classical {start source count width : ℕ} (hd : start+count≤source)
    (hw : source+count≤width) : IsClassical width (witnessSwapCodes start source count) := by
  intro g hg
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp hg
  have := List.mem_range.mp hi
  exact isClassical_swapWireCodes (by omega) (by omega) (by omega) g h

private theorem readBit_swap_right {l r w : ℕ} (hne : l≠r) (hl : l<w) (hr : r<w)
    (x : Fin w → Bool) : readBit (classicalRun (swapWireCodes l r) x) r = readBit x l := by
  simp [swapWireCodes,readBit_classicalStep,hl,hr,hne.symm]
  cases readBit x l <;> cases readBit x r <;> rfl

theorem readBit_witnessSwapCodes {start source count width : ℕ} (hd : start+count≤source)
    (hw : source+count≤width) (x : Fin width → Bool) (q : ℕ) :
    readBit (classicalRun (witnessSwapCodes start source count) x) q =
      if start≤q ∧ q<start+count then readBit x (source+(q-start))
      else if source≤q ∧ q<source+count then readBit x (start+(q-source)) else readBit x q := by
  induction count generalizing q with
  | zero => simp [witnessSwapCodes,show ¬(start≤q ∧ q<start) by omega,
      show ¬(source≤q ∧ q<source) by omega]
  | succ i ih =>
    rw [witnessSwapCodes_succ,classicalRun_append]
    by_cases hL : q=start+i
    · subst q
      rw [readBit_classicalRun_swapWireCodes (by omega) (by omega) (by omega),ih (by omega) (by omega) (source+i)]
      simp only [show ¬(start≤source+i ∧ source+i<start+i) by omega,ite_false,
        show ¬(source≤source+i ∧ source+i<source+i) by omega,
        show start≤start+i ∧ start+i<start+(i+1) by omega,true_and,ite_true,Nat.add_sub_cancel_left]
    · by_cases hR : q=source+i
      · subst q
        rw [readBit_swap_right (by omega) (by omega) (by omega),ih (by omega) (by omega) (start+i)]
        simp only [show ¬(start≤start+i ∧ start+i<start+i) by omega,ite_false,
          show ¬(source≤start+i ∧ start+i<source+i) by omega,
          show ¬(start≤source+i ∧ source+i<start+(i+1)) by omega,
          show source≤source+i ∧ source+i<source+(i+1) by omega,true_and,ite_true,Nat.add_sub_cancel_left]
      · rw [readBit_classicalRun_swapWireCodes_of_ne hL hR,ih (by omega) (by omega) q]
        simp only [show (start≤q ∧ q<start+(i+1)) ↔ start≤q ∧ q<start+i by omega,
          show (source≤q ∧ q<source+(i+1)) ↔ source≤q ∧ q<source+i by omega]

/-- The suffix witness is moved into the verifier's chosen block, and all
wires outside the new witness block are still zero. -/
theorem moveCleanWitness_exact {a w start : ℕ} (h : start+w≤a) (ψ : Qubits w) :
    Circuit.eval (Circuit.ofCodes (a+w) (witnessSwapCodes start a w))
      (embedState (cleanWitnessWires a w) (fun _ => false) ψ) =
    embedState (blockEmb start (h.trans (Nat.le_add_right a w))) (fun _ => false) ψ := by
  apply Circuit.eval_ofCodes_embedState (witnessSwapCodes_classical h le_rfl)
  intro z
  funext q
  have he := readBit_witnessSwapCodes h (width := a+w) le_rfl
    (glue (cleanWitnessWires a w) z (fun _ => false)) q.val
  rw [readBit_fin] at he
  rw [glue_blockEmb_apply]
  by_cases hD : start≤q.val ∧ q.val<start+w
  · rw [dite_eq_left hD]
    have hk : a+(q.val-start)<a+w := by omega
    rw [ite_eq_left hD,readBit_of_lt _ hk] at he
    rw [cleanWitnessWires,glue_blockEmb_apply] at he
    have hu : a≤a+(q.val-start) ∧ a+(q.val-start)<a+w := by omega
    rw [dite_eq_left hu] at he
    exact he.trans (congrArg z (Fin.ext (by simp)))
  · rw [dite_eq_right hD]
    by_cases hA : a≤q.val ∧ q.val<a+w
    · have hk : start+(q.val-a)<a+w := by omega
      rw [ite_eq_right hD,ite_eq_left hA,readBit_of_lt _ hk,cleanWitnessWires,glue_blockEmb_apply] at he
      simp only [dite_eq_right (show ¬(a≤start+(q.val-a) ∧ start+(q.val-a)<a+w) by omega)] at he
      exact he
    · rw [ite_eq_right hD,ite_eq_right hA,readBit_fin,cleanWitnessWires,glue_blockEmb_apply,dite_eq_right hA] at he
      exact he

/-- Write the classical input into the initially zero prefix of the verifier. -/
def verifierInputWriteCodes (xs : List Bool) : List GateCode :=
  flipCodes ((List.range xs.length).filter fun i => xs.getD i false)

theorem verifierInputWriteCodes_classical {N : ℕ} (x : List Bool) (hx : x.length≤N) :
    IsClassical N (verifierInputWriteCodes x) :=
  isClassical_flipCodes fun _ hi => (List.mem_range.mp (List.mem_filter.mp hi).1).trans_le hx

private theorem inputWriteCodes_run {N : ℕ} (x : List Bool) (hx : x.length≤N) :
    classicalRun (verifierInputWriteCodes x) (fun _ => false : Fin N → Bool) = inputState N x := by
  let S := (List.range x.length).filter (fun i => x.getD i false)
  have hS (i : ℕ) (hi : i∈S) : i<N := (List.mem_range.mp (List.mem_filter.mp hi).1).trans_le hx
  have hd : S.Nodup := (List.nodup_range).filter _
  funext i
  have h := readBit_classicalRun_flipCodes hd hS (fun _ => false) i.val
  rw [readBit_fin,readBit_fin,Bool.false_xor] at h
  change classicalRun (verifierInputWriteCodes x) (fun _ => false) i = _ at h
  rw [h,← readBit_fin (inputState N x) i,readBit_inputState hx]
  by_cases hi : i.val<x.length
  · simp [S,hi]
  · have hget : x.getD i.val false=false := by simp [List.getD_eq_getElem?_getD,getElem?_neg x i.val hi]
    simp [S,hi]

/-- Prepare the register on which the original verifier acts, starting from
the witness and zero ancillas of the Part I circuit input. -/
theorem prepareCslibVerifierInput_exact {a w : ℕ} (x : List Bool) (h : x.length+w≤a) (ψ : Qubits w) :
    Circuit.eval (Circuit.ofCodes (a+w)
      (witnessSwapCodes x.length a w ++ verifierInputWriteCodes x))
      (embedState (cleanWitnessWires a w) (fun _ => false) ψ) =
    embedState (blockEmb x.length (h.trans (Nat.le_add_right a w))) (inputState (a+w) x) ψ := by
  rw [Circuit.ofCodes_append,Circuit.eval_append,moveCleanWitness_exact h]
  let e := blockEmb x.length (h.trans (Nat.le_add_right a w))
  have hx : x.length≤a+w := by omega
  apply Circuit.eval_ofCodes_embedState (verifierInputWriteCodes_classical x hx) e e _ _
  intro z
  have ht (g : GateCode) (hg : g∈verifierInputWriteCodes x) (i : Fin w) : (e i : ℕ)≠g.2.1 := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
    have hj' := List.mem_range.mp (List.mem_filter.mp hj).1
    change i.val+x.length≠j
    omega
  have hc (g : GateCode) (hg : g∈verifierInputWriteCodes x) (i : Fin w) : (e i : ℕ)∉g.2.2 := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
    exact List.not_mem_nil
  rw [classicalRun_glue e ht hc,inputWriteCodes_run x hx]

end QMA1D

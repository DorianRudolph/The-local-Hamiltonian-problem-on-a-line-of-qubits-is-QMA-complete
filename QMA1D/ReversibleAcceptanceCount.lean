import QMA1D.ReversibleThresholdCount

/-! Polynomial-size reversible comparison of an acceptance count with its threshold. -/

namespace QMA1D

def compileAcceptanceCount (bits : List ℕ) (threshold w : ℕ) : ReversibleFormulaProgram :=
  if threshold=0 then ⟨[.flip w],w,w+1⟩
  else if bits.length<threshold then ⟨[],w,w+1⟩
  else
    let rows := compileThresholdCount w bits (List.replicate threshold (w+1)) (w+2)
    ⟨.flip w::rows.gates,rows.outputs.getLastD w,rows.next⟩

theorem compileAcceptanceCount_size (bits : List ℕ) (threshold w : ℕ) :
    let R := compileAcceptanceCount bits threshold w
    R.next≤w+2+5*(bits.length*bits.length) ∧ R.gates.length≤1+15*(bits.length*bits.length) := by
  unfold compileAcceptanceCount
  split_ifs with h₀ ht
  · refine ⟨(Nat.le_succ _).trans (Nat.le_add_right ..),?_⟩
    simp
  · refine ⟨(Nat.le_succ _).trans (Nat.le_add_right ..),?_⟩
    simp
  · obtain ⟨hN,hG,_⟩ := compileThresholdCount_size w bits (List.replicate threshold (w+1)) (w+2)
    rw [List.length_replicate] at hN hG
    refine ⟨hN.trans_le ?_,(Nat.add_le_add_right hG 1).trans ?_⟩
    · exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_of_not_gt ht))) _
    · rw [Nat.add_comm (15*(bits.length*threshold)) 1]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_of_not_gt ht))) _

private theorem thresholdCounterValues_zero (n k : ℕ) (h : 0<k) :
    thresholdCounterValues 0 k n=List.replicate n false := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp only [thresholdCounterValues,List.replicate_succ,ih (k+1) (by omega),decide_eq_false (not_le.mpr h)]

private theorem thresholdCounterValues_last (count start n : ℕ) (fallback : Bool) :
    (thresholdCounterValues count start (n+1)).getLastD fallback=decide (start+n≤count) := by
  induction n generalizing start fallback with
  | zero => simp [thresholdCounterValues]
  | succ n ih =>
    change (decide (start≤count)::thresholdCounterValues count (start+1) (n+1)).getLastD fallback=_
    rw [List.getLastD_cons,ih,show start+1+n=start+(n+1) by omega]

private theorem getLastD_nonempty {α : Type*} (l : List α) (a : α) (h : l≠[]) :
    l.getLastD a=l.getLast h := by
  rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast h,Option.getD_some]

private theorem boolWord_count_le (bits : List ℕ) (x : ℕ → Bool) : ((bits.map x).map Bool.toNat).sum≤bits.length := by
  induction bits with
  | nil => simp
  | cons i bits ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    have hI : (x i).toNat≤1 := by cases x i <;> decide
    omega

theorem compileAcceptanceCount_exact (bits : List ℕ) (threshold w : ℕ) (hb : ∀ i∈bits, i<w) :
    let R := compileAcceptanceCount bits threshold w
    R.result<R.next ∧ (∀ g∈R.gates, g.valid R.next) ∧
    ∀ x : ℕ → Bool, (∀ i≥w, x i=false) →
      let y := reversibleBitCircuitRun R.gates x
      y R.result=decide (threshold≤((bits.map x).map Bool.toNat).sum) := by
  unfold compileAcceptanceCount
  split_ifs with h₀ ht
  · subst threshold
    refine ⟨Nat.lt_succ_self w,by simp [ReversibleBitGate.valid],?_⟩
    intro x hx
    simp [reversibleBitCircuitRun,ReversibleBitGate.run,hx w le_rfl]
  · refine ⟨Nat.lt_succ_self w,by simp,?_⟩
    intro x hx
    have hBound := boolWord_count_le bits x
    simp only [reversibleBitCircuitRun,List.foldl_nil,hx w le_rfl]
    exact (decide_eq_false (not_le.mpr (hBound.trans_lt ht))).symm
  · let row := List.replicate threshold (w+1)
    let R := compileThresholdCount w bits row (w+2)
    obtain ⟨hW,hO,hG,hV⟩ := compileThresholdCount_spec w bits row (w+2) (by omega)
      (fun i hi => (hb i hi).trans (by omega)) (fun i hi => by rw [List.eq_of_mem_replicate hi]; omega)
    have hN : R.outputs.length=threshold := by
      have h := (compileThresholdCount_size w bits row (w+2)).2.2
      simpa only [R,row,List.length_replicate] using h
    have hNE : R.outputs≠[] := by intro h; rw [h,List.length_nil] at hN; omega
    have hMember : R.outputs.getLastD w∈R.outputs := by
      rw [getLastD_nonempty _ _ hNE]
      exact List.getLast_mem hNE
    refine ⟨hO _ hMember,?_,?_⟩
    · intro g hg
      rcases List.mem_cons.mp hg with rfl|hg
      · exact (by omega : w<w+2).trans_le hW
      · exact hG g hg
    · intro x hx
      let X := Function.update x w true
      let Y := reversibleBitCircuitRun R.gates X
      have hZero (i : ℕ) (hi : w+2 ≤ i) : X i=false := by
        change Function.update x w true i=false
        rw [Function.update_of_ne (by omega)]
        exact hx i (by omega)
      have hRow : row.map X=thresholdCounterValues 0 1 row.length := by
        simp only [row,List.map_replicate,List.length_replicate,thresholdCounterValues_zero _ _ (by decide : 0<1)]
        rw [show X (w+1)=false from (Function.update_of_ne (by omega) _ _).trans (hx _ (by omega))]
      obtain ⟨hY,_,_⟩ := hV X (Function.update_self ..) hZero 0 hRow
      have he : reversibleBitCircuitRun (ReversibleBitGate.flip w::R.gates) x=Y := by
        simp only [reversibleBitCircuitRun,List.foldl_cons,ReversibleBitGate.run,hx w le_rfl,Bool.not_false,X,Y]
      have hMap : bits.map X=bits.map x := List.map_congr_left (fun i hi => Function.update_of_ne ((hb i hi).ne) _ _)
      change reversibleBitCircuitRun (ReversibleBitGate.flip w::R.gates) x (R.outputs.getLastD w)=_
      rw [he]
      have hLast : (R.outputs.map Y).getLastD false=Y (R.outputs.getLastD w) := by
        have hm : R.outputs.map Y≠[] := by intro hh; exact hNE (List.map_eq_nil_iff.mp hh)
        rw [getLastD_nonempty _ _ hm,getLastD_nonempty _ _ hNE,List.getLast_map]
      change R.outputs.map Y=thresholdCounterValues (0+((bits.map X).map Bool.toNat).sum) 1 row.length at hY
      rw [← hLast,hY,hMap,zero_add,show row.length=threshold from List.length_replicate]
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₀
      simpa only [Nat.succ_eq_add_one,Nat.add_comm 1 k] using
        thresholdCounterValues_last ((bits.map x).map Bool.toNat).sum 1 k false

end QMA1D

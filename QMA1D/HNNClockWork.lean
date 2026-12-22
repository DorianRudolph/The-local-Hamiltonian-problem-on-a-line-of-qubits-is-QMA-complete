import QMA1D.HNNFiniteClockProgram

/-! Count the local checks performed by the executable clock scan. -/

namespace QMA1D

private theorem hnnForwardOptions_length (w L : ℕ) (c : ℕ → HNNLabel) :
    (hnnForwardOptions w L c).length≤(L-1)*HNNRule.all.length := by
  unfold hnnForwardOptions
  refine List.length_filter_le .. |>.trans_eq ?_
  simp only [List.length_flatMap,List.length_map]
  have h (xs : List ℕ) : (xs.map (fun _ => HNNRule.all.length)).sum=xs.length*HNNRule.all.length := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.add_mul,one_mul]; omega
  rw [h,List.length_range]

def hnnFiniteClockStepWork (w L : ℕ) (c : ℕ → HNNLabel) : ℕ :=
  (L-1)*HNNRule.all.length + (hnnForwardOptions w L c).length*(L+1)+L

/-- The scan counts each forward rule test, each local legality test of a proposed successor,
and each written label of the selected successor. -/
def hnnFiniteClockTraceWork (w : ℕ) {L : ℕ} : ℕ → Vector HNNLabel L → ℕ
  | 0, _ => 0
  | k+1, word =>
    let x := hnnFiniteClockStepWork w L (hnnClockWordRead word)
    match hnnFiniteClockStep w word with
    | none => x
    | some (_,next) => x+hnnFiniteClockTraceWork w k next

theorem hnnFiniteClockTraceWork_bound (w : ℕ) {L : ℕ} (k : ℕ) (word : Vector HNNLabel L) :
    hnnFiniteClockTraceWork w k word≤k*(HNNRule.all.length+1)*(L+2)^2 := by
  let r := HNNRule.all.length
  have hStep (c : ℕ → HNNLabel) : hnnFiniteClockStepWork w L c≤(r+1)*(L+2)^2 := by
    unfold hnnFiniteClockStepWork
    have h := Nat.mul_le_mul_right (L+1) (hnnForwardOptions_length w L c)
    change (hnnForwardOptions w L c).length*(L+1)≤(L-1)*r*(L+1) at h
    change (L-1)*r+(hnnForwardOptions w L c).length*(L+1)+L≤_
    calc
      _ ≤ L*r+L*r*(L+1)+L := by
        have ha := Nat.mul_le_mul_right r (Nat.sub_le L 1)
        have hb := Nat.mul_le_mul_right (L+1) ha
        omega
      _ ≤ (r+1)*(L+2)^2 := by
        have h₀ : L*r+L*r*(L+1)+L = (r*L)*(L+2)+L := by ring
        rw [h₀]
        calc
          _ ≤ (r*(L+2))*(L+2)+(L+2)^2 := by
            exact Nat.add_le_add (by gcongr <;> omega) (by nlinarith)
          _ = _ := by ring
  induction k generalizing word with
  | zero => simp [hnnFiniteClockTraceWork]
  | succ k ih =>
    rw [hnnFiniteClockTraceWork]
    have h := hStep (hnnClockWordRead word)
    change (hnnFiniteClockStepWork w L (hnnClockWordRead word))≤(HNNRule.all.length+1)*(L+2)^2 at h
    have hBudget : (k+1)*(HNNRule.all.length+1)*(L+2)^2=
        (HNNRule.all.length+1)*(L+2)^2+k*(HNNRule.all.length+1)*(L+2)^2 := by
      ring
    rw [hBudget]
    split
    · exact h.trans (Nat.le_add_right _ _)
    · rename_i p next he
      exact Nat.add_le_add h (ih next)

theorem hnnCompiledClockTraceWork_bound (w r : ℕ) :
    let L := 2*w*r
    hnnFiniteClockTraceWork w (hnnClockScanLimit L) (hnnClockWordEncode L (hnnInitialConfiguration w))≤
      (hnnClockScanLimit L)*(HNNRule.all.length+1)*(L+2)^2 := by
  intro L
  exact hnnFiniteClockTraceWork_bound w _ _

end QMA1D

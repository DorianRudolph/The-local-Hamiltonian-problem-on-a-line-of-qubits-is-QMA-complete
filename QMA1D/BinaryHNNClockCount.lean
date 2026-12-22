import QMA1D.HNNClockWork

/-! Compute the history length while counting local work and retaining one clock word. -/

namespace QMA1D

def hnnFiniteClockCountWithWork (w : ℕ) {L : ℕ} : ℕ → Vector HNNLabel L → ℕ × ℕ
  | 0, _ => (0,0)
  | k+1, word =>
    let c := hnnClockWordRead word
    let x := hnnFiniteClockStepWork w L c
    match hnnFiniteClockStep w word with
    | none => (0,x)
    | some (_,next) =>
      let r := hnnFiniteClockCountWithWork w k next
      (r.1+1,x+r.2)

theorem hnnFiniteClockCountWithWork_exact (w : ℕ) {L : ℕ} (k : ℕ) (word : Vector HNNLabel L) :
    hnnFiniteClockCountWithWork w k word=((hnnFiniteClockTrace w k word).length,hnnFiniteClockTraceWork w k word) := by
  induction k generalizing word with
  | zero => rfl
  | succ k ih =>
    simp only [hnnFiniteClockCountWithWork,hnnFiniteClockTrace,hnnFiniteClockTraceWork]
    split
    · rename_i h
      simp only [h,List.length_nil]
    · rename_i a next h
      simp only [h,ih,List.length_cons]

def hnnCompiledClockCountWithWork (w r : ℕ) : ℕ × ℕ :=
  let L := 2*w*r
  let R := hnnFiniteClockCountWithWork w (hnnClockScanLimit L) (hnnClockWordEncode L (hnnInitialConfiguration w))
  (R.1+1,(R.2+L+2)*(L+2)^2+hnnClockScanLimit L+1)

def hnnCompiledClockCountBudget (L : ℕ) : ℕ :=
  (hnnClockScanLimit L*(HNNRule.all.length+1)*(L+2)^2+L+2)*(L+2)^2+hnnClockScanLimit L+1

theorem hnnCompiledClockCountWithWork_spec (w r : ℕ) :
    let R := hnnCompiledClockCountWithWork w r
    R.1=(hnnCompiledClockTrace w r).length+1 ∧ R.1≤hnnClockScanLimit (2*w*r)+1 ∧ R.2≤hnnCompiledClockCountBudget (2*w*r) := by
  let L := 2*w*r
  let u := hnnClockWordEncode L (hnnInitialConfiguration w)
  let k := hnnClockScanLimit L
  have h := hnnFiniteClockCountWithWork_exact w k u
  have hC := hnnCompiledClockTraceWork_bound w r
  change hnnFiniteClockTraceWork w k u≤_ at hC
  simp only [hnnCompiledClockCountWithWork,hnnCompiledClockTrace,hnnCompiledClockCountBudget]
  change (hnnFiniteClockCountWithWork w k u).1+1=(hnnFiniteClockTrace w k u).length+1 ∧
    (hnnFiniteClockCountWithWork w k u).1+1≤k+1 ∧
    ((hnnFiniteClockCountWithWork w k u).2+L+2)*(L+2)^2+k+1≤_
  rw [h]
  exact ⟨rfl,Nat.succ_le_succ (hnnCompiledClockTrace_length_le w r),Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.add_le_add_right hC _) _)) _) _⟩

end QMA1D

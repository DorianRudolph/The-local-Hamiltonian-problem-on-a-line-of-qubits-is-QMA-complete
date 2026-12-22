import QMA1D.ReversibleAcceptanceCount

/-! Address schedule for the reversible acceptance counter. -/

namespace QMA1D

def thresholdCellGates (bit lo hi base : ℕ) : List ReversibleBitGate :=
  [.copy hi base,.copy bit (base+1),.copy lo (base+2),.andInto (base+1) (base+2) (base+3),
    .copy base (base+4),.copy (base+3) (base+4),.andInto base (base+3) (base+4)]

theorem thresholdCellGates_exact (bit lo hi base : ℕ) :
    (thresholdRowFormula bit lo hi).compileReversible base=
      ⟨thresholdCellGates bit lo hi base,base+4,base+5⟩ := rfl

private def scheduleThresholdRow (bit one : ℕ) (old : ℕ → ℕ) (n base : ℕ) : List ReversibleBitGate :=
  (List.range n).flatMap (fun j => thresholdCellGates bit (if j=0 then one else old (j-1)) (old j) (base+5*j))

theorem compileThresholdRow_schedule (bit one : ℕ) (old : ℕ → ℕ) (n base : ℕ) :
    compileThresholdRow bit one ((List.range n).map old) base=
      ⟨scheduleThresholdRow bit one old n base,
        (List.range n).map (fun i => base+5*i+4),base+5*n⟩ := by
  induction n generalizing one old base with
  | zero => simp [compileThresholdRow,scheduleThresholdRow]
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map]
    simp only [compileThresholdRow,thresholdCellGates_exact]
    rw [ih (old 0) (old ∘ Nat.succ) (base+5)]
    unfold scheduleThresholdRow
    simp only [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,List.map_cons,List.map_map,Function.comp_def,
      Nat.mul_zero,Nat.add_zero,ite_true,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,Nat.mul_succ]
    have h (x : ℕ) : base+5+5*x=base+(5*x+5) := by omega
    have hj (j : ℕ) : (if j=0 then old 0 else old (j-1).succ)=old j := by
      cases j <;> simp
    simp only [hj,h,Nat.add_assoc]

/-- At each step the old threshold cells are contiguous blocks of five
registers. Row zero reads the common false wire. -/
def counterOldSlot (w cutoff i j : ℕ) : ℕ :=
  if i=0 then w+1 else w+2+5*((i-1)*cutoff+j)+4

def counterCellBase (w cutoff i j : ℕ) : ℕ :=
  w+2+5*(i*cutoff+j)

def counterScheduledRow (w cutoff i bit : ℕ) : List ReversibleBitGate :=
  scheduleThresholdRow bit w (counterOldSlot w cutoff i) cutoff (counterCellBase w cutoff i 0)

theorem counterScheduledRow_eq (w t i bit : ℕ) :
    counterScheduledRow w t i bit=(List.range t).flatMap (fun j =>
      thresholdCellGates bit (if j=0 then w else counterOldSlot w t i (j-1))
        (counterOldSlot w t i j) (counterCellBase w t i j)) := by
  unfold counterScheduledRow scheduleThresholdRow
  apply List.flatMap_congr
  intro j _
  simp only [counterCellBase,Nat.add_zero,Nat.mul_add,Nat.add_assoc]


def counterScheduledGates (w cutoff rounds : ℕ) (bits : ℕ → ℕ) : List ReversibleBitGate :=
  (List.range rounds).flatMap (fun i => counterScheduledRow w cutoff i (bits i))

private theorem counterOldSlot_step (w cutoff i : ℕ) :
    (List.range cutoff).map (fun j => counterCellBase w cutoff i 0+5*j+4)=
      (List.range cutoff).map (counterOldSlot w cutoff (i+1)) := by
  apply List.map_congr_left
  intro j _
  simp only [counterCellBase,counterOldSlot,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,
    Nat.add_zero,Nat.mul_add]
  omega

private theorem thresholdCount_schedule_from (w t i m : ℕ) (bits : ℕ → ℕ) :
    (compileThresholdCount w ((List.range m).map bits)
      ((List.range t).map (counterOldSlot w t i)) (counterCellBase w t i 0)).gates=
      (List.range m).flatMap (fun j => counterScheduledRow w t (i+j) (bits j)) := by
  induction m generalizing i bits with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map]
    simp only [compileThresholdCount,compileThresholdRow_schedule,counterOldSlot_step]
    have he : counterCellBase w t i 0+5*t=counterCellBase w t (i+1) 0 := by
      simp only [counterCellBase,Nat.add_zero,Nat.add_mul,one_mul,Nat.mul_add,Nat.add_assoc]
    rw [he,ih (i+1) (bits ∘ Nat.succ)]
    simp only [List.flatMap_cons,List.flatMap_map,Function.comp_def,Nat.add_zero,counterScheduledRow]
    have h (j : ℕ) : i+1+j=i+(j+1) := by omega
    simp only [h]

theorem compileAcceptanceCount_schedule (w t m : ℕ) (bits : ℕ → ℕ) :
    let R := compileAcceptanceCount ((List.range m).map bits) t w
    R.gates=(if t=0 then [.flip w] else if m<t then [] else .flip w::counterScheduledGates w t m bits) ∧
    R.next=(if t=0 ∨ m<t then w+1 else w+2+5*(m*t)) := by
  simp only [compileAcceptanceCount,List.length_map,List.length_range]
  by_cases ht : t=0
  · simp [ht]
  by_cases hm : m<t
  · simp [ht,hm]
  simp only [ht,hm,ite_false,false_or]
  have h := thresholdCount_schedule_from w t 0 m bits
  have hb : (List.range t).map (counterOldSlot w t 0)=List.replicate t (w+1) := by
    have hf : counterOldSlot w t 0 = fun _ => w+1 := rfl
    rw [hf,List.map_const',List.length_range]
  rw [hb] at h
  simp only [counterCellBase,Nat.zero_mul,Nat.add_zero,Nat.mul_zero] at h
  constructor
  · simpa only [counterScheduledGates,Nat.zero_add] using congrArg (.flip w::·) h
  · simpa only [List.length_map,List.length_range,List.length_replicate] using
      (compileThresholdCount_size w ((List.range m).map bits) (List.replicate t (w+1)) (w+2)).1

private theorem thresholdRow_last (bit lo w fallback : ℕ) (row : List ℕ) (h : row≠[]) :
    let R := compileThresholdRow bit lo row w
    R.outputs.getLastD fallback+1=R.next := by
  induction row generalizing lo w fallback with
  | nil => exact (h rfl).elim
  | cons hi row ih =>
    simp only [compileThresholdRow,thresholdCellGates_exact,List.getLastD_cons]
    cases row with
    | nil => rfl
    | cons x xs => exact ih hi (w+5) (w+4) (by simp)

private theorem thresholdCount_last (one w fallback : ℕ) (bits row : List ℕ)
    (hb : bits≠[]) (hr : row≠[]) :
    let R := compileThresholdCount one bits row w
    R.outputs.getLastD fallback+1=R.next := by
  induction bits generalizing w row with
  | nil => exact (hb rfl).elim
  | cons bit bits ih =>
    let R := compileThresholdRow bit one row w
    have hR : R.outputs≠[] := by
      intro h
      have hh := (compileThresholdRow_size bit one row w).2.2
      change R.outputs.length=row.length at hh
      rw [h,List.length_nil] at hh
      exact hr (List.length_eq_zero_iff.mp hh.symm)
    cases bits
    · exact thresholdRow_last bit one w fallback row hr
    · exact ih R.next R.outputs (by simp) hR

/-- The measured counter result is the last register allocated by the
Boolean program. This includes the zero and impossible thresholds. -/
theorem compileAcceptanceCount_result_last (bits : List ℕ) (t w : ℕ) :
    (compileAcceptanceCount bits t w).result+1=(compileAcceptanceCount bits t w).next := by
  unfold compileAcceptanceCount
  split_ifs with h0 hbig
  · rfl
  · rfl
  · have hb : bits≠[] := by
      intro h
      rw [h,List.length_nil] at hbig
      omega
    exact thresholdCount_last w (w+2) w bits (List.replicate t (w+1)) hb (by simp [h0])

end QMA1D

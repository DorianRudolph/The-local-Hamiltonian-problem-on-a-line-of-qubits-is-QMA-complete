import QMA1D.HNNAncillaPositions
import QMA1D.HNNOrderedData

/-! The initialization tests only inspect data carriers from the clean prefix. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000

theorem hnnDataPrefix_length {length : ℕ} {c : ℕ → HNNLabel}
    (x : HNNConfigurationFiber length c) {i : ℕ} (hi : i≤length) :
    (hnnDataSegment (hnnPhysicalWord x.val) 0 i).length=hnnDataCount c 0 i := by
  rw [hnnDataSegment_label_length,hnnDataCount]
  congr 1
  apply List.map_congr_left
  intro j hj
  obtain ⟨k,hk,hJ⟩ := List.mem_range'.mp hj
  let f : Fin length := ⟨j,by omega⟩
  rw [show j=f.val from rfl,hnnPhysicalWord_in_range,x.property]

theorem hnnConfigurationData_carrier {length : ℕ} {c : ℕ → HNNLabel}
    (x : HNNConfigurationFiber length c) (i : Fin length) (b : Bool)
    (h : (x.val i).qubitContent=some b) :
    (hnnConfigurationData x.val)[hnnDataCount c 0 i.val]?=some b := by
  have hh : length=i.val+((length-i.val-1)+1) := by have := i.isLt; omega
  have hD : hnnConfigurationData x.val =
      hnnDataSegment (hnnPhysicalWord x.val) 0 i.val ++
      (b :: hnnDataSegment (hnnPhysicalWord x.val) (i.val+1) (length-i.val-1)) := by
    unfold hnnConfigurationData
    calc
      _ = hnnDataSegment (hnnPhysicalWord x.val) 0 (i.val+((length-i.val-1)+1)) :=
        congrArg (hnnDataSegment (hnnPhysicalWord x.val) 0) hh
      _ = _ := by
        rw [hnnDataSegment_append,zero_add,hnnDataSegment_succ,hnnPhysicalWord_in_range,h]
        rfl
  rw [hD,← hnnDataPrefix_length x i.isLt.le,List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

theorem hnnInvalidAncillaCount_zero_of_ordered_clean {length ancillas : ℕ} {c : ℕ → HNNLabel}
    (x : HNNConfigurationFiber length c)
    (hCount : ∀ i : ℕ, hnnDataCount c 0 (2 * i) ≤ i)
    (hClean : ∀ j < ancillas, (hnnConfigurationData x.val)[j]? ≠ some true) :
    hnnInvalidAncillaCount ancillas x.val=0 := by
  unfold hnnInvalidAncillaCount
  apply Finset.sum_eq_zero
  intro i _
  suffices hh : hnnViolatesInitialization ancillas x.val i=false by rw [hh]; rfl
  unfold hnnViolatesInitialization
  split
  next h =>
    by_contra hb
    have hh := Bool.eq_true_of_not_eq_false hb
    have hX := beq_iff_eq.mp hh
    have hQ : (x.val i).qubitContent=some true := by
      rw [hX]
      split <;> rfl
    have hJ : hnnDataCount c 0 i.val<ancillas := by
      have hI : i.val=2*(i.val/2) := by omega
      exact ((congrArg (hnnDataCount c 0) hI).le.trans (hCount (i.val/2))).trans_lt h.2
    exact hClean _ hJ (hnnConfigurationData_carrier x i true hQ)
  next _ => rfl

theorem hnnInvalidAncillaCount_zero_of_blank_prefix {length ancillas : ℕ} {c : ℕ → HNNLabel}
    (x : HNNConfigurationFiber length c) (hBlank : hnnDataCount c 0 (2*ancillas)=0) :
    hnnInvalidAncillaCount ancillas x.val=0 := by
  unfold hnnInvalidAncillaCount
  apply Finset.sum_eq_zero
  intro i _
  suffices hh : hnnViolatesInitialization ancillas x.val i=false by rw [hh]; rfl
  unfold hnnViolatesInitialization
  split
  next h =>
    by_contra hb
    have hh := Bool.eq_true_of_not_eq_false hb
    have hX := beq_iff_eq.mp hh
    have hQ : (c i.val).hasQubit=true := by
      rw [← x.property i,hX]
      split <;> rfl
    rw [hnnDataCount_zero_label_blank c _ _ hBlank (by omega)] at hQ
    cases hQ
  next _ => rfl

end QMA1D

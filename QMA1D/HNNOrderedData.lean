import QMA1D.HNNConfigurationFibers

/-! Read the data carried by an eight-state clock configuration in physical order. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000

def hnnPhysicalWord {length : ℕ} (x : HNNPhysicalBasis length) (j : ℕ) : HNNBasis :=
  if h : j<length then x ⟨j,h⟩ else .unborn

@[simp] theorem hnnPhysicalWord_in_range {length : ℕ} (x : HNNPhysicalBasis length) (j : Fin length) :
    hnnPhysicalWord x j.val=x j := by simp [hnnPhysicalWord,j.isLt]

theorem hnnPhysicalWord_label {length : ℕ} (x : HNNPhysicalBasis length) (j : ℕ) :
    (hnnPhysicalWord x j).label=hnnPhysicalLabel x j := by
  by_cases h : j<length <;> simp [hnnPhysicalWord,hnnPhysicalLabel,h,HNNBasis.label]

def hnnDataSegment (x : ℕ → HNNBasis) (start length : ℕ) : List Bool :=
  (List.range' start length).flatMap (fun j => (x j).qubitContent.toList)

@[simp] theorem hnnDataSegment_zero (x : ℕ → HNNBasis) (start : ℕ) :
    hnnDataSegment x start 0=[] := rfl

theorem hnnDataSegment_succ (x : ℕ → HNNBasis) (start length : ℕ) :
    hnnDataSegment x start (length+1)=(x start).qubitContent.toList ++ hnnDataSegment x (start+1) length := rfl

theorem hnnDataSegment_append (x : ℕ → HNNBasis) (start n m : ℕ) :
    hnnDataSegment x start (n+m)=hnnDataSegment x start n ++ hnnDataSegment x (start+n) m := by
  rw [hnnDataSegment,← List.range'_append_1,List.flatMap_append]
  rfl

theorem hnnDataSegment_label_length (x : ℕ → HNNBasis) (start length : ℕ) :
    (hnnDataSegment x start length).length =
      ((List.range' start length).map (fun j => (x j).label.hasQubit.toNat)).sum := by
  have h (u : HNNBasis) : u.qubitContent.toList.length=u.label.hasQubit.toNat := by cases u <;> rfl
  induction length generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [hnnDataSegment_succ,List.length_append,ih,h]
    rfl

theorem hnnDataSegment_congr (x y : ℕ → HNNBasis) (start length : ℕ)
    (h : ∀ j, start≤j → j<start+length → x j=y j) :
    hnnDataSegment x start length=hnnDataSegment y start length := by
  apply List.flatMap_congr
  intro j hj
  obtain ⟨i,hi,hJ⟩ := List.mem_range'.mp hj
  rw [h j (by omega) (by omega)]

theorem hnnDataSegment_length_congr (x y : ℕ → HNNBasis) (start length : ℕ)
    (h : ∀ j, start≤j → j<start+length → (x j).label=(y j).label) :
    (hnnDataSegment x start length).length=(hnnDataSegment y start length).length := by
  rw [hnnDataSegment_label_length,hnnDataSegment_label_length]
  congr 1
  apply List.map_congr_left
  intro j hj
  obtain ⟨i,hi,hJ⟩ := List.mem_range'.mp hj
  rw [h j (by omega) (by omega)]

private theorem hnnBasis_ext_content {x y : HNNBasis} :
    x.label=y.label → x.qubitContent.toList=y.qubitContent.toList → x=y := by
  cases x <;> cases y <;> simp [HNNBasis.label,HNNBasis.qubitContent]

theorem hnnDataSegment_injective (x y : ℕ → HNNBasis) (start length : ℕ)
    (hLabel : ∀ j, start≤j → j<start+length → (x j).label=(y j).label)
    (hData : hnnDataSegment x start length=hnnDataSegment y start length)
    (j : ℕ) (hl : start≤j) (hr : j<start+length) : x j=y j := by
  induction length generalizing start with
  | zero => omega
  | succ n ih =>
    have hL := hLabel start le_rfl (by omega)
    rw [hnnDataSegment_succ,hnnDataSegment_succ] at hData
    have hLen : (x start).qubitContent.toList.length=(y start).qubitContent.toList.length := by
      cases hX : x start <;> cases hY : y start <;>
        simp_all [HNNBasis.label,HNNBasis.qubitContent]
    obtain ⟨hC,hRest⟩ := List.append_inj hData hLen
    by_cases h : j=start
    · subst j
      exact hnnBasis_ext_content hL hC
    · exact ih (start+1) (fun k hk hm => hLabel k (by omega) (by omega)) hRest (by omega) (by omega)

def hnnConfigurationData {length : ℕ} (x : HNNPhysicalBasis length) : List Bool :=
  hnnDataSegment (hnnPhysicalWord x) 0 length

theorem hnnConfigurationData_injective {length : ℕ} (c : ℕ → HNNLabel) :
    Function.Injective (fun x : HNNConfigurationFiber length c => hnnConfigurationData x.val) := by
  intro x y hData
  apply Subtype.ext
  funext j
  have hLabel (k : ℕ) (_ : 0≤k) (hk : k<0+length) :
      (hnnPhysicalWord x.val k).label=(hnnPhysicalWord y.val k).label := by
    let i : Fin length := ⟨k,by omega⟩
    rw [show k=i.val from rfl,hnnPhysicalWord_in_range,hnnPhysicalWord_in_range,x.property,y.property]
  have h := hnnDataSegment_injective (hnnPhysicalWord x.val) (hnnPhysicalWord y.val) 0 length
    hLabel hData j.val (Nat.zero_le _) (by simpa only [zero_add] using j.isLt)
  simpa only [hnnPhysicalWord_in_range] using h

theorem hnnConfigurationData_split {length : ℕ} (x : HNNPhysicalBasis length) (e : Fin (length-1)) :
    hnnConfigurationData x =
      hnnDataSegment (hnnPhysicalWord x) 0 e.val ++
      hnnPairContent (x (bondLeft e),x (bondRight e)) ++
      hnnDataSegment (hnnPhysicalWord x) (e.val+2) (length-(e.val+2)) := by
  have he : e.val+2≤length := by have := e.isLt; omega
  unfold hnnConfigurationData
  have hLength : length=e.val+(2+(length-(e.val+2))) := by omega
  calc
    _ = hnnDataSegment (hnnPhysicalWord x) 0 (e.val+(2+(length-(e.val+2)))) :=
      congrArg (hnnDataSegment (hnnPhysicalWord x) 0) hLength
    _ = _ := by
      rw [hnnDataSegment_append,zero_add,hnnDataSegment_append]
      have hPair : hnnDataSegment (hnnPhysicalWord x) e.val 2=hnnPairContent (x (bondLeft e),x (bondRight e)) := by
        rw [show (2:ℕ)=1+1 by rfl,hnnDataSegment_succ,hnnDataSegment_succ]
        simp only [hnnDataSegment_zero,List.append_nil,hnnPairContent]
        change (hnnPhysicalWord x (bondLeft e).val).qubitContent.toList ++
          (hnnPhysicalWord x (bondRight e).val).qubitContent.toList=_
        rw [hnnPhysicalWord_in_range,hnnPhysicalWord_in_range]
      rw [hPair,List.append_assoc]

end QMA1D

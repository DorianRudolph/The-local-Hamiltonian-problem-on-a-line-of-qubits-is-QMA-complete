import QMA1D.HNNOrderedTransition
import Mathlib.Data.Vector.Basic

/-! A clock fiber has one ordinary qubit basis coordinate per occupied data carrier. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000

def hnnDataCount (c : ℕ → HNNLabel) (start length : ℕ) : ℕ :=
  ((List.range' start length).map (fun j => (c j).hasQubit.toNat)).sum

theorem hnnDataCount_add (c : ℕ → HNNLabel) (start n m : ℕ) :
    hnnDataCount c start (n+m)=hnnDataCount c start n+hnnDataCount c (start+n) m := by
  simp only [hnnDataCount,← List.range'_append_1,List.map_append,List.sum_append]

theorem hnnDataCount_succ (c : ℕ → HNNLabel) (start n : ℕ) :
    hnnDataCount c start (n+1)=(c start).hasQubit.toNat+hnnDataCount c (start+1) n := rfl

theorem hnnDataCount_congr (c d : ℕ → HNNLabel) (start n : ℕ)
    (h : ∀ j, start≤j → j<start+n → (c j).hasQubit=(d j).hasQubit) :
    hnnDataCount c start n=hnnDataCount d start n := by
  unfold hnnDataCount
  congr 1
  apply List.map_congr_left
  intro j hj
  obtain ⟨i,hi,hJ⟩ := List.mem_range'.mp hj
  rw [h j (by omega) (by omega)]

def hnnBasisWithBit (c : HNNLabel) (b : Bool) : HNNBasis :=
  match c with
  | .dead => .dead
  | .unborn => .unborn
  | .idle => .idle
  | .pusher => .pusher
  | .data => .data b
  | .active => .active b

@[simp] theorem hnnBasisWithBit_label (c : HNNLabel) (b : Bool) : (hnnBasisWithBit c b).label=c := by
  cases c <;> rfl

private theorem hnnBasisWithBit_take (c : HNNLabel) (w : List Bool) (h : c.hasQubit.toNat≤w.length) :
    (hnnBasisWithBit c (w.headD false)).qubitContent.toList=w.take c.hasQubit.toNat := by
  cases c <;> cases w <;> simp_all [hnnBasisWithBit,HNNBasis.qubitContent,HNNLabel.hasQubit]

theorem hnnOrderedData_decode_segment (c : ℕ → HNNLabel) (start length : ℕ) (w : List Bool)
    (hW : w.length=hnnDataCount c start length) :
    ∃ x : ℕ → HNNBasis, (∀ j, start≤j → j<start+length → (x j).label=c j) ∧ hnnDataSegment x start length=w := by
  induction length generalizing start w with
  | zero =>
    have hLength : w.length=0 := hW
    have hNil := List.length_eq_zero_iff.mp hLength
    refine ⟨fun _ => .unborn,fun j hj hJ => ?_,hNil.symm⟩
    omega
  | succ n ih =>
    let k := (c start).hasQubit.toNat
    let tail := w.drop k
    rw [hnnDataCount_succ] at hW
    have hTail : tail.length=hnnDataCount c (start+1) n := by
      rw [show tail.length=w.length-k by exact List.length_drop]
      change w.length-(c start).hasQubit.toNat=_
      omega
    obtain ⟨y,hLabel,hData⟩ := ih (start+1) tail hTail
    let x (j : ℕ) := if j=start then hnnBasisWithBit (c start) (w.headD false) else y j
    refine ⟨x,?_ ,?_⟩
    · intro j hj hn
      by_cases h : j=start
      · subst j
        simp [x]
      · simp only [x,h,ite_false]
        exact hLabel j (by omega) (by omega)
    · rw [hnnDataSegment_succ,hnnDataSegment_congr x y (start+1) n (fun j hj _ => by
        have hNe : j≠start := by omega
        simp [x,hNe]),hData]
      dsimp only [x]
      rw [ite_eq_left rfl]
      have hPrefix := hnnBasisWithBit_take (c start) w (by omega)
      rw [hPrefix]
      exact List.take_append_drop k w

theorem hnnConfigurationData_length {length : ℕ} (c : ℕ → HNNLabel) (x : HNNConfigurationFiber length c) :
    (hnnConfigurationData x.val).length=hnnDataCount c 0 length := by
  rw [hnnConfigurationData,hnnDataSegment_label_length,hnnDataCount]
  congr 1
  apply List.map_congr_left
  intro j hj
  obtain ⟨i,hi,hJ⟩ := List.mem_range'.mp hj
  let k : Fin length := ⟨j,by omega⟩
  have h := hnnPhysicalWord_in_range x.val k
  rw [show j=k.val from rfl,h,x.property]

noncomputable def hnnConfigurationDataListEquiv {length : ℕ} (c : ℕ → HNNLabel) :
    HNNConfigurationFiber length c ≃ {w : List Bool // w.length=hnnDataCount c 0 length} :=
  Equiv.ofBijective (fun x => ⟨hnnConfigurationData x.val,hnnConfigurationData_length c x⟩) (by
    constructor
    · intro x y h
      exact hnnConfigurationData_injective c (congrArg Subtype.val h)
    · intro w
      obtain ⟨x,hLabel,hData⟩ := hnnOrderedData_decode_segment c 0 length w.val w.property
      let y : HNNConfigurationFiber length c := ⟨fun j => x j.val,
        fun j => hLabel j.val (Nat.zero_le _) (by simpa only [zero_add] using j.isLt)⟩
      refine ⟨y, Subtype.ext ?_⟩
      change hnnDataSegment (hnnPhysicalWord y.val) 0 length=w.val
      rw [hnnDataSegment_congr _ x 0 length (fun j _ hj => by
        let k : Fin length := ⟨j,by simpa only [zero_add] using hj⟩
        exact hnnPhysicalWord_in_range y.val k),hData])

theorem hnnDataCount_rewrite {length : ℕ} (e : Fin (length-1)) {c d : ℕ → HNNLabel}
    (r : HNNRule) (hC : (c (bondLeft e).val,c (bondRight e).val)=r.rewrite.fromPair)
    (hD : (d (bondLeft e).val,d (bondRight e).val)=r.rewrite.toPair)
    (hRest : ∀ j : HNNPairSpectator (bondLeft e) (bondRight e), d j.val.val=c j.val.val) :
    hnnDataCount d 0 length=hnnDataCount c 0 length := by
  have hLen : e.val+2≤length := by have := e.isLt; omega
  have hSplit (a : ℕ → HNNLabel) : hnnDataCount a 0 length =
      hnnDataCount a 0 e.val + hnnDataCount a e.val 2 + hnnDataCount a (e.val+2) (length-(e.val+2)) := by
    calc
      _ = hnnDataCount a 0 (e.val+(2+(length-(e.val+2)))) := congrArg (hnnDataCount a 0) (by omega)
      _ = _ := by rw [hnnDataCount_add,zero_add,hnnDataCount_add,add_assoc]
  have hOutside (j : ℕ) (hj : j<length) (hL : j≠e.val) (hR : j≠e.val+1) :
      (d j).hasQubit=(c j).hasQubit := by
    let k : Fin length := ⟨j,hj⟩
    have h' := hRest ⟨k,fun h => hL (congrArg Fin.val h),fun h => hR (congrArg Fin.val h)⟩
    exact congrArg HNNLabel.hasQubit h'
  have hBefore : hnnDataCount d 0 e.val=hnnDataCount c 0 e.val :=
    hnnDataCount_congr d c _ _ fun j hj hJ => hOutside j (by omega) (by omega) (by omega)
  have hAfter : hnnDataCount d (e.val+2) (length-(e.val+2))=hnnDataCount c (e.val+2) (length-(e.val+2)) :=
    hnnDataCount_congr d c _ _ fun j hj hJ => hOutside j (by omega) (by omega) (by omega)
  have hPair (a : ℕ → HNNLabel) : hnnDataCount a e.val 2=hnnPairQubits (a (bondLeft e).val,a (bondRight e).val) :=
    rfl
  rw [hSplit d,hSplit c,hBefore,hAfter,hPair d,hPair c,hC,hD,hnnRewrite_qubits]

end QMA1D

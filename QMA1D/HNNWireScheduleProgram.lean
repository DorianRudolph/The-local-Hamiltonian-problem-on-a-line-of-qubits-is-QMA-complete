import QMA1D.HNNWireVerifier

/-! Place an arbitrary list of adjacent-wire gates into successive HNN sweeps. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000

def hnnWireGateSlot {α : Type*} (width : ℕ) (gates : List (Fin (width-1) × α)) (i : ℕ) : Option α :=
  let r := i/(2*width)
  let k := i%(2*width)
  if r=0 then none
  else (gates[r-1]?).bind (fun p => if k=2*p.1.val+1 then some p.2 else none)

theorem hnnWireGateSlot_first {α : Type*} (width : ℕ) (gates : List (Fin (width-1) × α))
    (i : ℕ) (hi : i<2*width) : hnnWireGateSlot width gates i=none := by
  simp [hnnWireGateSlot,Nat.div_eq_of_lt hi]

theorem hnnWireGateSlot_later {α : Type*} (width : ℕ) (hw : 2≤width)
    (gates : List (Fin (width-1) × α)) (r : Fin gates.length) (k : ℕ) (hk : k<2*width) :
    hnnWireGateSlot width gates (2*width*(r.val+1)+k)=
      if k=2*gates[r.val].1.val+1 then some gates[r.val].2 else none := by
  have hw' : 0<2*width := by omega
  have hRem : (2*width*(r.val+1)+k)%(2*width)=k := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk]
  have hDiv : (2*width*(r.val+1)+k)/(2*width)=r.val+1 := by
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ hw',Nat.div_eq_of_lt hk,zero_add]
  simp [hnnWireGateSlot,hRem,hDiv,List.getElem?_eq_getElem]

noncomputable section

def hnnScheduledGateMatrix {width : ℕ} (gates : List (Fin (width-1) × Matrix (Fin 4) (Fin 4) ℂ))
    (i : Fin (2*width*(gates.length+1)-1)) : Matrix (Fin 4) (Fin 4) ℂ :=
  (hnnWireGateSlot width gates i.val).getD 1

theorem hnnScheduledGateMatrix_first {width : ℕ}
    (gates : List (Fin (width-1) × Matrix (Fin 4) (Fin 4) ℂ))
    (i : Fin (2*width*(gates.length+1)-1)) (hi : i.val<2*width) :
    hnnScheduledGateMatrix gates i=1 := by
  rw [hnnScheduledGateMatrix,hnnWireGateSlot_first _ _ _ hi]
  rfl

theorem hnnScheduledGateMatrix_isometry {width : ℕ}
    (gates : List (Fin (width-1) × Matrix (Fin 4) (Fin 4) ℂ))
    (h : ∀ a∈gates, a.2ᴴ*a.2=1)
    (i : Fin (2*width*(gates.length+1)-1)) :
    (hnnScheduledGateMatrix gates i)ᴴ*hnnScheduledGateMatrix gates i=1 := by
  unfold hnnScheduledGateMatrix hnnWireGateSlot
  dsimp only
  by_cases h0 : i.val/(2*width)=0
  · simp [h0]
  · simp only [h0,ite_false]
    cases hg : gates[i.val/(2*width)-1]? with
    | none => simp
    | some p =>
      have hP : p∈gates := List.mem_of_getElem? hg
      by_cases hk : i.val%(2*width)=2*p.1.val+1 <;> simp [hk,h p hP]

end
end QMA1D

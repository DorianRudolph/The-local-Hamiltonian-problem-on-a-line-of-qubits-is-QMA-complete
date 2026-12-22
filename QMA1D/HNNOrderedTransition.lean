import QMA1D.HNNOrderedData
import QMA1D.HNNHamiltonianClockSupport

/-! Spectator data stays in order, and a gate acts on its two adjacent data carriers. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000

def hnnDataBeforeBond {length : ℕ} (e : Fin (length-1)) (x : HNNPhysicalBasis length) : List Bool :=
  hnnDataSegment (hnnPhysicalWord x) 0 e.val

def hnnDataAfterBond {length : ℕ} (e : Fin (length-1)) (x : HNNPhysicalBasis length) : List Bool :=
  hnnDataSegment (hnnPhysicalWord x) (e.val+2) (length-(e.val+2))

private theorem hnnWord_fiber_label {length : ℕ} {c : ℕ → HNNLabel}
    (x : HNNConfigurationFiber length c) {j : ℕ} (h : j<length) :
    (hnnPhysicalWord x.val j).label=c j := by
  let k : Fin length := ⟨j,h⟩
  have hn := hnnPhysicalWord_in_range x.val k
  exact (congrArg HNNBasis.label hn).trans (x.property k)

private theorem hnnSpectator_slices_iff {length : ℕ} (e : Fin (length-1))
    {c d : ℕ → HNNLabel} (x : HNNConfigurationFiber length c) (y : HNNConfigurationFiber length d)
    (hRest : ∀ j : HNNPairSpectator (bondLeft e) (bondRight e), d j.val.val=c j.val.val) :
    (∀ j : HNNPairSpectator (bondLeft e) (bondRight e), y.val j.val=x.val j.val) ↔
      hnnDataBeforeBond e y.val=hnnDataBeforeBond e x.val ∧
        hnnDataAfterBond e y.val=hnnDataAfterBond e x.val := by
  have he : e.val+2≤length := by have := e.isLt; omega
  have hL : (bondLeft e).val=e.val := rfl
  have hR : (bondRight e).val=e.val+1 := rfl
  have hOut {j : ℕ} (hj : j<length) (hl : j≠e.val) (hr : j≠e.val+1) :
      ∃ k : HNNPairSpectator (bondLeft e) (bondRight e), k.val.val=j := by
    refine ⟨⟨⟨j,hj⟩, ?_, ?_⟩,rfl⟩
    · exact fun h => hl (hL ▸ congrArg Fin.val h)
    · exact fun h => hr (hR ▸ congrArg Fin.val h)
  constructor
  · intro h
    have hW (j : ℕ) (hj : j<length) (hl : j≠e.val) (hr : j≠e.val+1) :
        hnnPhysicalWord y.val j=hnnPhysicalWord x.val j := by
      obtain ⟨k,hk⟩ := hOut hj hl hr
      rw [← hk,hnnPhysicalWord_in_range,hnnPhysicalWord_in_range,h k]
    constructor <;> apply hnnDataSegment_congr <;> intro k hk hl <;>
      exact hW k (by omega) (by omega) (by omega)
  · rintro ⟨hBefore,hAfter⟩ k
    have hNeL : k.val.val≠e.val := fun h => k.property.1 (Fin.ext (h.trans hL.symm))
    have hNeR : k.val.val≠e.val+1 := fun h => k.property.2 (Fin.ext (h.trans hR.symm))
    have hLabel (j : ℕ) (hj : j<length) (hl : j≠e.val) (hr : j≠e.val+1) :
        (hnnPhysicalWord y.val j).label=(hnnPhysicalWord x.val j).label := by
      obtain ⟨u,hu⟩ := hOut hj hl hr
      rw [← hu,hnnPhysicalWord_in_range,hnnPhysicalWord_in_range,y.property,x.property]
      exact hRest u
    by_cases h : k.val.val<e.val
    · have hEq := hnnDataSegment_injective (hnnPhysicalWord y.val) (hnnPhysicalWord x.val) 0 e.val
        (fun j hj hJ => hLabel j (by omega) (by omega) (by omega)) hBefore k.val.val (by omega) (by omega)
      simpa only [hnnPhysicalWord_in_range] using hEq
    · have hEq := hnnDataSegment_injective (hnnPhysicalWord y.val) (hnnPhysicalWord x.val)
        (e.val+2) (length-(e.val+2))
        (fun j hj hJ => hLabel j (by omega) (by omega) (by omega)) hAfter k.val.val (by omega)
        (by have := k.val.isLt; omega)
      simpa only [hnnPhysicalWord_in_range] using hEq

theorem hnnConfigurationTransition_ordered_gate {length : ℕ} (e : Fin (length-1))
    {c d : ℕ → HNNLabel} (G : Matrix (Fin 4) (Fin 4) ℂ)
    (hC : (c (bondLeft e).val,c (bondRight e).val)=HNNRule.gate.rewrite.fromPair)
    (hD : (d (bondLeft e).val,d (bondRight e).val)=HNNRule.gate.rewrite.toPair)
    (hRest : ∀ j : HNNPairSpectator (bondLeft e) (bondRight e), d j.val.val=c j.val.val)
    (x : HNNConfigurationFiber length c) (y : HNNConfigurationFiber length d) :
    hnnConfigurationTransition (bondLeft e) (bondRight e) c d .gate G y x =
      if hnnDataBeforeBond e y.val=hnnDataBeforeBond e x.val ∧ hnnDataAfterBond e y.val=hnnDataAfterBond e x.val then
        G (hnnPairGateIndex (y.val (bondLeft e),y.val (bondRight e)))
          (hnnPairGateIndex (x.val (bondLeft e),x.val (bondRight e))) else 0 := by
  have hx : hnnPairLabel (x.val (bondLeft e),x.val (bondRight e))=HNNRule.gate.rewrite.fromPair :=
    (Prod.ext (x.property _) (x.property _)).trans hC
  have hy : hnnPairLabel (y.val (bondLeft e),y.val (bondRight e))=HNNRule.gate.rewrite.toPair :=
    (Prod.ext (y.property _) (y.property _)).trans hD
  simp only [hnnConfigurationTransition,hnnRuleTransition,hx,hy,and_self,ite_true]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact (h₂ ((hnnSpectator_slices_iff e x y hRest).mp h₁)).elim
  · exact (h₁ ((hnnSpectator_slices_iff e x y hRest).mpr h₂)).elim
  · rfl

theorem hnnConfigurationData_eq_iff {length : ℕ} (e : Fin (length-1))
    {c d : ℕ → HNNLabel} (r : HNNRule)
    (hC : (c (bondLeft e).val,c (bondRight e).val)=r.rewrite.fromPair)
    (hD : (d (bondLeft e).val,d (bondRight e).val)=r.rewrite.toPair)
    (hRest : ∀ j : HNNPairSpectator (bondLeft e) (bondRight e), d j.val.val=c j.val.val)
    (x : HNNConfigurationFiber length c) (y : HNNConfigurationFiber length d) :
    hnnConfigurationData y.val=hnnConfigurationData x.val ↔
      (∀ j : HNNPairSpectator (bondLeft e) (bondRight e), y.val j.val=x.val j.val) ∧
      hnnPairContent (y.val (bondLeft e),y.val (bondRight e))=
        hnnPairContent (x.val (bondLeft e),x.val (bondRight e)) := by
  let a := bondLeft e
  let b := bondRight e
  have hx : hnnPairLabel (x.val a,x.val b)=r.rewrite.fromPair :=
    (Prod.ext (x.property _) (x.property _)).trans hC
  have hy : hnnPairLabel (y.val a,y.val b)=r.rewrite.toPair :=
    (Prod.ext (y.property _) (y.property _)).trans hD
  have hPair : (hnnPairContent (y.val a,y.val b)).length=(hnnPairContent (x.val a,x.val b)).length := by
    rw [hnnPairContent_length,hnnPairContent_length,hx,hy,hnnRewrite_qubits]
  have hPrefix : (hnnDataBeforeBond e y.val).length=(hnnDataBeforeBond e x.val).length := by
    apply hnnDataSegment_length_congr
    intro j _ hj
    have hE := e.isLt
    let k : Fin length := ⟨j,by omega⟩
    have hLeft : k≠a := fun h => (show j≠e.val by omega) (congrArg Fin.val h)
    have hRight : k≠b := fun h => (show j≠e.val+1 by omega) (congrArg Fin.val h)
    exact (hnnWord_fiber_label y k.isLt).trans ((hRest ⟨k,hLeft,hRight⟩).trans
      (hnnWord_fiber_label x k.isLt).symm)
  rw [hnnConfigurationData_split y.val e,hnnConfigurationData_split x.val e,hnnSpectator_slices_iff e x y hRest]
  change hnnDataBeforeBond e y.val ++ hnnPairContent (y.val a,y.val b) ++ hnnDataAfterBond e y.val =
    hnnDataBeforeBond e x.val ++ hnnPairContent (x.val a,x.val b) ++ hnnDataAfterBond e x.val ↔ _
  simp only [List.append_assoc]
  constructor
  · intro h
    obtain ⟨hBefore,hRest⟩ := List.append_inj h hPrefix
    obtain ⟨hPair,hAfter⟩ := List.append_inj hRest hPair
    exact ⟨⟨hBefore,hAfter⟩,hPair⟩
  · rintro ⟨⟨hBefore,hAfter⟩,hPair⟩
    rw [hBefore,hPair,hAfter]

theorem hnnConfigurationTransition_ordered_move {length : ℕ} (e : Fin (length-1))
    {c d : ℕ → HNNLabel} (r : HNNRule) (hr : r≠.gate) (G : Matrix (Fin 4) (Fin 4) ℂ)
    (hC : (c (bondLeft e).val,c (bondRight e).val)=r.rewrite.fromPair)
    (hD : (d (bondLeft e).val,d (bondRight e).val)=r.rewrite.toPair)
    (hRest : ∀ j : HNNPairSpectator (bondLeft e) (bondRight e), d j.val.val=c j.val.val)
    (x : HNNConfigurationFiber length c) (y : HNNConfigurationFiber length d) :
    hnnConfigurationTransition (bondLeft e) (bondRight e) c d r G y x =
      if hnnConfigurationData y.val=hnnConfigurationData x.val then 1 else 0 := by
  let a := bondLeft e
  let b := bondRight e
  have hx : hnnPairLabel (x.val a,x.val b)=r.rewrite.fromPair :=
    (Prod.ext (x.property _) (x.property _)).trans hC
  have hy : hnnPairLabel (y.val a,y.val b)=r.rewrite.toPair :=
    (Prod.ext (y.property _) (y.property _)).trans hD
  have hEq : hnnConfigurationData y.val=hnnConfigurationData x.val ↔
      (∀ j : HNNPairSpectator a b, y.val j.val=x.val j.val) ∧
        hnnPairContent (y.val a,y.val b)=hnnPairContent (x.val a,x.val b) :=
    hnnConfigurationData_eq_iff e r hC hD hRest x y
  change (if ∀ j : HNNPairSpectator a b, y.val j.val=x.val j.val then
    hnnRuleTransition r G (y.val a,y.val b) (x.val a,x.val b) else 0) = _
  rw [hnnRuleTransition,ite_eq_left (And.intro hx hy),ite_eq_right hr]
  by_cases hS : ∀ j : HNNPairSpectator a b, y.val j.val=x.val j.val <;>
    by_cases hP : hnnPairContent (y.val a,y.val b)=hnnPairContent (x.val a,x.val b) <;>
    simp [hEq,hS,hP]

private theorem hnnGateIndex_eq_of_same_content :
    ∀ x y : HNNPairBasis,
      hnnPairLabel x=HNNRule.gate.rewrite.fromPair →
      hnnPairLabel y=HNNRule.gate.rewrite.toPair →
      (hnnPairGateIndex x=hnnPairGateIndex y ↔ hnnPairContent x=hnnPairContent y) := by
  decide +kernel

theorem hnnConfigurationTransition_identity_gate {length : ℕ} (e : Fin (length-1))
    {c d : ℕ → HNNLabel}
    (hC : (c (bondLeft e).val,c (bondRight e).val)=HNNRule.gate.rewrite.fromPair)
    (hD : (d (bondLeft e).val,d (bondRight e).val)=HNNRule.gate.rewrite.toPair)
    (hRest : ∀ j : HNNPairSpectator (bondLeft e) (bondRight e), d j.val.val=c j.val.val)
    (x : HNNConfigurationFiber length c) (y : HNNConfigurationFiber length d) :
    hnnConfigurationTransition (bondLeft e) (bondRight e) c d .gate 1 y x =
      if hnnConfigurationData y.val=hnnConfigurationData x.val then 1 else 0 := by
  let a := bondLeft e
  let b := bondRight e
  have hx : hnnPairLabel (x.val a,x.val b)=HNNRule.gate.rewrite.fromPair :=
    (Prod.ext (x.property _) (x.property _)).trans hC
  have hy : hnnPairLabel (y.val a,y.val b)=HNNRule.gate.rewrite.toPair :=
    (Prod.ext (y.property _) (y.property _)).trans hD
  have hEq := hnnConfigurationData_eq_iff e .gate hC hD hRest x y
  rw [hnnConfigurationTransition_ordered_gate e 1 hC hD hRest x y,Matrix.one_apply]
  have hI : hnnPairGateIndex (y.val a,y.val b)=hnnPairGateIndex (x.val a,x.val b) ↔
      hnnPairContent (y.val a,y.val b)=hnnPairContent (x.val a,x.val b) := by
    simpa only [eq_comm] using hnnGateIndex_eq_of_same_content _ _ hx hy
  let P := hnnDataBeforeBond e y.val=hnnDataBeforeBond e x.val ∧
    hnnDataAfterBond e y.val=hnnDataAfterBond e x.val
  let Q := hnnPairGateIndex (y.val a,y.val b)=hnnPairGateIndex (x.val a,x.val b)
  have hS : hnnConfigurationData y.val=hnnConfigurationData x.val ↔ P ∧ Q := by
    rw [hEq,hnnSpectator_slices_iff e x y hRest]
    change P ∧ _ ↔ P ∧ Q
    exact and_congr_right (fun _ => hI.symm)
  change (if P then if Q then (1:ℂ) else 0 else 0)=_
  by_cases h : hnnConfigurationData y.val=hnnConfigurationData x.val
  · have hh := hS.mp h
    rw [ite_eq_left h,ite_eq_left hh.1,ite_eq_left hh.2]
  · rw [ite_eq_right h]
    by_cases hP : P
    · rw [ite_eq_left hP,ite_eq_right (fun hQ => h (hS.mpr ⟨hP,hQ⟩))]
    · rw [ite_eq_right hP]


end QMA1D

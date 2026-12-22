import QMA1D.HNNGateTimeline
import QMA1D.HNNPropagationEnergy

/-! On ordered data strings, a gate step is exactly the corresponding adjacent two-qubit gate. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000

def hnnWireGateIndex (x : List Bool) (t : ℕ) : Fin 4 :=
  ⟨2*(x[t]?.getD false).toNat+(x[t+1]?.getD false).toNat,by
    cases x[t]?.getD false <;> cases x[t+1]?.getD false <;> decide⟩

noncomputable def hnnAdjacentWireGate (G : Matrix (Fin 4) (Fin 4) ℂ) (t : ℕ) (y x : List Bool) : ℂ :=
  if y.take t=x.take t ∧ y.drop (t+2)=x.drop (t+2) then G (hnnWireGateIndex y t) (hnnWireGateIndex x t)
  else 0

private theorem hnnDataBeforeBond_length {length : ℕ} (e : Fin (length-1))
    {c : ℕ → HNNLabel} (x : HNNConfigurationFiber length c) :
    (hnnDataBeforeBond e x.val).length=hnnDataCount c 0 e.val := by
  rw [hnnDataBeforeBond,hnnDataSegment_label_length,hnnDataCount]
  congr 1
  apply List.map_congr_left
  intro j hj
  obtain ⟨i,hi,hJ⟩ := List.mem_range'.mp hj
  let k : Fin length := ⟨j,by have := e.isLt; omega⟩
  have hh := hnnPhysicalWord_in_range x.val k
  rw [show j=k.val from rfl,hh,x.property]

private theorem hnnWireParts {length : ℕ} (e : Fin (length-1)) {c : ℕ → HNNLabel}
    (x : HNNConfigurationFiber length c) (t : ℕ)
    (ht : hnnDataCount c 0 e.val=t)
    (hPair : hnnPairLabel (x.val (bondLeft e),x.val (bondRight e))=HNNRule.gate.rewrite.fromPair ∨
      hnnPairLabel (x.val (bondLeft e),x.val (bondRight e))=HNNRule.gate.rewrite.toPair) :
    (hnnConfigurationData x.val).take t=hnnDataBeforeBond e x.val ∧
    (hnnConfigurationData x.val).drop (t+2)=hnnDataAfterBond e x.val ∧
    hnnWireGateIndex (hnnConfigurationData x.val) t=hnnPairGateIndex (x.val (bondLeft e),x.val (bondRight e)) := by
  let u := hnnDataBeforeBond e x.val
  let v := hnnDataAfterBond e x.val
  let b := (x.val (bondLeft e),x.val (bondRight e))
  let a₁ := b.1.qubitContent.getD false
  let a₂ := b.2.qubitContent.getD false
  have hu : u.length=t := (hnnDataBeforeBond_length e x).trans ht
  have hB (y : HNNPairBasis) (hy : hnnPairLabel y=HNNRule.gate.rewrite.fromPair ∨
      hnnPairLabel y=HNNRule.gate.rewrite.toPair) :
      hnnPairContent y=[y.1.qubitContent.getD false,y.2.qubitContent.getD false] := by
    revert y
    decide +kernel
  have hS : hnnConfigurationData x.val=(u++[a₁,a₂])++v :=
    (hnnConfigurationData_split x.val e).trans (congrArg (fun w => (u++w)++v) (hB b hPair))
  rw [hS,List.append_assoc]
  have hTake : (u++[a₁,a₂]++v).take t=u := by simp [← hu]
  have hDrop : (u++([a₁,a₂]++v)).drop (t+2)=v := by
    rw [← hu,List.drop_length_add_append]
    rfl
  have hFirst : (u++([a₁,a₂]++v))[t]?=some a₁ := by
    rw [List.getElem?_append_right (by omega),show t-u.length=0 by omega]
    rfl
  have hSecond : (u++([a₁,a₂]++v))[t+1]?=some a₂ := by
    rw [List.getElem?_append_right (by omega),show t+1-u.length=1 by omega]
    rfl
  refine ⟨?_,hDrop,?_⟩
  · simpa only [List.append_assoc] using hTake
  · apply Fin.ext
    change 2*((u++([a₁,a₂]++v))[t]?.getD false).toNat+
      ((u++([a₁,a₂]++v))[t+1]?.getD false).toNat=2*a₁.toNat+a₂.toNat
    rw [hFirst,hSecond]
    rfl

theorem hnnConfigurationTransition_adjacentGate {length : ℕ} (e : Fin (length-1))
    {c d : ℕ → HNNLabel} (G : Matrix (Fin 4) (Fin 4) ℂ) (t : ℕ)
    (hT : hnnDataCount c 0 e.val=t)
    (hC : (c (bondLeft e).val,c (bondRight e).val)=HNNRule.gate.rewrite.fromPair)
    (hD : (d (bondLeft e).val,d (bondRight e).val)=HNNRule.gate.rewrite.toPair)
    (hRest : ∀ j : HNNPairSpectator (bondLeft e) (bondRight e), d j.val.val=c j.val.val)
    (x : HNNConfigurationFiber length c) (y : HNNConfigurationFiber length d) :
    hnnConfigurationTransition (bondLeft e) (bondRight e) c d .gate G y x =
      hnnAdjacentWireGate G t (hnnConfigurationData y.val) (hnnConfigurationData x.val) := by
  have he : e.val+2≤length := by have := e.isLt; omega
  have hTd : hnnDataCount d 0 e.val=t := by
    rw [← hT]
    apply hnnDataCount_congr
    intro j _ hj
    let i : Fin length := ⟨j,by omega⟩
    exact congrArg HNNLabel.hasQubit (hRest ⟨i,fun h => (show j≠e.val by omega) (congrArg Fin.val h),
      fun h => (show j≠e.val+1 by omega) (congrArg Fin.val h)⟩)
  obtain ⟨hxa,hxb,hxi⟩ := hnnWireParts e x t hT
    (Or.inl ((Prod.ext (x.property _) (x.property _)).trans hC))
  obtain ⟨hya,hyb,hyi⟩ := hnnWireParts e y t hTd
    (Or.inr ((Prod.ext (y.property _) (y.property _)).trans hD))
  rw [hnnConfigurationTransition_ordered_gate e G hC hD hRest x y,
    hnnAdjacentWireGate,hxa,hxb,hxi,hya,hyb,hyi]

theorem hnnClockGateSweep_edge_adjacentGate {width rounds round : ℕ} (hw : 2≤width)
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ)
    (e : (hnnClockGraph width rounds hw).Edge) (t : ℕ)
    (ht : t%2=1) (hB : e.source.val=hnnGateSweepConfiguration width (2*width*round) t)
    (hA : HNNRule.gate.forwardApplicable width (2*width*rounds) e.source.val (2*width*round+t))
    (hR : e.target.val=hnnRewriteAt e.source.val (2*width*round+t) HNNRule.gate.rewrite.toPair)
    (x : HNNDataFiber width rounds e.source) (y : HNNDataFiber width rounds e.target) :
    hnnClockEdgeMatrix hw gate e y x =
      hnnAdjacentWireGate (gate ⟨2*width*round+t,by have := hA.1; omega⟩)
        (t/2) (hnnConfigurationData y.val) (hnnConfigurationData x.val) := by
  let i : Fin (2*width*rounds-1) := ⟨2*width*round+t,by have := hA.1; omega⟩
  unfold hnnClockEdgeMatrix
  rw [hnnPhysicalForwardMatrix_on_edge gate e.source e.target i .gate hA hR]
  apply hnnConfigurationTransition_adjacentGate i _ _
  · rw [hB]
    exact hnnGateSweep_data_address width (2*width*round) t ht
  · exact hA.2.2.1
  · rw [hR]
    exact Prod.ext (hnnRewriteAt_left _ _ _) (hnnRewriteAt_right _ _ _)
  · intro j
    rw [hR]
    exact hnnRewriteAt_other _ _ _ (fun h => j.property.1 (Fin.ext h)) (fun h => j.property.2 (Fin.ext h))

end QMA1D

import QMA1D.HNNWireGates
import QMA1D.ClockPathUnitaryCoordinates

/-! No-gate steps and identity gates preserve ordered data amplitudes. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem hnnClockEdgeMatrix_ordered_identity {width rounds : ℕ} (hw : 2≤width)
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ)
    (e : (hnnClockGraph width rounds hw).Edge) (i : Fin (2*width*rounds-1)) (r : HNNRule)
    (hA : r.forwardApplicable width (2*width*rounds) e.source.val i.val)
    (hR : e.target.val=hnnRewriteAt e.source.val i.val r.rewrite.toPair)
    (hI : r≠.gate ∨ gate i=1)
    (x : HNNDataFiber width rounds e.source) (y : HNNDataFiber width rounds e.target) :
    hnnClockEdgeMatrix hw gate e y x =
      if hnnConfigurationData y.val=hnnConfigurationData x.val then 1 else 0 := by
  unfold hnnClockEdgeMatrix
  rw [hnnPhysicalForwardMatrix_on_edge gate e.source e.target i r hA hR]
  have hD : (e.target.val (bondLeft i).val,e.target.val (bondRight i).val)=r.rewrite.toPair := by
    rw [hR]
    exact Prod.ext (hnnRewriteAt_left _ _ _) (hnnRewriteAt_right _ _ _)
  have hRest (j : HNNPairSpectator (bondLeft i) (bondRight i)) :
      e.target.val j.val.val=e.source.val j.val.val := by
    rw [hR]
    exact hnnRewriteAt_other _ _ _ (fun h => j.property.1 (Fin.ext h)) (fun h => j.property.2 (Fin.ext h))
  by_cases hg : r=.gate
  · subst r
    rw [hI.resolve_left (not_not_intro rfl)]
    exact hnnConfigurationTransition_identity_gate i hA.2.2.1 hD hRest x y
  · exact hnnConfigurationTransition_ordered_move i r hg _ hA.2.2.1 hD hRest x y

theorem hnnClockPath_identity_preserves_support {width rounds : ℕ} (hw : 2≤width)
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ)
    (hGate : ∀ i, (gate i)ᴴ*gate i=1) (s : (hnnClockGraph width rounds hw).PathStart)
    (t : ℕ) (ht : t≤(hnnClockGraph width rounds hw).pathEndIndex s.val)
    (w : EuclideanSpace ℂ (HNNDataFiber width rounds s.val)) (P : List Bool → Prop)
    (hSupport : ∀ x : HNNDataFiber width rounds s.val, P (hnnConfigurationData x.val) → w x=0)
    (hId : ∀ k (hk : k<t),
      let g := hnnClockGraph width rounds hw
      let e := g.componentEdge s ⟨k,hk.trans_le ht⟩
      ∀ (x : HNNDataFiber width rounds e.source) (y : HNNDataFiber width rounds e.target),
        hnnClockEdgeMatrix hw gate e y x=
          if hnnConfigurationData y.val=hnnConfigurationData x.val then 1 else 0) :
    ∀ x : HNNDataFiber width rounds ((hnnClockGraph width rounds hw).pathVertex s.val t),
      P (hnnConfigurationData x.val) →
        ((hnnClockGraph width rounds hw).pathPrefixUnitary s (hnnClockEdgeMatrix hw gate)
          (hnnClockEdgeMatrix_isometries hw gate hGate) t ht w) x=0 := by
  let g := hnnClockGraph width rounds hw
  let U := hnnClockEdgeMatrix hw gate
  let hU := hnnClockEdgeMatrix_isometries hw gate hGate
  induction t with
  | zero => exact hSupport
  | succ t ih =>
    let e := g.componentEdge s ⟨t,Nat.lt_of_succ_le ht⟩
    let v := g.pathPrefixUnitary s U hU t (Nat.le_of_succ_le ht) w
    intro x hP
    change (∑ y : HNNDataFiber width rounds e.source, U e x y*v y)=0
    apply Finset.sum_eq_zero
    intro y _
    have he := hId t (Nat.lt_succ_self t) y x
    change U e x y=_ at he
    rw [he]
    split
    next h =>
      have hY : P (hnnConfigurationData y.val) := h ▸ hP
      have hv : v y=0 := ih (Nat.le_of_succ_le ht) (fun k hk => hId k (hk.trans (Nat.lt_succ_self t))) y hY
      rw [hv,mul_zero]
    next _ => rw [zero_mul]

end QMA1D

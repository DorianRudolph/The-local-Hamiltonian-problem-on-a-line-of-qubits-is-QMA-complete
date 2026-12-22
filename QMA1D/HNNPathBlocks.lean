import QMA1D.HNNAllowedCoordinates

/-! The exact propagation matrix has only unitary couplings between consecutive path fibers. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

noncomputable section

attribute [local irreducible] hnnClockGraph ClockPathGraph.pathVertex ClockPathGraph.pathEndIndex

def hnnPathForwardBlock {width rounds : ℕ} (hw : 2 ≤ width)
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ)
    (s : (hnnClockGraph width rounds hw).PathStart) (t : ℕ) :
    let g := hnnClockGraph width rounds hw
    Matrix (HNNConfigurationFiber (2*width*rounds) (g.pathVertex s.val (t+1)).val)
      (HNNConfigurationFiber (2*width*rounds) (g.pathVertex s.val t).val) ℂ :=
  (hnnPhysicalForwardMatrix width (2*width*rounds) gate).submatrix Subtype.val Subtype.val

theorem hnnPhysicalForwardMatrix_edge_isometries {width rounds : ℕ}
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ)
    (hGate : ∀ i, (gate i)ᴴ*gate i=1)
    (a b : HNNAllowedClock width rounds) (hEdge : hnnClockStep a b) :
    let U := (hnnPhysicalForwardMatrix width (2*width*rounds) gate).submatrix
      (Subtype.val : HNNConfigurationFiber (2*width*rounds) b.val → HNNPhysicalBasis (2*width*rounds))
      (Subtype.val : HNNConfigurationFiber (2*width*rounds) a.val → HNNPhysicalBasis (2*width*rounds))
    Uᴴ*U=1 ∧ U*Uᴴ=1 := by
  obtain ⟨index,rule,hA,hR⟩ := hEdge
  let i : Fin (2*width*rounds-1) := ⟨index,by have := hA.1; omega⟩
  have hBlock := hnnPhysicalForwardMatrix_on_edge gate a b i rule hA hR
  dsimp only
  rw [hBlock, ← hnnPhysicalForwardHop_fiber]
  exact hnnClockStep_transition_isometries (gate i) (hGate i) hA hR

theorem hnnPathForwardBlock_isometries {width rounds : ℕ} (hw : 2 ≤ width)
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ)
    (hGate : ∀ i, (gate i)ᴴ*gate i=1) (s : (hnnClockGraph width rounds hw).PathStart) {t : ℕ}
    (ht : t<(hnnClockGraph width rounds hw).pathEndIndex s.val) :
    let U := hnnPathForwardBlock hw gate s t
    Uᴴ*U=1 ∧ U*Uᴴ=1 := by
  let g := hnnClockGraph width rounds hw
  let a := g.pathVertex s.val t
  let b := g.pathVertex s.val (t+1)
  have hEdge : hnnClockStep a b := (hnnClockGraph_next_iff hw a b).mp (g.pathVertex_next s.val t ht)
  unfold hnnPathForwardBlock
  exact hnnPhysicalForwardMatrix_edge_isometries gate hGate a b hEdge

theorem hnnPathForward_only_consecutive {width rounds : ℕ} (hw : 2 ≤ width)
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ)
    (s u : (hnnClockGraph width rounds hw).PathStart)
    (t : Fin ((hnnClockGraph width rounds hw).pathEndIndex s.val+1))
    (v : Fin ((hnnClockGraph width rounds hw).pathEndIndex u.val+1))
    (x : HNNConfigurationFiber (2*width*rounds) ((hnnClockGraph width rounds hw).pathVertex s.val t.val).val)
    (y : HNNConfigurationFiber (2*width*rounds) ((hnnClockGraph width rounds hw).pathVertex u.val v.val).val)
    (h : hnnPhysicalForwardMatrix width (2*width*rounds) gate y.val x.val≠0) : s=u ∧ v.val=t.val+1 := by
  let g := hnnClockGraph width rounds hw
  let a := g.pathVertex s.val t.val
  let b := g.pathVertex u.val v.val
  have hStep := hnnPhysicalForwardMatrix_nonzero_step gate a b x y h
  have hNe := (hnnClockGraph_next_iff hw a b).mpr hStep
  have hs := g.pathVertex_spec s.val t.val (Nat.le_of_lt_succ t.isLt)
  have hu := g.pathVertex_spec u.val v.val (Nat.le_of_lt_succ v.isLt)
  have hS := (g.path_component_iff s.property).mp ⟨t,hs⟩
  have hU := (g.path_component_iff u.property).mp ⟨v,hu⟩
  have hSU : s=u := Subtype.ext (hS.symm.trans (((g.forward_depth hNe).1).symm.trans hU))
  subst u
  refine ⟨rfl,g.component_index_unique hu ?_⟩
  rw [ClockPathGraph.follow,hs]
  exact hNe

theorem hnnPathDiagonal_at_clock {width rounds : ℕ} (hw : 2 ≤ width) (hr : 0<rounds)
    (s : (hnnClockGraph width rounds hw).PathStart) (t : ℕ)
    (x : HNNConfigurationFiber (2*width*rounds) ((hnnClockGraph width rounds hw).pathVertex s.val t).val) :
    hnnForwardDiagonalCount width (2*width*rounds) (hnnPhysicalLabel x.val) +
      hnnBackwardDiagonalCount width (2*width*rounds) (hnnPhysicalLabel x.val) =
      (if ((hnnClockGraph width rounds hw).pathVertex s.val t).val 0=.active then 0 else 1) +
      (if ((hnnClockGraph width rounds hw).pathVertex s.val t).val (2*width*rounds-1)=.active then 0 else 1) := by
  let a := (hnnClockGraph width rounds hw).pathVertex s.val t
  have hLocal := a.property.1
  have hF := hnnForwardDiagonalCount_exact (Nat.mul_pos (by omega : 0<width) hr)
    (by simpa only [Nat.mul_assoc] using hLocal)
  have hB := hnnBackwardDiagonalCount_exact hw hr hLocal
  rw [hnnPhysicalLabel_fiber a x,hB]
  rw [show hnnForwardDiagonalCount width (2*width*rounds) a.val =
    (if a.val (2*width*rounds-1)=.active then 0 else 1) by simpa only [Nat.mul_assoc] using hF,add_comm]

end
end QMA1D

import QMA1D.HNNPathBlocks
import QMA1D.ClockPathEnergy

/-! Exact propagation energy on the zero-forbidden-penalty subspace. -/

namespace QMA1D

open Matrix
open scoped Classical

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

noncomputable section

attribute [local irreducible] hnnClockGraph

abbrev HNNDataFiber (width rounds : ℕ) (c : HNNAllowedClock width rounds) :=
  HNNConfigurationFiber (2*width*rounds) c.val

def hnnAllowedFiberInclusion (width rounds : ℕ) :
    (Σ c : HNNAllowedClock width rounds, HNNDataFiber width rounds c) → HNNPhysicalBasis (2*width*rounds) :=
  fun x => x.2.val

theorem hnnAllowedFiberInclusion_injective (width rounds : ℕ) :
    Function.Injective (hnnAllowedFiberInclusion width rounds) := by
  intro x y h
  have he : (hnnAllowedPhysicalFiberEquiv width rounds).symm x =
      (hnnAllowedPhysicalFiberEquiv width rounds).symm y := Subtype.ext h
  exact (hnnAllowedPhysicalFiberEquiv width rounds).symm.injective he

def hnnClockEdgeMatrix {width rounds : ℕ} (hw : 2 ≤ width)
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ)
    (e : (hnnClockGraph width rounds hw).Edge) :
    Matrix (HNNDataFiber width rounds e.target) (HNNDataFiber width rounds e.source) ℂ :=
  (hnnPhysicalForwardMatrix width (2*width*rounds) gate).submatrix Subtype.val Subtype.val

theorem hnnClockEdgeMatrix_isometries {width rounds : ℕ} (hw : 2 ≤ width)
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ)
    (hGate : ∀ i, (gate i)ᴴ*gate i=1) (e : (hnnClockGraph width rounds hw).Edge) :
    (hnnClockEdgeMatrix hw gate e)ᴴ*hnnClockEdgeMatrix hw gate e=1 ∧
      hnnClockEdgeMatrix hw gate e*(hnnClockEdgeMatrix hw gate e)ᴴ=1 := by
  have h := (hnnClockGraph_next_iff hw e.source e.target).mp e.property
  unfold hnnClockEdgeMatrix
  exact hnnPhysicalForwardMatrix_edge_isometries gate hGate e.source e.target h

theorem hnnAllowedForward_eq {width rounds : ℕ} (hw : 2 ≤ width)
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ) :
    (hnnPhysicalForwardMatrix width (2*width*rounds) gate).submatrix
      (hnnAllowedFiberInclusion width rounds) (hnnAllowedFiberInclusion width rounds) =
      (hnnClockGraph width rounds hw).forwardBlocks (hnnClockEdgeMatrix hw gate) := by
  let g := hnnClockGraph width rounds hw
  ext ⟨b,y⟩ ⟨a,x⟩ : 1
  by_cases h : g.next a=some b
  · let e : g.Edge := ⟨(a,b),h⟩
    exact (g.forwardBlocks_at_edge (hnnClockEdgeMatrix hw gate) e y x).symm
  · rw [g.forwardBlocks_no_edge _ _ _ h]
    by_contra hn
    exact h ((hnnClockGraph_next_iff hw a b).mpr
      (hnnPhysicalForwardMatrix_nonzero_step gate a b x y hn))

def hnnInitialFree {width rounds : ℕ} (c : HNNAllowedClock width rounds) : Prop := c.val 0=.active

def hnnFinalFree {width rounds : ℕ} (c : HNNAllowedClock width rounds) : Prop :=
  c.val (2*width*rounds-1)=.active

theorem hnnAllowedPropagation_eq {width rounds : ℕ} (hw : 2 ≤ width) (hr : 0<rounds)
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ) :
    (hnnPhysicalPropagationMatrix width (2*width*rounds) gate).submatrix
      (hnnAllowedFiberInclusion width rounds) (hnnAllowedFiberInclusion width rounds) =
      (hnnClockGraph width rounds hw).pathPropagation (hnnClockEdgeMatrix hw gate) hnnInitialFree hnnFinalFree := by
  have hDiag (x : Σ c : HNNAllowedClock width rounds, HNNDataFiber width rounds c) :
      ((hnnForwardDiagonalCount width (2*width*rounds) (hnnPhysicalLabel x.2.val)+
        hnnBackwardDiagonalCount width (2*width*rounds) (hnnPhysicalLabel x.2.val) : ℕ) : ℂ) =
        (if hnnInitialFree x.1 then 0 else 1)+(if hnnFinalFree x.1 then 0 else 1) := by
    have hLocal := x.1.property.1
    have hF := hnnForwardDiagonalCount_exact (Nat.mul_pos (by omega : 0<width) hr)
      (by simpa only [Nat.mul_assoc] using hLocal)
    have hB := hnnBackwardDiagonalCount_exact hw hr hLocal
    rw [hnnPhysicalLabel_fiber x.1 x.2,Nat.cast_add,hB]
    rw [show hnnForwardDiagonalCount width (2*width*rounds) x.1.val =
      (if x.1.val (2*width*rounds-1)=.active then 0 else 1) by simpa only [Nat.mul_assoc] using hF]
    by_cases hI : hnnInitialFree x.1 <;> by_cases hO : hnnFinalFree x.1 <;>
      simp_all [hnnInitialFree,hnnFinalFree]
  let g := hnnClockGraph width rounds hw
  let f := hnnAllowedFiberInclusion width rounds
  let F := hnnPhysicalForwardMatrix width (2*width*rounds) gate
  let D := fun (a : HNNPhysicalBasis (2*width*rounds)) => ((hnnForwardDiagonalCount width (2*width*rounds) (hnnPhysicalLabel a) +
    hnnBackwardDiagonalCount width (2*width*rounds) (hnnPhysicalLabel a) : ℕ) : ℂ)
  have hBlock : F.submatrix f f = g.forwardBlocks (hnnClockEdgeMatrix hw gate) := hnnAllowedForward_eq hw gate
  have hAdj : Fᴴ.submatrix f f = (g.forwardBlocks (hnnClockEdgeMatrix hw gate))ᴴ :=
    (Matrix.conjTranspose_submatrix F f f).symm.trans (congrArg Matrix.conjTranspose hBlock)
  have hD : (Matrix.diagonal D).submatrix f f =
      Matrix.diagonal (fun x => (if hnnInitialFree x.1 then (0:ℂ) else 1)+(if hnnFinalFree x.1 then 0 else 1)) := by
    rw [Matrix.submatrix_diagonal D f (hnnAllowedFiberInclusion_injective width rounds)]
    exact congrArg Matrix.diagonal (funext hDiag)
  change (Matrix.diagonal D - (F+Fᴴ)).submatrix f f =
    Matrix.diagonal _ - (g.forwardBlocks (hnnClockEdgeMatrix hw gate)+(g.forwardBlocks (hnnClockEdgeMatrix hw gate))ᴴ)
  calc
    _ = (Matrix.diagonal D).submatrix f f - (F.submatrix f f+Fᴴ.submatrix f f) := rfl
    _ = _ := congrArg₂ (·-·) hD (congrArg₂ (·+·) hBlock hAdj)

theorem hnnAllowedPropagation_energy {width rounds : ℕ} (hw : 2 ≤ width) (hr : 0<rounds)
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ)
    (hGate : ∀ i, (gate i)ᴴ*gate i=1)
    (v : (Σ c : HNNAllowedClock width rounds, HNNDataFiber width rounds c) → ℂ) :
    let g := hnnClockGraph width rounds hw
    rayleigh ((hnnPhysicalPropagationMatrix width (2*width*rounds) gate).submatrix
      (hnnAllowedFiberInclusion width rounds) (hnnAllowedFiberInclusion width rounds)) v =
      (∑ e : g.Edge, vecNormSq ((fun j => v ⟨e.target,j⟩) -
        (hnnClockEdgeMatrix hw gate e).mulVec (fun i => v ⟨e.source,i⟩))) +
      ∑ a, g.stubDiagonal hnnInitialFree hnnFinalFree a * vecNormSq (fun i : HNNDataFiber width rounds a => v ⟨a,i⟩) := by
  dsimp only
  rw [hnnAllowedPropagation_eq hw hr]
  exact (hnnClockGraph width rounds hw).pathPropagation_rayleigh
    (hnnClockEdgeMatrix hw gate) (fun e => (hnnClockEdgeMatrix_isometries hw gate hGate e).1)
    hnnInitialFree hnnFinalFree (hnnClockGraph_prev_none_at_initial hw hr)
    (hnnClockGraph_next_none_at_final hw) v

end
end QMA1D

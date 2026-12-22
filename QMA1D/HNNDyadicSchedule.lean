import QMA1D.DyadicQuantumGates
import QMA1D.HNNWireScheduleProgram

/-! Dyadic and exact matrices share the executable physical gate schedule. -/

namespace QMA1D

open Matrix
open scoped Kronecker

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- The gate descriptions stay finite throughout construction of the physical schedule. -/
abbrev FiniteAdjacentCircuit (width : ℕ) := List (Fin (width-1) × CircuitAdjacentGate)

def hnnDyadicGateSchedule {width : ℕ} (g : FiniteAdjacentCircuit width) (bits : ℕ)
    (i : Fin (2*width*(g.length+1)-1)) : Matrix (Fin 4) (Fin 4) GaussianRat :=
  ((hnnWireGateSlot width g i.val).map (dyadicCircuitAdjacentGate bits)).getD 1

noncomputable section

def hnnExactAdjacentCircuit {width : ℕ} (g : FiniteAdjacentCircuit width) :
    List (Fin (width-1) × Matrix (Fin 4) (Fin 4) ℂ) := g.map (Prod.map id circuitAdjacentGate)

theorem hnnExactAdjacentCircuit_length {width : ℕ} (g : FiniteAdjacentCircuit width) :
    (hnnExactAdjacentCircuit g).length=g.length := by simp [hnnExactAdjacentCircuit]

def hnnAlgebraicGateSchedule {width : ℕ} (g : FiniteAdjacentCircuit width)
    (i : Fin (2*width*(g.length+1)-1)) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((hnnWireGateSlot width g i.val).map circuitAdjacentGate).getD 1

theorem hnnAlgebraicGateSchedule_isometry {width : ℕ} (g : FiniteAdjacentCircuit width)
    (i : Fin (2*width*(g.length+1)-1)) :
    (hnnAlgebraicGateSchedule g i)ᴴ*hnnAlgebraicGateSchedule g i=1 := by
  cases h : hnnWireGateSlot width g i.val <;>
    simp [hnnAlgebraicGateSchedule,h,circuitAdjacentGate_isometry]

theorem hnnAlgebraicGateSchedule_first {width : ℕ} (g : FiniteAdjacentCircuit width)
    (i : Fin (2*width*(g.length+1)-1)) (h : i.val<2*width) : hnnAlgebraicGateSchedule g i=1 := by
  rw [hnnAlgebraicGateSchedule,hnnWireGateSlot_first _ _ _ h]
  rfl

private theorem hnnWireGateSlot_map {width : ℕ} {a b : Type*} (f : a → b)
    (g : List (Fin (width-1) × a)) (i : ℕ) :
    hnnWireGateSlot width (g.map (Prod.map id f)) i=(hnnWireGateSlot width g i).map f := by
  simp only [hnnWireGateSlot]
  split
  · rfl
  · rw [List.getElem?_map]
    rcases h : g[i/(2*width)-1]? with _|⟨j,x⟩
    · rfl
    · by_cases hk : i%(2*width)=2*j.val+1 <;> simp [hk]

theorem hnnAlgebraicGateSchedule_exact {width : ℕ} (g : FiniteAdjacentCircuit width)
    (i : Fin (2*width*(g.length+1)-1)) :
    hnnAlgebraicGateSchedule g i = hnnScheduledGateMatrix (hnnExactAdjacentCircuit g)
      (Fin.cast (by rw [hnnExactAdjacentCircuit_length]) i) := by
  simp only [hnnAlgebraicGateSchedule,hnnScheduledGateMatrix,hnnExactAdjacentCircuit,
    hnnWireGateSlot_map]
  rfl

theorem dyadicCircuitAdjacentGate_entry_error (p : ℕ) (g : CircuitAdjacentGate) (i j : Fin 4) :
    ‖gaussianRatComplex (dyadicCircuitAdjacentGate p g i j)-circuitAdjacentGate g i j‖≤2/(2 : ℝ)^p := by
  let u := (finProdFinEquiv (m := 2) (n := 2)).symm i
  let v := (finProdFinEquiv (m := 2) (n := 2)).symm j
  cases g with
  | left a =>
    simp only [dyadicCircuitAdjacentGate,circuitAdjacentGate,Matrix.reindex_apply,Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply,map_mul,Matrix.one_apply]
    by_cases h : u.2=v.2
    · have h' : ((finProdFinEquiv (m := 2) (n := 2)).symm i).2=
        ((finProdFinEquiv (m := 2) (n := 2)).symm j).2 := h
      simpa only [h',ite_true,map_one,mul_one] using dyadicCircuitSingleGate_entry_error p a u.1 v.1
    · have h' : ((finProdFinEquiv (m := 2) (n := 2)).symm i).2≠
        ((finProdFinEquiv (m := 2) (n := 2)).symm j).2 := h
      simp only [h',ite_false,map_zero,mul_zero,sub_self,norm_zero]
      positivity
  | right a =>
    simp only [dyadicCircuitAdjacentGate,circuitAdjacentGate,Matrix.reindex_apply,Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply,map_mul,Matrix.one_apply]
    by_cases h : u.1=v.1
    · have h' : ((finProdFinEquiv (m := 2) (n := 2)).symm i).1=
        ((finProdFinEquiv (m := 2) (n := 2)).symm j).1 := h
      simpa only [h',ite_true,map_one,one_mul] using dyadicCircuitSingleGate_entry_error p a u.2 v.2
    · have h' : ((finProdFinEquiv (m := 2) (n := 2)).symm i).1≠
        ((finProdFinEquiv (m := 2) (n := 2)).symm j).1 := h
      simp only [h',ite_false,map_zero,zero_mul,sub_self,norm_zero]
      positivity
  | cnot =>
    have he : gaussianRatComplex (dyadicCircuitAdjacentGate p .cnot i j)=circuitAdjacentGate .cnot i j := by
      fin_cases i <;> fin_cases j <;> first | exact map_zero _ | exact map_one _
    rw [he,sub_self,norm_zero]
    positivity
  | swap =>
    have he : gaussianRatComplex (dyadicCircuitAdjacentGate p .swap i j)=circuitAdjacentGate .swap i j := by
      fin_cases i <;> fin_cases j <;> first | exact map_zero _ | exact map_one _
    rw [he,sub_self,norm_zero]
    positivity

theorem hnnDyadicGateSchedule_error {width : ℕ} (g : FiniteAdjacentCircuit width) (p : ℕ)
    (i : Fin (2*width*(g.length+1)-1)) (x y : Fin 4) :
    ‖gaussianRatComplex (hnnDyadicGateSchedule g p i x y)-hnnAlgebraicGateSchedule g i x y‖≤2/(2 : ℝ)^p := by
  cases h : hnnWireGateSlot width g i.val with
  | none =>
    simp only [hnnDyadicGateSchedule,hnnAlgebraicGateSchedule,h,Option.map_none,Option.getD_none,Matrix.one_apply]
    split <;> simp only [map_one,map_zero,sub_self,norm_zero] <;> positivity
  | some a => exact (by simpa only [hnnDyadicGateSchedule,hnnAlgebraicGateSchedule,h,Option.map_some,Option.getD_some]
      using dyadicCircuitAdjacentGate_entry_error p a x y)

end
end QMA1D

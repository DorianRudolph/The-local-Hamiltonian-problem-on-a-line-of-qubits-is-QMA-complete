import QMA1D.XYZReadoutCircuitSemantics

/-! A one-wire XYZ readout gate changes amplitudes only along its own wire. -/

namespace QMA1D

open Matrix

private theorem xyzSingleReadoutGate_entry {n : ℕ} (i : Fin n) (g : CircuitSingleGate)
    (x y : SpinConfig 2 n) :
    xyzSingleReadoutGate (i,g) x y =
      if y=Function.update x i (y i) then circuitSingleGate g (x i) (y i) else 0 := by
  classical
  rw [xyzSingleReadoutGate,siteTensor_apply,Fintype.prod_eq_mul_prod_subtype_ne _ i,if_pos rfl]
  have h (j : {j // j≠i}) :
      (if j.val=i then circuitSingleGate g else 1) (x j.val) (y j.val) =
        if x j.val=y j.val then 1 else 0 := by simp [j.property,Matrix.one_apply]
  simp only [h,Fintype.prod_ite_zero,Finset.prod_const_one,mul_ite,mul_one,mul_zero]
  congr 1
  apply propext
  constructor
  · intro h
    funext j
    by_cases hj : j=i
    · subst j
      simp only [Function.update_self]
    · rw [Function.update_of_ne hj]
      exact (h ⟨j,hj⟩).symm
  · intro hy j
    have hh := congrFun hy j.val
    simpa only [Function.update_of_ne j.property,eq_comm] using hh

theorem xyzSingleReadoutGate_action {n : ℕ} (i : Fin n) (g : CircuitSingleGate)
    (v : SpinConfig 2 n → ℂ) (z : SpinConfig 2 n) :
    (xyzSingleReadoutGate (i,g) *ᵥ v) z =
      ∑ b : Fin 2, circuitSingleGate g (z i) b * v (Function.update z i b) := by
  classical
  have he (y : SpinConfig 2 n) :
      xyzSingleReadoutGate (i,g) z y * v y =
        ∑ b : Fin 2, if y=Function.update z i b then circuitSingleGate g (z i) b * v y else 0 := by
    rw [xyzSingleReadoutGate_entry,ite_mul,zero_mul]
    rw [Finset.sum_eq_single (y i)]
    · intro b _ hb
      exact ite_eq_right (fun h => hb (by have he := congrFun h i; simpa using he.symm))
    · simp
  simp only [Matrix.mulVec,dotProduct,he]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => by simp

end QMA1D

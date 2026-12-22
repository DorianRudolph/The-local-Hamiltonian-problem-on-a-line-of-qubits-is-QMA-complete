import QMA1D.PauliMeasurement
import QMA1D.DyadicQuantumGates

/-! The local Pauli bases use the same finite gate alphabet as the verification circuits. -/

namespace QMA1D

open Matrix

def pauliBasisGates : PauliAxis → List CircuitSingleGate
  | .X => [.hadamard]
  | .Y => [.hadamard,.phase,.phase]
  | .Z => []

noncomputable section

def singleWireCircuitMatrix (gates : List CircuitSingleGate) : Matrix (Fin 2) (Fin 2) ℂ :=
  gates.foldl (fun V g => circuitSingleGate g*V) 1

private theorem pauliBasis_root :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)=(Real.sqrt (1/2) : ℂ) := by
  rw [← Real.sqrt_inv,inv_eq_one_div]

private theorem circuitPhase_square :
    circuitSingleGate .phase*circuitSingleGate .phase=Matrix.diagonal ![(1 : ℂ),Complex.I] := by
  let s : ℂ := (Real.sqrt (1/2) : ℂ)
  have he : circuitSingleGate .phase=(!![1,0;0,s+s*Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) := rfl
  have hs : s^2=(1/2 : ℂ) := by
    change ((Real.sqrt (1/2) : ℝ) : ℂ)^2=_
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num),Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  have hi : (s+s*Complex.I)*(s+s*Complex.I)=Complex.I := by
    calc
      _ = s^2*(1+2*Complex.I+Complex.I^2) := by ring
      _ = _ := by rw [hs,Complex.I_sq]; ring
  rw [he]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,hi]

theorem pauliBasisGates_exact (a : PauliAxis) :
    singleWireCircuitMatrix (pauliBasisGates a)=pauliMeasurementBasis a := by
  let s : ℂ := (Real.sqrt (1/2) : ℂ)
  have he : circuitSingleGate .hadamard=(!![s,s;s,-s] : Matrix (Fin 2) (Fin 2) ℂ) := rfl
  cases a
  · simp only [pauliBasisGates,singleWireCircuitMatrix,List.foldl_cons,List.foldl_nil,Matrix.mul_one,he]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [pauliMeasurementBasis,pauliX,s] <;> exact (Complex.ofReal_inv (Real.sqrt 2)).symm
  · simp only [pauliBasisGates,singleWireCircuitMatrix,List.foldl_cons,List.foldl_nil,Matrix.mul_one,← Matrix.mul_assoc,
      circuitPhase_square,he]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [pauliMeasurementBasis,Matrix.mul_apply,Fin.sum_univ_two,s,pauliBasis_root] <;>
      exact (Complex.ofReal_inv (Real.sqrt 2)).symm
  · rfl

theorem pauliBasisGates_length (a : PauliAxis) : (pauliBasisGates a).length≤3 := by
  cases a <;> decide

end
end QMA1D

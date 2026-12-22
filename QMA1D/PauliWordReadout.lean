import QMA1D.PauliWordNorm
import QMA1D.PauliMeasurementGates

/-! In the product measurement basis, accepting a signed Pauli outcome is a parity test. -/

namespace QMA1D

open Matrix

def pauliReadoutCount {n : ℕ} (a : Fin n → Option PauliAxis) (x : SpinConfig 2 n) : ℕ :=
  ∑ j, if (a j).isSome then (x j).val else 0

def pauliReadoutAccepts {n : ℕ} (a : Fin n → Option PauliAxis) (negative : Bool) (x : SpinConfig 2 n) : Bool :=
  decide (Even (pauliReadoutCount a x)) == negative

noncomputable section

def pauliWordReadoutBasis {n : ℕ} (a : Fin n → Option PauliAxis) : Matrix (SpinConfig 2 n) (SpinConfig 2 n) ℂ :=
  siteTensor (fun j => (a j).elim 1 pauliMeasurementBasis)

def pauliReadoutDiagonal {n : ℕ} (a : Fin n → Option PauliAxis) (negative : Bool) :
    Matrix (SpinConfig 2 n) (SpinConfig 2 n) ℂ :=
  Matrix.diagonal (fun x => if pauliReadoutAccepts a negative x then 1 else 0)

private theorem pauliZFactor_entry (a : Option PauliAxis) (i j : Fin 2) :
    localPauliFactor (a.map (fun _ => PauliAxis.Z)) i j = if i=j then (-1 : ℂ)^(if a.isSome then i.val else 0) else 0 := by
  cases a <;> fin_cases i <;> fin_cases j <;> norm_num [localPauliFactor,pauliMat,pauliZ,Matrix.one_apply]

theorem pauliWordZ_diagonal {n : ℕ} (a : Fin n → Option PauliAxis) :
    pauliWord (fun j => (a j).map (fun _ => .Z)) = Matrix.diagonal (fun x => (-1 : ℂ)^(pauliReadoutCount a x)) := by
  ext x y : 1
  simp only [pauliWord,siteTensor_apply,pauliZFactor_entry]
  by_cases h : x=y
  · subst y
    simp only [ite_true,Matrix.diagonal_apply_eq,pauliReadoutCount,Finset.prod_pow_eq_pow_sum]
  · rw [Matrix.diagonal_apply_ne _ h]
    have hn : ∃ j, x j≠y j := by simpa only [funext_iff,not_forall] using h
    obtain ⟨j,hj⟩ := hn
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

theorem pauliReadoutDiagonal_exact {n : ℕ} (a : Fin n → Option PauliAxis) (negative : Bool) :
    pauliReadoutDiagonal a negative = signedPauliTest (if negative then -1 else 1)
      (pauliWord (fun j => (a j).map (fun _ => .Z))) := by
  rw [pauliWordZ_diagonal]
  ext x y : 1
  by_cases h : x=y
  · subst y
    simp only [pauliReadoutDiagonal,signedPauliTest,Matrix.diagonal_apply_eq,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply_eq,neg_one_pow_eq_ite,pauliReadoutAccepts,smul_eq_mul]
    cases negative <;> by_cases he : Even (pauliReadoutCount a x) <;> norm_num [he]
  · simp [pauliReadoutDiagonal,signedPauliTest,Matrix.one_apply,Matrix.diagonal_apply_ne _ h,h]

theorem pauliWordReadoutBasis_isometry {n : ℕ} (a : Fin n → Option PauliAxis) :
    (pauliWordReadoutBasis a)ᴴ*pauliWordReadoutBasis a=1 := by
  apply siteTensor_isometry
  intro j
  cases h : a j
  · simp
  · exact pauliMeasurementBasis_isometry _

theorem pauliWordReadout_exact {n : ℕ} (a : Fin n → Option PauliAxis) (negative : Bool) :
    pauliWordReadoutBasis a*pauliReadoutDiagonal a negative*(pauliWordReadoutBasis a)ᴴ=
      signedPauliTest (if negative then -1 else 1) (pauliWord a) := by
  rw [pauliReadoutDiagonal_exact,signedPauliTest_basis _ _ (pauliWordReadoutBasis_isometry a)]
  congr 1
  simp only [pauliWordReadoutBasis,pauliWord,siteTensor_conjTranspose,siteTensor_mul]
  congr 1
  funext j
  cases h : a j
  · simp [localPauliFactor]
  · exact pauliMeasurementBasis_conjugate _

end
end QMA1D

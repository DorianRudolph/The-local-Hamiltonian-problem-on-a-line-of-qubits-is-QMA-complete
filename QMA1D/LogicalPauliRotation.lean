import QMA1D.ReferenceCoreCounterfields

/-! Rotating the logical source preserves the unit bound on the new exchange entries. -/

namespace QMA1D

open Matrix

noncomputable section

/-- Single-qubit unitary conjugation applied to a Pauli matrix. -/
def rotatedLogicalPauli (U : Matrix (Fin 2) (Fin 2) ℂ) (b : PauliAxis) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  U * pauliMat b * Uᴴ

/-- Real matrix of the rotation in the three traceless Pauli coordinates. -/
def logicalPauliRotation (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix PauliAxis PauliAxis ℝ :=
  fun a b => (corePauliCoordinate a (rotatedLogicalPauli U b)).re

private theorem pauliRotation_coordinate_pauli (a b : PauliAxis) :
    corePauliCoordinate a (pauliMat b) = if a = b then 1 else 0 := by
  cases a <;> cases b <;>
    norm_num [corePauliCoordinate, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
      pauliMat, pauliX, pauliY, pauliZ, Complex.I_sq]

private theorem rotatedLogicalPauli_hermitian (U : Matrix (Fin 2) (Fin 2) ℂ) (a : PauliAxis) :
    (rotatedLogicalPauli U a).IsHermitian := by
  simp only [Matrix.IsHermitian, rotatedLogicalPauli, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, (pauliMat_isHermitian a).eq, Matrix.mul_assoc]

theorem rotatedLogicalPauli_expansion (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : Uᴴ * U = 1) (a : PauliAxis) :
    rotatedLogicalPauli U a =
      ∑ b : PauliAxis, (logicalPauliRotation U b a : ℂ) • pauliMat b := by
  have ht : (rotatedLogicalPauli U a).trace = 0 := by
    rw [rotatedLogicalPauli, Matrix.trace_mul_cycle, hU, Matrix.one_mul]
    cases a <;> norm_num [pauliMat, pauliX, pauliY, pauliZ, Matrix.trace, Fin.sum_univ_two]
  have h := response_core_pauli_decomposition (rotatedLogicalPauli U a)
  simpa only [logicalPauliRotation, response_core_pauli_real (rotatedLogicalPauli_hermitian U a),
    ht, zero_div, zero_smul, zero_add] using h.symm

private theorem rotatedLogicalPauli_trace_product (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : Uᴴ * U = 1) (a b : PauliAxis) :
    (rotatedLogicalPauli U a * rotatedLogicalPauli U b).trace =
      (pauliMat a * pauliMat b).trace := by
  have h : rotatedLogicalPauli U a * rotatedLogicalPauli U b =
      U * (pauliMat a * (Uᴴ * U) * pauliMat b) * Uᴴ := by
    simp only [rotatedLogicalPauli, Matrix.mul_assoc]
  rw [h, hU, Matrix.mul_one, Matrix.trace_mul_cycle, hU, Matrix.one_mul]

theorem logicalPauliRotation_orthogonal (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : Uᴴ * U = 1) : (logicalPauliRotation U)ᵀ * logicalPauliRotation U = 1 := by
  ext a b : 1
  let R := logicalPauliRotation U
  let A := rotatedLogicalPauli U a
  let B := rotatedLogicalPauli U b
  change (∑ j, R j a * R j b) = (1 : Matrix PauliAxis PauliAxis ℝ) a b
  apply Complex.ofReal_injective
  calc
    _ = ∑ j : PauliAxis, (R j a : ℂ) * corePauliCoordinate j B := by
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, R, B, logicalPauliRotation,
        response_core_pauli_real (rotatedLogicalPauli_hermitian U b)]
    _ = (A * B).trace / 2 := by
      rw [show A = ∑ j : PauliAxis, (R j a : ℂ) • pauliMat j from rotatedLogicalPauli_expansion U hU a]
      simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
        Finset.sum_div, corePauliCoordinate, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, mul_div_assoc]
    _ = _ := by
      rw [show (A * B).trace = (pauliMat a * pauliMat b).trace from
        rotatedLogicalPauli_trace_product U hU a b]
      change corePauliCoordinate a (pauliMat b) = _
      rw [pauliRotation_coordinate_pauli, Matrix.one_apply]
      split_ifs <;> simp

/-- Each interaction coefficient after rotating the same logical frame on both sites remains
in ([-1,1]) when the three original diagonal coefficients do. -/
theorem logicalPauliRotation_exchange_bound (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : Uᴴ * U = 1) (J : PauliAxis → ℝ) (hJ : ∀ i, |J i| ≤ 1) (a b : PauliAxis) :
    |∑ i : PauliAxis, J i * logicalPauliRotation U a i * logicalPauliRotation U b i| ≤ 1 := by
  let R := logicalPauliRotation U
  have hR : R * Rᵀ = 1 := mul_eq_one_comm.mp (logicalPauliRotation_orthogonal U hU)
  have hRow (a : PauliAxis) : (∑ i : PauliAxis, (R a i)^2) = 1 := by
    have h := congrArg (fun M : Matrix PauliAxis PauliAxis ℝ => M a a) hR
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, pow_two, Matrix.one_apply_eq] using h
  calc
    _ ≤ ∑ i : PauliAxis, |J i * R a i * R b i| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun i : PauliAxis => J i * R a i * R b i)
    _ ≤ ∑ i : PauliAxis, |R a i| * |R b i| := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_mul, mul_assoc]
      exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hJ i)
    _ ≤ Real.sqrt (∑ i : PauliAxis, |R a i|^2) * Real.sqrt (∑ i : PauliAxis, |R b i|^2) :=
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
    _ = _ := by simp only [sq_abs, hRow, Real.sqrt_one, mul_one]

end

end QMA1D

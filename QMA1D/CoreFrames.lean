import QMA1D.SiteBoundary
import Mathlib.Tactic.LinearCombination

/-! The local unitary and bond identities used to rotate the physical core. -/

namespace QMA1D

open Matrix Complex
open scoped Kronecker

noncomputable section

/-- The uniform direction of the physical core endpoint fields. -/
def coreEndpointDirection : Matrix (Fin 2) (Fin 2) ℂ := pauliX + pauliY + pauliZ

private def coreRotationRaw : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.sqrt 3 : ℂ) + 1, 1 - I; -(1 + I), (Real.sqrt 3 : ℂ) + 1]

private def coreRotationWeight : ℝ := 6 + 2 * Real.sqrt 3

private def coreRotationScale : ℝ := (Real.sqrt coreRotationWeight)⁻¹

/-- A single-qubit rotation taking the uniform endpoint direction to Z. -/
def coreUniformRotation : Matrix (Fin 2) (Fin 2) ℂ :=
  (coreRotationScale : ℂ) • coreRotationRaw

private theorem coreRotation_scale_identity :
    ((coreRotationScale : ℂ) * (coreRotationScale : ℂ)) * (coreRotationWeight : ℂ) = 1 := by
  have hw : 0 < coreRotationWeight := by unfold coreRotationWeight; positivity
  have h : coreRotationScale ^ 2 * coreRotationWeight = 1 := by
    rw [coreRotationScale, inv_pow, Real.sq_sqrt hw.le, inv_mul_cancel₀ hw.ne']
  rw [← pow_two]
  exact_mod_cast h

private theorem coreRotationRaw_adjoint_mul :
    coreRotationRawᴴ * coreRotationRaw = (coreRotationWeight : ℂ) • 1 := by
  have hs : ((Real.sqrt 3 : ℂ) ^ 2) = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [coreRotationRaw, coreRotationWeight, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.one_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.star_def] <;>
    ring_nf <;> simp only [hs, Complex.I_sq] <;> ring

theorem coreUniformRotation_adjoint_mul : coreUniformRotationᴴ * coreUniformRotation = 1 := by
  simp only [coreUniformRotation, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, coreRotationRaw_adjoint_mul]
  rw [smul_smul, smul_smul, coreRotation_scale_identity, one_smul]

theorem coreUniformRotation_mul_adjoint : coreUniformRotation * coreUniformRotationᴴ = 1 :=
  mul_eq_one_comm.mp coreUniformRotation_adjoint_mul

private theorem coreRotationRaw_intertwine :
    coreRotationRaw * coreEndpointDirection = (Real.sqrt 3 : ℂ) • (pauliZ * coreRotationRaw) := by
  have hs : ((Real.sqrt 3 : ℂ) ^ 2) = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [coreRotationRaw, coreEndpointDirection, pauliX, pauliY, pauliZ, Matrix.mul_apply,
      Matrix.smul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp only [hs, Complex.I_sq] <;> ring

/-- Rotating the physical endpoint field gives the diagonal field in the sector calculation. -/
theorem coreUniformRotation_conjugates :
    coreUniformRotation * coreEndpointDirection * coreUniformRotationᴴ = (Real.sqrt 3 : ℂ) • pauliZ := by
  have h : coreUniformRotation * coreEndpointDirection =
      (Real.sqrt 3 : ℂ) • (pauliZ * coreUniformRotation) := by
    simp only [coreUniformRotation, Matrix.smul_mul, Matrix.mul_smul, coreRotationRaw_intertwine,
      smul_smul, mul_comm]
  rw [h, Matrix.smul_mul, Matrix.mul_assoc, coreUniformRotation_mul_adjoint, Matrix.mul_one]

/-- The bond matrix of the physical core. -/
def coreSignedBond : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  pauliX ⊗ₖ pauliX + pauliY ⊗ₖ pauliY - pauliZ ⊗ₖ pauliZ

/-- The isotropic ferromagnetic bond matrix in the rotated frame. -/
def coreIsotropicBond : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  -(pauliX ⊗ₖ pauliX + pauliY ⊗ₖ pauliY + pauliZ ⊗ₖ pauliZ)

theorem coreZGauge_unitary : pauliZᴴ * pauliZ = 1 := by
  rw [pauliZ_hermitian.eq]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pauliZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem coreZGauge_bond_left :
    matrixPullback (pauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) coreSignedBond = coreIsotropicBond := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [matrixPullback, coreSignedBond, coreIsotropicBond, pauliX, pauliY, pauliZ,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kronecker_apply,
      Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.star_def, Complex.I_sq]

theorem coreZGauge_bond_right :
    matrixPullback ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZ) coreSignedBond = coreIsotropicBond := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [matrixPullback, coreSignedBond, coreIsotropicBond, pauliX, pauliY, pauliZ,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kronecker_apply,
      Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.star_def, Complex.I_sq]

private def corePairSwap : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun i j => if i.swap = j then 1 else 0

private theorem coreIsotropicBond_eq_swap : coreIsotropicBond = 1 - (2 : ℂ) • corePairSwap := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [coreIsotropicBond, corePairSwap, pauliX, pauliY, pauliZ,
      Matrix.kronecker_apply, Matrix.one_apply, Complex.I_sq]

private theorem corePairSwap_commutes (U : Matrix (Fin 2) (Fin 2) ℂ) :
    corePairSwap * (U ⊗ₖ U) = (U ⊗ₖ U) * corePairSwap := by
  ext i j
  have hs (k : Fin 2 × Fin 2) : k.swap = j ↔ k = j.swap := by
    constructor <;> intro h <;> simpa using congrArg Prod.swap h
  simp only [Matrix.mul_apply, corePairSwap, hs, ite_mul, mul_ite, mul_zero, zero_mul,
    one_mul, mul_one, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact mul_comm _ _

/-- A uniform single-qubit basis change preserves the isotropic exchange. -/
theorem coreIsotropicBond_invariant (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ * U = 1) :
    matrixPullback (U ⊗ₖ U) coreIsotropicBond = coreIsotropicBond := by
  have h : (U ⊗ₖ U)ᴴ * (U ⊗ₖ U) = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU, Matrix.one_kronecker_one]
  rw [coreIsotropicBond_eq_swap, map_sub, map_smul]
  have hOne : matrixPullback (U ⊗ₖ U) 1 = 1 := by
    change (U ⊗ₖ U)ᴴ * 1 * (U ⊗ₖ U) = 1
    rw [Matrix.mul_one, h]
  have hSwap : matrixPullback (U ⊗ₖ U) corePairSwap = corePairSwap := by
    change (U ⊗ₖ U)ᴴ * corePairSwap * (U ⊗ₖ U) = corePairSwap
    rw [Matrix.mul_assoc, corePairSwap_commutes, ← Matrix.mul_assoc, h, Matrix.one_mul]
  rw [hOne, hSwap]

end
end QMA1D

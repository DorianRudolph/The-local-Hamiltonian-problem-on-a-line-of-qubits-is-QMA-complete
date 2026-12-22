import QMA1D.LocalEnergyTest
import QMA1D.SitePairPullback

/-! One- and two-spin Pauli measurements implement the local energy test. -/

namespace QMA1D

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

private def measurementRoot : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

private theorem measurementRoot_sq : measurementRoot^2 = (1 / 2 : ℂ) := by
  have h : ((Real.sqrt 2)⁻¹)^2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^2 = (1 / 2 : ℂ)
  rw [← Complex.ofReal_pow, h, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]

private theorem measurementRoot_star : (starRingEnd ℂ) measurementRoot = measurementRoot := Complex.conj_ofReal _

/-- Columns are the ordered positive and negative eigenvectors for the selected Pauli. -/
def pauliMeasurementBasis : PauliAxis → Matrix (Fin 2) (Fin 2) ℂ
  | .X => measurementRoot • pauliX + Matrix.diagonal ![measurementRoot, -measurementRoot]
  | .Y => !![measurementRoot, measurementRoot; Complex.I * measurementRoot, -Complex.I * measurementRoot]
  | .Z => 1

theorem pauliMeasurementBasis_isometry (a : PauliAxis) :
    (pauliMeasurementBasis a)ᴴ * pauliMeasurementBasis a = 1 := by
  cases a <;> ext i j : 1 <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMeasurementBasis, pauliX, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fin.sum_univ_two, measurementRoot_star] <;>
    ring_nf <;> norm_num [measurementRoot_sq, Complex.I_sq]

theorem pauliMeasurementBasis_conjugate (a : PauliAxis) :
    pauliMeasurementBasis a * pauliZ * (pauliMeasurementBasis a)ᴴ = pauliMat a := by
  cases a <;> ext i j : 1 <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMeasurementBasis, pauliMat, pauliX, pauliY, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, Fin.sum_univ_two, measurementRoot_star] <;>
    ring_nf <;> norm_num [measurementRoot_sq, Complex.I_sq] <;> ring

/-- Accepting the negative outcome of a signed Pauli is a projective test. -/
def signedPauliTest {ι : Type*} [DecidableEq ι] (s : ℝ) (P : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((1 / 2 : ℝ) : ℂ) • 1 - ((s / 2 : ℝ) : ℂ) • P

theorem signedPauliTest_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U P : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (s : ℝ) :
    U * signedPauliTest s P * Uᴴ = signedPauliTest s (U * P * Uᴴ) := by
  have hUU : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  simp only [signedPauliTest, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hUU]

theorem oneSpinPauliTest_basis (a : PauliAxis) (s : ℝ) :
    let U := pauliMeasurementBasis a
    U * signedPauliTest s pauliZ * Uᴴ = signedPauliTest s (pauliMat a) := by
  intro U
  rw [signedPauliTest_basis U pauliZ (pauliMeasurementBasis_isometry a), pauliMeasurementBasis_conjugate]

/-- A two-spin Pauli product is measured by one basis change on each spin followed by
the parity of their two computational-basis outcomes. -/
theorem twoSpinPauliTest_basis (a b : PauliAxis) (s : ℝ) :
    let U := pauliMeasurementBasis a ⊗ₖ pauliMeasurementBasis b
    U * signedPauliTest s (pauliZ ⊗ₖ pauliZ) * Uᴴ = signedPauliTest s (pauliMat a ⊗ₖ pauliMat b) := by
  intro U
  have hU : Uᴴ * U = 1 := by
    dsimp only [U]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, pauliMeasurementBasis_isometry,
      pauliMeasurementBasis_isometry, Matrix.one_kronecker_one]
  rw [signedPauliTest_basis U _ hU]
  dsimp only [U]
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    pauliMeasurementBasis_conjugate, pauliMeasurementBasis_conjugate]

end

end QMA1D

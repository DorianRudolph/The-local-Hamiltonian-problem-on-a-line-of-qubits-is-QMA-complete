import QMA1D.FixedExchange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! The exact sector decomposition of the three-qubit core in its rotated basis. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

/-- The two polarized states, the one-excitation sector, and the two-excitation sector. -/
abbrev RotatedCoreSector := Fin 2 ⊕ (Fin 3 ⊕ Fin 3)

/-- Computational configurations in the order used by the sector blocks. -/
def rotatedCoreConfig : RotatedCoreSector → SpinConfig 2 3
  | .inl a => fun _ => a
  | .inr (.inl a) => fun q => if q = a then 1 else 0
  | .inr (.inr a) => fun q => if q = a.rev then 0 else 1

/-- Use reverse-and-flip order in the two-excitation sector. -/
def rotatedCoreBasis : RotatedCoreSector ≃ SpinConfig 2 3 :=
  Equiv.ofBijective rotatedCoreConfig (by decide)

/-- The isotropic ferromagnetic core with the rotated endpoint fields. -/
def rotatedCoreXYZ : XYZChain 3 where
  scalar := 0
  exchange _ _ := -1
  field q a :=
    if a = .Z then
      if q = 0 then Real.sqrt 3 else if q = 2 then -Real.sqrt 3 else 0
    else 0

/-- Two polarized levels and two identical one-excitation blocks. -/
def rotatedCoreBlocks : Matrix RotatedCoreSector RotatedCoreSector ℂ :=
  Matrix.fromBlocks ((-2 : ℂ) • 1) 0 0
    (Matrix.fromBlocks (rotatedCoreBlock.map Complex.ofReal) 0 0 (rotatedCoreBlock.map Complex.ofReal))

private theorem sum_pauliAxes {A : Type*} [AddCommMonoid A] (f : PauliAxis → A) :
    (∑ a, f a) = f .X + (f .Y + f .Z) := by
  change (∑ a ∈ ({.X, .Y, .Z} : Finset PauliAxis), f a) = _
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]

private theorem sum_core_bonds {A : Type*} [AddCommMonoid A] (f : Fin (3 - 1) → A) :
    (∑ e, f e) = f 0 + f 1 := Fin.sum_univ_two f

set_option maxHeartbeats 1500000 in
/-- The computational-basis Hamiltonian becomes the paper's block matrix in the sector basis. -/
theorem rotatedCoreXYZ_sector_blocks :
    Matrix.reindex (rotatedCoreBasis.trans (spinBasis 2 3)).symm
      (rotatedCoreBasis.trans (spinBasis 2 3)).symm rotatedCoreXYZ.toMatrix = rotatedCoreBlocks := by
  ext i j
  change rotatedCoreXYZ.toMatrix (spinBasis 2 3 (rotatedCoreConfig i)) (spinBasis 2 3 (rotatedCoreConfig j)) = _
  simp only [XYZChain.toMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.add_apply, Matrix.smul_apply, sum_core_bonds, Fin.sum_univ_three, sum_pauliAxes]
  rcases i with i | i | i <;> rcases j with j | j | j <;> fin_cases i <;> fin_cases j <;>
    norm_num [rotatedCoreXYZ, rotatedCoreBlocks, rotatedCoreBlock, rotatedCoreConfig, pauliMat, pauliX,
      pauliY, pauliZ, embedBond, embedSite, localMatrix, Matrix.of_apply, Matrix.one_apply,
      Matrix.kronecker_apply, Finset.mem_insert, Finset.mem_singleton, bondLeft, bondRight, Fin.forall_fin_succ,
      Fin.rev, smul_eq_mul] <;> ring

private theorem singleExcitation_charpoly_eval (x : ℝ) :
    (rotatedCoreBlock.map Complex.ofReal).charpoly.eval (x : ℂ) = (coreCubic x : ℂ) := by
  have hScalar : Matrix.scalar (Fin 3) x = x • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.scalar, h]
  have hReal : rotatedCoreBlock.charpoly.eval x = coreCubic x := by
    rw [Matrix.eval_charpoly, hScalar, rotatedCoreBlock_det]
  change (rotatedCoreBlock.map Complex.ofRealHom).charpoly.eval (Complex.ofRealHom x) = _
  rw [Matrix.charpoly_map, Polynomial.eval_map_apply, hReal]
  rfl

private theorem polarized_charpoly_eval (x : ℂ) :
    ((-2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).charpoly.eval x = (x + 2) ^ 2 := by
  have h : (-2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal (fun _ => -2) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, Matrix.diagonal_apply, hij]
  rw [h, Matrix.charpoly_diagonal, Fin.prod_univ_two]
  simp [pow_two]

/-- The two polarized levels contribute `(x + 2)^2` and the two
excitation sectors contribute the square of the core cubic. -/
theorem rotatedCoreXYZ_charpoly_eval (x : ℝ) :
    rotatedCoreXYZ.toMatrix.charpoly.eval (x : ℂ) = (((x + 2) ^ 2 * coreCubic x ^ 2 : ℝ) : ℂ) := by
  have h := Matrix.charpoly_reindex (rotatedCoreBasis.trans (spinBasis 2 3)).symm rotatedCoreXYZ.toMatrix
  rw [rotatedCoreXYZ_sector_blocks] at h
  rw [← h, rotatedCoreBlocks, Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_fromBlocks_zero₂₁]
  simp only [Polynomial.eval_mul, polarized_charpoly_eval, singleExcitation_charpoly_eval,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat, pow_two]

end
end QMA1D

import QMA1D.CoreFrames
import Mathlib.Analysis.Matrix.Order

/-! Local penalties in the fixed-exchange mediator reference Hamiltonian. -/

namespace QMA1D

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

/-- The projectors onto the positive and negative eigenspaces of a Pauli matrix. -/
def referenceAxisProjector (a : PauliAxis) (positive : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + (if positive then (1 : ℂ) else -1) • pauliMat a)

abbrev referencePlus (a : PauliAxis) := referenceAxisProjector a true
abbrev referenceMinus (a : PauliAxis) := referenceAxisProjector a false

theorem referenceAxisProjector_adjoint_mul (a : PauliAxis) (positive : Bool) :
    (referenceAxisProjector a positive)ᴴ * referenceAxisProjector a positive =
      referenceAxisProjector a positive := by
  ext i j
  cases a <;> cases positive <;> fin_cases i <;> fin_cases j <;>
    norm_num [referenceAxisProjector, pauliMat, pauliX, pauliY, pauliZ, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.smul_apply, Fin.sum_univ_two,
      Complex.star_def, Complex.I_sq, map_ofNat] <;> ring_nf <;> norm_num [Complex.I_sq]

theorem referenceAxisProjector_posSemidef (a : PauliAxis) (positive : Bool) :
    (referenceAxisProjector a positive).PosSemidef := by
  rw [← referenceAxisProjector_adjoint_mul a positive]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem referenceMinus_mul_plus (a : PauliAxis) : referenceMinus a * referencePlus a = 0 := by
  ext i j
  cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [referenceAxisProjector, pauliMat, pauliX, pauliY, pauliZ, Matrix.mul_apply,
      Matrix.one_apply, Matrix.smul_apply, Fin.sum_univ_two, Complex.I_sq] <;>
    ring_nf <;> simp [Complex.I_sq]

/-- The isotropic pair penalty, with its zero energy on the triplet. -/
def referencePairPenalty : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := 1 + coreIsotropicBond

private def referenceSingletColumn : Matrix (Fin 2 × Fin 2) (Fin 1) ℂ :=
  fun i _ => if i = (0, 1) then 1 else if i = (1, 0) then -1 else 0

theorem referencePairPenalty_posSemidef : referencePairPenalty.PosSemidef := by
  have h : referencePairPenalty = (2 : ℝ) • (referenceSingletColumn * referenceSingletColumnᴴ) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [referencePairPenalty, coreIsotropicBond, referenceSingletColumn, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.kronecker_apply,
        Fin.sum_univ_one, pauliX, pauliY, pauliZ, Complex.star_def, Complex.I_sq]
  rw [h]
  exact (Matrix.posSemidef_self_mul_conjTranspose _).smul (by norm_num : (0 : ℝ) ≤ 2)

theorem referencePairPenalty_vacuum (a : PauliAxis) :
    referencePairPenalty * (referencePlus a ⊗ₖ referencePlus a) = 0 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  cases a <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [referencePairPenalty, coreIsotropicBond, referenceAxisProjector, Matrix.mul_apply,
      Matrix.one_apply, Matrix.smul_apply, Matrix.kronecker_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, pauliMat, pauliX, pauliY, pauliZ, Complex.I_sq] <;>
    ring_nf <;> simp [Complex.I_sq]

/-- A turn between two differently oriented mediator pairs, before the pins are included. -/
def referenceTurn (a b : PauliAxis) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  -(pauliMat a ⊗ₖ pauliMat a) - (pauliMat b ⊗ₖ pauliMat b) +
    (pauliMat b ⊗ₖ 1) + (1 ⊗ₖ pauliMat a)

/-- Attach the two interior pin terms to the turn bond. -/
def referencePinnedTurn (a b : PauliAxis) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  referenceTurn a b + ((1 - pauliMat a) ⊗ₖ 1) + (1 ⊗ₖ (1 - pauliMat b))

theorem referencePinnedTurn_eq (a b : PauliAxis) :
    referencePinnedTurn a b =
      (4 : ℝ) • (referencePlus b ⊗ₖ referenceMinus b) +
        (4 : ℝ) • (referenceMinus a ⊗ₖ referencePlus a) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  norm_num [referencePinnedTurn, referenceTurn, referenceAxisProjector, Matrix.kronecker_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] <;> ring

theorem referencePinnedTurn_posSemidef (a b : PauliAxis) : (referencePinnedTurn a b).PosSemidef := by
  rw [referencePinnedTurn_eq]
  have h : (0 : ℝ) ≤ 4 := by norm_num
  exact ((referenceAxisProjector_posSemidef b true).kronecker (referenceAxisProjector_posSemidef b false)).smul h |>.add
    (((referenceAxisProjector_posSemidef a false).kronecker (referenceAxisProjector_posSemidef a true)).smul h)

theorem referencePinnedTurn_vacuum (a b : PauliAxis) :
    referencePinnedTurn a b * (referencePlus a ⊗ₖ referencePlus b) = 0 := by
  rw [referencePinnedTurn_eq, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, referenceMinus_mul_plus, referenceMinus_mul_plus]
  simp

end
end QMA1D

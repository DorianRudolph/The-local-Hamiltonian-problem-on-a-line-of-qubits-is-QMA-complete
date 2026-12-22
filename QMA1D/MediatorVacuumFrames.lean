import QMA1D.MediatorReferenceTerms

/-! Local basis changes for the mediator's positive-axis vacua. -/

namespace QMA1D

open Matrix Complex
open scoped Kronecker

noncomputable section

/-- The two columns are the positive and negative eigenvectors for the specified axis. -/
def mediatorAxisFrame : PauliAxis → Matrix (Fin 2) (Fin 2) ℂ
  | .Z => 1
  | .X => ((Real.sqrt 2 : ℂ) / 2) • !![1, 1; 1, -1]
  | .Y => ((Real.sqrt 2 : ℂ) / 2) • !![1, 1; I, -I]

private theorem mediatorFrame_sqrt_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

theorem mediatorAxisFrame_adjoint_mul (a : PauliAxis) :
    (mediatorAxisFrame a)ᴴ * mediatorAxisFrame a = 1 := by
  ext i j
  cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [mediatorAxisFrame, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.one_apply, Fin.sum_univ_two, Complex.star_def, map_ofNat] <;>
    ring_nf <;> simp only [mediatorFrame_sqrt_sq, Complex.I_sq] <;> ring

/-- The Pauli matrices expressed in each site's vacuum frame. -/
def mediatorFramePauli : PauliAxis → PauliAxis → Matrix (Fin 2) (Fin 2) ℂ
  | .Z, b => pauliMat b
  | .X, .X => pauliZ
  | .X, .Y => -pauliY
  | .X, .Z => pauliX
  | .Y, .X => pauliY
  | .Y, .Y => pauliZ
  | .Y, .Z => pauliX

set_option maxHeartbeats 2000000 in
theorem mediatorAxisFrame_pauli (a b : PauliAxis) :
    matrixPullback (mediatorAxisFrame a) (pauliMat b) = mediatorFramePauli a b := by
  ext i j
  cases a <;> cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [matrixPullback, mediatorAxisFrame, mediatorFramePauli, pauliMat, pauliX, pauliY,
      pauliZ, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply,
      Fin.sum_univ_two, Complex.star_def, map_ofNat] <;>
    ring_nf <;> simp only [mediatorFrame_sqrt_sq, Complex.I_sq] <;> ring

theorem mediatorAxisFrame_one (a : PauliAxis) : matrixPullback (mediatorAxisFrame a) 1 = 1 := by
  change (mediatorAxisFrame a)ᴴ * 1 * mediatorAxisFrame a = 1
  rw [Matrix.mul_one, mediatorAxisFrame_adjoint_mul]

theorem mediatorAxisFrame_projector (a b : PauliAxis) (positive : Bool) :
    matrixPullback (mediatorAxisFrame a) (referenceAxisProjector b positive) =
      (1 / 2 : ℂ) • (1 + (if positive then (1 : ℂ) else -1) • mediatorFramePauli a b) := by
  cases positive <;> simp [referenceAxisProjector, mediatorAxisFrame_pauli, mediatorAxisFrame_one]

theorem mediatorAxisFrame_sameAxis (a : PauliAxis) :
    mediatorFramePauli a a = pauliZ := by cases a <;> rfl

/-- The unitary takes X to Z, Y to X, and Z to Y under conjugation. -/
def mediatorAxisCycle : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • !![1 + I, 1 + I; -1 + I, 1 - I]

def mediatorCycleAxis : PauliAxis → PauliAxis
  | .X => .Z
  | .Y => .X
  | .Z => .Y

theorem mediatorAxisCycle_adjoint_mul : mediatorAxisCycleᴴ * mediatorAxisCycle = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [mediatorAxisCycle, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.one_apply, Fin.sum_univ_two, Complex.star_def, map_ofNat] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> ring

set_option maxHeartbeats 2000000 in
theorem mediatorAxisCycle_pauli (a : PauliAxis) :
    matrixPullback mediatorAxisCycle (pauliMat (mediatorCycleAxis a)) = pauliMat a := by
  have hi : I ^ (3 : ℕ) = -I := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, Complex.I_sq, neg_one_mul]
  ext i j
  cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [matrixPullback, mediatorAxisCycle, mediatorCycleAxis, pauliMat, pauliX, pauliY,
      pauliZ, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply,
      Fin.sum_univ_two, Complex.star_def, map_ofNat] <;>
    ring_nf <;> (try simp only [hi, Complex.I_sq]) <;> ring

theorem mediatorAxisCycle_projector (a : PauliAxis) (positive : Bool) :
    matrixPullback mediatorAxisCycle (referenceAxisProjector (mediatorCycleAxis a) positive) =
      referenceAxisProjector a positive := by
  have hOne : matrixPullback mediatorAxisCycle (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    change mediatorAxisCycleᴴ * 1 * mediatorAxisCycle = 1
    rw [Matrix.mul_one, mediatorAxisCycle_adjoint_mul]
  cases positive <;> simp [referenceAxisProjector, hOne, mediatorAxisCycle_pauli]

theorem mediatorAxisCycle_pinnedTurn (a b : PauliAxis) :
    matrixPullback (mediatorAxisCycle ⊗ₖ mediatorAxisCycle)
      (referencePinnedTurn (mediatorCycleAxis a) (mediatorCycleAxis b)) = referencePinnedTurn a b := by
  simp only [referencePinnedTurn_eq, RCLike.real_smul_eq_coe_smul (K := ℂ), map_add, map_smul,
    matrixPullback_kronecker, mediatorAxisCycle_projector]

end
end QMA1D

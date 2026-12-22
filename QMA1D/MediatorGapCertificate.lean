import QMA1D.MediatorGapData
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Tactic.NormNum

/-! The exact gap certificate for the Z–X–Y reference window in vacuum coordinates. -/

namespace QMA1D

open Matrix Complex
open scoped ComplexOrder

noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def sixBitBasis : Fin 64 ≃ SpinConfig 2 6 :=
  Equiv.ofBijective sixBitState (by decide +kernel)

def mediatorLocalComplex (A : Matrix (Fin 4) (Fin 4) GaussianInt) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (A.map GaussianInt.toComplex).submatrix mediatorPairIndex mediatorPairIndex

theorem mediatorWindowEmbed_toComplex (e : Fin 5) (A : Matrix (Fin 4) (Fin 4) GaussianInt) :
    (mediatorWindowEmbed e A).map GaussianInt.toComplex =
      (embedBond e (mediatorLocalComplex A)).submatrix sixBitBasis sixBitBasis := by
  ext i j
  simp only [mediatorWindowEmbed, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
    embedBond, localMatrix, Finset.mem_insert, Finset.mem_singleton, not_or, and_imp,
    sixBitBasis, Equiv.ofBijective_apply, mediatorLocalComplex]
  split_ifs <;> simp

private theorem mediatorLocalComplex_hermitian {A : Matrix (Fin 4) (Fin 4) GaussianInt}
    (h : A.IsHermitian) : (mediatorLocalComplex A).IsHermitian := by
  apply IsHermitian.submatrix
  ext i j
  have he := congrArg GaussianInt.toComplex (congrFun (congrFun h i) j)
  change ((star (A j i) : GaussianInt) : ℂ) = (A i j : ℂ) at he
  simpa only [Matrix.conjTranspose_apply, Matrix.map_apply, GaussianInt.toComplex_star,
    ← Complex.star_def] using he

private theorem mediatorWindowEmbed_toComplex_hermitian (e : Fin 5)
    {A : Matrix (Fin 4) (Fin 4) GaussianInt} (h : A.IsHermitian) :
    ((mediatorWindowEmbed e A).map GaussianInt.toComplex).IsHermitian := by
  rw [mediatorWindowEmbed_toComplex]
  apply IsHermitian.submatrix
  exact localMatrix_isHermitian _ _ (mediatorLocalComplex_hermitian h)

/-- The six-spin window in the product-vacuum basis. -/
def mediatorWindowVacuumBasis : Matrix (Fin 64) (Fin 64) ℂ :=
  mediatorWindowTable.map GaussianInt.toComplex

/-- The window after the vacuum row and column have been removed. -/
def mediatorWindowPerp : Matrix (Fin 63) (Fin 63) ℂ :=
  mediatorWindowPerpTable.map GaussianInt.toComplex

private theorem mediatorWindowVacuumBasis_hermitian : mediatorWindowVacuumBasis.IsHermitian := by
  have hp : mediatorPairTable.IsHermitian := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have hz : mediatorZXTable.IsHermitian := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have hx : mediatorXYTable.IsHermitian := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  unfold mediatorWindowVacuumBasis
  simp only [mediatorWindowTable, Matrix.map_add _ GaussianInt.toComplex.map_add]
  exact (mediatorWindowEmbed_toComplex_hermitian 0 hp |>.add
    (mediatorWindowEmbed_toComplex_hermitian 1 hz) |>.add
    (mediatorWindowEmbed_toComplex_hermitian 2 hp) |>.add
    (mediatorWindowEmbed_toComplex_hermitian 3 hx) |>.add
    (mediatorWindowEmbed_toComplex_hermitian 4 hp))

private theorem mediatorWindowPerp_hermitian : mediatorWindowPerp.IsHermitian :=
  mediatorWindowVacuumBasis_hermitian.submatrix Fin.succ

private def certificateFactor : Matrix (Fin 63) (Fin 63) ℂ :=
  mediatorGapFactor.map GaussianInt.toComplex

private def certificateRemainder : Matrix (Fin 63) (Fin 63) ℂ :=
  mediatorGapRemainder.map GaussianInt.toComplex

private theorem certificateRemainder_eq :
    certificateRemainder =
      (8388608 : ℝ) • mediatorWindowPerp - (1310720 : ℝ) • (1 : Matrix (Fin 63) (Fin 63) ℂ) -
        certificateFactor * certificateFactorᴴ := by
  ext i j
  simp only [certificateRemainder, mediatorGapRemainder_apply, Matrix.map_apply, map_sub,
    map_mul, map_ofNat, apply_ite, map_zero, map_sum, GaussianInt.toComplex_star,
    Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, Matrix.one_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.star_def, certificateFactor, mediatorWindowPerp]
  split_ifs <;> push_cast <;> ring

private theorem complex_norm_le_components (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  conv_lhs => rw [← Complex.re_add_im z]
  simpa only [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Real.norm_eq_abs]
    using norm_add_le (z.re : ℂ) (z.im * I)

/-- A Hermitian matrix with nonnegative row-dominant diagonal is positive semidefinite. -/
private theorem posSemidef_of_row_dominant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (h : ∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ≤ (A i i).re) : A.PosSemidef := by
  refine hA.posSemidef_iff_eigenvalues_nonneg.mpr fun i => ?_
  change 0 ≤ hA.eigenvalues i
  have hEigen : Module.End.HasEigenvalue (Matrix.toLin' A) (hA.eigenvalues i : ℂ) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := ⇑(hA.eigenvectorBasis i))
      (Module.End.hasEigenvector_iff.mpr ⟨?_, ?_⟩)
    · rw [Module.End.mem_eigenspace_iff]
      funext j
      change (A *ᵥ ⇑(hA.eigenvectorBasis i)) j =
        (hA.eigenvalues i : ℂ) * hA.eigenvectorBasis i j
      have he := congrFun (hA.mulVec_eigenvectorBasis i) j
      change (A *ᵥ ⇑(hA.eigenvectorBasis i)) j =
        hA.eigenvalues i • hA.eigenvectorBasis i j at he
      simpa only [Complex.real_smul] using he
    · exact (WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero i)
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hEigen
  rw [Metric.mem_closedBall, dist_eq_norm] at hk
  have hre := (Complex.abs_re_le_norm ((hA.eigenvalues i : ℂ) - A k k)).trans (hk.trans (h k))
  simp only [Complex.sub_re, Complex.ofReal_re] at hre
  linarith [neg_abs_le (hA.eigenvalues i - (A k k).re)]

private theorem certificateRemainder_posSemidef : certificateRemainder.PosSemidef := by
  apply posSemidef_of_row_dominant
  · rw [certificateRemainder_eq]
    exact ((mediatorWindowPerp_hermitian.smul (by simp)).sub
      (Matrix.PosSemidef.one.smul (by norm_num) |>.isHermitian)).sub
      (Matrix.posSemidef_self_mul_conjTranspose certificateFactor).isHermitian
  · intro i
    apply (Finset.sum_le_sum fun j _ => complex_norm_le_components (certificateRemainder i j)).trans
    unfold certificateRemainder
    simp only [Matrix.map_apply, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
    exact_mod_cast mediatorGapRemainder_dominance i

/-- The non-vacuum block of the exact six-spin mediator window has energy at least 5/32. -/
theorem mediatorWindowPerp_gap :
    (mediatorWindowPerp - (5 / 32 : ℝ) • (1 : Matrix (Fin 63) (Fin 63) ℂ)).PosSemidef := by
  have h := (certificateRemainder_posSemidef.add
    (Matrix.posSemidef_self_mul_conjTranspose certificateFactor)).smul
      (show 0 ≤ (1 / 8388608 : ℝ) by norm_num)
  rw [certificateRemainder_eq, sub_add_cancel] at h
  convert h using 1
  rw [smul_sub, smul_smul, smul_smul]
  norm_num

/-- The coordinate projector onto the all-positive six-spin vacuum. -/
def mediatorVacuumCoordinate : Matrix (Fin 64) (Fin 64) ℂ := Matrix.single 0 0 1

private theorem mediatorWindowVacuumBasis_zero_row (j : Fin 64) :
    mediatorWindowVacuumBasis 0 j = 0 := by
  have zeroEmbed (e : Fin 5) (A : Matrix (Fin 4) (Fin 4) GaussianInt)
      (h : ∀ k, A 0 k = 0) : mediatorWindowEmbed e A 0 j = 0 := by
    change (if _ then _ else _) = _
    split_ifs with hSpectator
    · have h0 (q : Fin 6) : sixBitState 0 q = 0 := by
        apply Fin.ext
        simp [sixBitState]
      simp [h0, show mediatorPairIndex (0, 0) = 0 from rfl, h]
    · rfl
  have hp (k) : mediatorPairTable 0 k = 0 := by fin_cases k <;> decide
  have hz (k) : mediatorZXTable 0 k = 0 := by fin_cases k <;> decide
  have hx (k) : mediatorXYTable 0 k = 0 := by fin_cases k <;> decide
  simp [mediatorWindowVacuumBasis, mediatorWindowTable, zeroEmbed, hp, hz, hx]

private theorem mediatorWindowVacuumBasis_zero_col (i : Fin 64) :
    mediatorWindowVacuumBasis i 0 = 0 := by
  have h := congrFun (congrFun mediatorWindowVacuumBasis_hermitian i) 0
  rwa [Matrix.conjTranspose_apply, mediatorWindowVacuumBasis_zero_row, star_zero, eq_comm] at h

/-- Energy above the vacuum, including the zero row and column in the full matrix. -/
theorem mediatorWindowVacuumBasis_gap :
    (mediatorWindowVacuumBasis -
      (5 / 32 : ℝ) • (1 - mediatorVacuumCoordinate)).PosSemidef := by
  let A := mediatorWindowVacuumBasis - (5 / 32 : ℝ) • (1 - mediatorVacuumCoordinate)
  have hv : mediatorVacuumCoordinate.IsHermitian := by
    ext i j
    simp [mediatorVacuumCoordinate, Matrix.single_apply, and_comm]
  have hA : A.IsHermitian :=
    mediatorWindowVacuumBasis_hermitian.sub
      ((Matrix.isHermitian_one.sub hv).smul (show IsSelfAdjoint (5 / 32 : ℝ) from rfl))
  have hrow (j : Fin 64) : A 0 j = 0 := by
    simp [A, mediatorWindowVacuumBasis_zero_row, mediatorVacuumCoordinate, Matrix.single_apply,
      Matrix.one_apply]
  have hcol (i : Fin 64) : A i 0 = 0 := by
    simp [A, mediatorWindowVacuumBasis_zero_col, mediatorVacuumCoordinate, Matrix.single_apply,
      Matrix.one_apply, eq_comm]
  have hsub (i j : Fin 63) :
      A i.succ j.succ = (mediatorWindowPerp - (5 / 32 : ℝ) • 1) i j := by
    simp [A, mediatorWindowVacuumBasis, mediatorWindowPerp, mediatorWindowPerpTable,
      mediatorVacuumCoordinate, Matrix.one_apply, eq_comm]
  change A.PosSemidef
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA (fun x => ?_)
  have hpos := mediatorWindowPerp_gap.dotProduct_mulVec_nonneg (fun i => x i.succ)
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply] at hpos
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ (n := 63), hrow, hcol, hsub,
    Pi.star_apply, zero_mul, mul_zero, Finset.sum_const_zero, zero_add]
  exact hpos

end
end QMA1D

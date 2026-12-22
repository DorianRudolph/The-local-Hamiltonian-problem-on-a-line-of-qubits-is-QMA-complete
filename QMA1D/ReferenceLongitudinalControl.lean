import QMA1D.ReferenceCoreCounterfields
import Mathlib.Analysis.Matrix.Spectrum

/-! A fixed logical basis change aligns each variable input Z field with the physical core Z control. -/

namespace QMA1D

open Matrix

noncomputable section

private theorem longitudinal_pauli_coordinate (a b : PauliAxis) :
    corePauliCoordinate a (pauliMat b) = if a = b then 1 else 0 := by
  cases a <;> cases b <;>
    norm_num [corePauliCoordinate, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
      pauliMat, pauliX, pauliY, pauliZ, Complex.I_sq]

private theorem referenceCore_z_original_nonscalar (z : ℂ) :
    matrixPullback responseCoreEncoding (referenceCoreControl .Z) ≠ z • 1 := by
  intro hScalar
  let F := physicalCoreFieldMatrix coreGroundLevel
  obtain ⟨ν, hPhys⟩ := physicalCoreControl_compress coreGroundLevel .Z
  have h : z • (1 : Matrix (Fin 2) (Fin 2) ℂ) = (ν : ℂ) • 1 + ∑ b, (F b .Z : ℂ) • pauliMat b :=
    hScalar.symm.trans ((referenceCoreControl_pullback .Z).trans hPhys)
  have hOne (a : PauliAxis) : corePauliCoordinate a 1 = 0 := by
    change (pauliMat a * 1).trace / 2 = 0
    rw [Matrix.mul_one]
    cases a <;> norm_num [pauliMat, pauliX, pauliY, pauliZ, Matrix.trace, Fin.sum_univ_two]
  have hColumn (a : PauliAxis) : F a .Z = 0 := by
    have hc := congrArg (corePauliCoordinate a) h
    simp only [map_add, map_smul, map_sum, hOne, smul_zero, zero_add,
      longitudinal_pauli_coordinate, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hc
    exact Complex.ofReal_eq_zero.mp hc.symm
  let e : PauliAxis → ℝ := Pi.single PauliAxis.Z 1
  have he : F.mulVec e = F.mulVec 0 := by
    dsimp only [e]
    rw [Matrix.mulVec_single_one, Matrix.mulVec_zero]
    exact funext hColumn
  have hz : e = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr coreGroundFieldMatrix_isUnit) he
  have hh := congrFun hz PauliAxis.Z
  simpa [e] using hh

/-- The calibrated logical action of the single physical Z field is nonscalar. -/
theorem referenceCore_z_nonscalar (z : ℂ) :
    matrixPullback referenceCalibratedCore (referenceCoreControl .Z) ≠ z • 1 := by
  intro h
  let U := referenceCoreCalibrationChange
  let Q := referenceCoreControl .Z
  let W := responseCoreEncoding
  have hU : U * Uᴴ = 1 := mul_eq_one_comm.mp referenceCoreCalibrationChange_isometry
  have hChange := matrixPullback_comp W U Q
  rw [referenceCoreCalibrationChange_encoding] at hChange
  change matrixPullback referenceCalibratedCore Q = z • 1 at h
  have hOld : matrixPullback W Q = z • 1 := by
    calc
      _ = matrixPullback Uᴴ (matrixPullback U (matrixPullback W Q)) := by
        rw [matrixPullback_comp, hU]
        change _ = (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * matrixPullback W Q * 1
        rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      _ = matrixPullback Uᴴ (z • 1) := by rw [hChange, h]
      _ = _ := by
        rw [map_smul, matrixPullback_eq_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_one, hU]
  exact referenceCore_z_original_nonscalar z hOld

/-- Diagonalize a nonscalar Hermitian qubit field as a scalar plus a nonzero rotated Z field. -/
private theorem qubit_field_axis {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) (hScalar : ∀ c : ℂ, A ≠ c • 1) :
    ∃ (U : Matrix (Fin 2) (Fin 2) ℂ) (μ κ : ℝ), Uᴴ * U = 1 ∧ κ ≠ 0 ∧
      A = (μ : ℂ) • 1 + (κ : ℂ) • (U * pauliZ * Uᴴ) := by
  let U : Matrix (Fin 2) (Fin 2) ℂ := hA.eigenvectorUnitary
  let a := hA.eigenvalues 0
  let b := hA.eigenvalues 1
  let μ : ℝ := (a + b) / 2
  let κ : ℝ := (a - b) / 2
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hDiag : Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) =
      (μ : ℂ) • 1 + (κ : ℂ) • pauliZ := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [μ, κ, a, b, pauliZ, Matrix.diagonal_apply, Matrix.one_apply,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_sub] <;> ring
  have hSpec : A = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Uᴴ := by
    exact hA.spectral_theorem
  have hForm : A = (μ : ℂ) • 1 + (κ : ℂ) • (U * pauliZ * Uᴴ) := by
    rw [hSpec, hDiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, hU']
  have hκ : κ ≠ 0 := by
    intro hz
    exact hScalar μ (by simpa only [hz, Complex.ofReal_zero, zero_smul, add_zero] using hForm)
  exact ⟨U, μ, κ, hU, hκ, hForm⟩

/-- The single physical Z control provides an exact variable longitudinal field after a fixed logical rotation. -/
theorem referenceCore_z_logical_axis :
    ∃ (U : Matrix (Fin 2) (Fin 2) ℂ) (μ κ : ℝ), Uᴴ * U = 1 ∧ κ ≠ 0 ∧
      ∀ u : ℝ, matrixPullback referenceCalibratedCore (((u / κ : ℝ) : ℂ) • referenceCoreControl .Z) =
        ((u * μ / κ : ℝ) : ℂ) • 1 + (u : ℂ) • (U * pauliZ * Uᴴ) := by
  have hCtrl : (referenceCoreControl .Z).IsHermitian := by
    let c := spinBasis 2 3
    have h : referenceCoreControl .Z = embedSite (d := 2) (n := 3) 0 pauliZ := by
      change Matrix.reindex c.symm c.symm
        (Matrix.reindex c c (embedSite (d := 2) (n := 3) 0 pauliZ)) = _
      exact (Matrix.reindex c c).symm_apply_apply _
    rw [h, ← liftSite_eq_embedSite]
    exact liftSite_isHermitian _ (pauliMat_isHermitian .Z)
  obtain ⟨U, μ, κ, hU, hκ, h⟩ := qubit_field_axis
    (matrixPullback_isHermitian referenceCalibratedCore hCtrl) referenceCore_z_nonscalar
  refine ⟨U, μ, κ, hU, hκ, fun u => ?_⟩
  rw [map_smul, h, smul_add, smul_smul, smul_smul]
  have ha : u / κ * μ = u * μ / κ := by ring
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ha, div_mul_cancel₀ _ hκ]

end

end QMA1D

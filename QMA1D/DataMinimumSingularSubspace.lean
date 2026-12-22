import QMA1D.DataMinimumFilters
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Normalize arbitrary nonzero singular two-qubit coefficients before applying the fixed-factor test. -/

namespace QMA1D

open Matrix

noncomputable section

private abbrev QubitCoefficients := Matrix (Fin 2) (Fin 2) ℂ

private theorem qubitPivot_zero {A : QubitCoefficients} (hA : A.det = 0) (hp : A 0 0 ≠ 0) :
    ∃ U V : QubitCoefficientsˣ, (U : QubitCoefficients) * A * (V : QubitCoefficients) = Matrix.single 0 0 1 := by
  let a := A 0 0
  let b := A 0 1
  let c := A 1 0
  let U : QubitCoefficients := !![a⁻¹, 0; -c / a, 1]
  let V : QubitCoefficients := !![1, -b / a; 0, 1]
  have hU : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
    simpa only [mul_one, zero_mul, sub_zero, isUnit_iff_ne_zero] using inv_ne_zero hp
  have hV : IsUnit V := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
    simp
  refine ⟨hU.unit, hV.unit, ?_⟩
  change (↑hU.unit : QubitCoefficients) * A * (↑hV.unit : QubitCoefficients) = Matrix.single 0 0 1
  rw [hU.unit_spec, hV.unit_spec]
  have hdet := hA
  rw [Matrix.det_fin_two] at hdet
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    norm_num [U, V, a, b, c, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.single_apply] <;>
    field_simp [hp] <;> first | (ring <;> done) | linear_combination hdet

private def qubitSwapCoefficients : QubitCoefficients := !![0, 1; 1, 0]

private def qubitSwapUnit : QubitCoefficientsˣ :=
  ⟨qubitSwapCoefficients, qubitSwapCoefficients, by
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      norm_num [qubitSwapCoefficients, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two], by
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      norm_num [qubitSwapCoefficients, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]⟩

/-- Every nonzero singular two-qubit amplitude matrix can be made the first basis product. -/
theorem singularQubitMatrix_normalize (A : QubitCoefficients) (hA : A.det = 0) (hNZ : A ≠ 0) :
    ∃ U V : QubitCoefficientsˣ, (U : QubitCoefficients) * A * (V : QubitCoefficients) = Matrix.single 0 0 1 := by
  have hEntry : ∃ i j : Fin 2, A i j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hNZ (Matrix.ext h)
  obtain ⟨i, j, hp⟩ := hEntry
  let C (k : Fin 2) := if k = 0 then (1 : QubitCoefficientsˣ) else qubitSwapUnit
  let A' := (C i : QubitCoefficients) * A * (C j : QubitCoefficients)
  have hA' : A'.det = 0 := by dsimp only [A']; rw [Matrix.det_mul, Matrix.det_mul, hA, mul_zero, zero_mul]
  have hEntry' : A' 0 0 = A i j := by
    fin_cases i <;> fin_cases j <;>
      norm_num [A', C, qubitSwapUnit, qubitSwapCoefficients, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Matrix.one_apply, Fin.sum_univ_two]
  obtain ⟨U, V, huv⟩ := qubitPivot_zero hA' (hEntry' ▸ hp)
  refine ⟨U * C i, C j * V, ?_⟩
  change (U : QubitCoefficients) * (C i : QubitCoefficients) * A *
    ((C j : QubitCoefficients) * (V : QubitCoefficients)) = _
  simpa only [A', Matrix.mul_assoc] using huv

/-- A subspace of singular amplitudes is either zero or, in invertible local coordinates,
contained in a fixed row or column. -/
theorem singularQubitSubspace_local_normal_form (S : Submodule ℂ QubitCoefficients)
    (hSingular : ∀ A ∈ S, A.det = 0) :
    S = ⊥ ∨ ∃ U V : QubitCoefficientsˣ,
      (∀ A ∈ S, ((U : QubitCoefficients) * A * (V : QubitCoefficients)) 0 1 = 0 ∧
        ((U : QubitCoefficients) * A * (V : QubitCoefficients)) 1 1 = 0) ∨
      (∀ A ∈ S, ((U : QubitCoefficients) * A * (V : QubitCoefficients)) 1 0 = 0 ∧
        ((U : QubitCoefficients) * A * (V : QubitCoefficients)) 1 1 = 0) := by
  by_cases hS : S = ⊥
  · exact Or.inl hS
  obtain ⟨A, hA, hNZ⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  obtain ⟨U, V, hUV⟩ := singularQubitMatrix_normalize A (hSingular A hA) hNZ
  let F : QubitCoefficients →ₗ[ℂ] QubitCoefficients := {
    toFun := fun M => (U : QubitCoefficients) * M * (V : QubitCoefficients)
    map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
    map_smul' c X := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  have hNorm : (Matrix.single 0 0 1 : QubitCoefficients) ∈ S.map F :=
    ⟨A, hA, hUV⟩
  have hDet (M : QubitCoefficients) (hM : M ∈ S.map F) : M.det = 0 := by
    obtain ⟨X, hX, rfl⟩ := hM
    change ((U : QubitCoefficients) * X * (V : QubitCoefficients)).det = 0
    rw [Matrix.det_mul, Matrix.det_mul, hSingular X hX, mul_zero, zero_mul]
  refine Or.inr ⟨U, V, ?_⟩
  rcases singularQubitSubspace_fixed_factor (S.map F) hNorm hDet with h | h
  · exact Or.inl fun X hX => h (F X) ⟨X, hX, rfl⟩
  · exact Or.inr fun X hX => h (F X) ⟨X, hX, rfl⟩

end

end QMA1D

import QMA1D.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.Basic

/-! The simultaneous invertible site filters for entangled nearest-neighbor constraints. -/

namespace QMA1D

open Matrix

noncomputable section

private abbrev QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ

/-- The coefficient matrix of the unnormalized singlet. -/
def singletCoefficients : QubitMatrix := !![0, 1; -1, 0]

private theorem singletCoefficients_mul_neg :
    singletCoefficients * (-singletCoefficients) = 1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    norm_num [singletCoefficients, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private def singletCoefficientsUnit : QubitMatrixˣ :=
  ⟨singletCoefficients, -singletCoefficients, singletCoefficients_mul_neg, by
    simpa only [Matrix.neg_mul, Matrix.mul_neg] using singletCoefficients_mul_neg⟩

private def transposeQubitUnit (A : QubitMatrixˣ) : QubitMatrixˣ :=
  ⟨(A : QubitMatrix)ᵀ, (↑A⁻¹ : QubitMatrix)ᵀ, by
    rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one], by
    rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩

private def singletFilterRec (M : ℕ → QubitMatrixˣ) : ℕ → QubitMatrixˣ
  | 0 => 1
  | j + 1 => transposeQubitUnit ((singletFilterRec M j * M j)⁻¹ * singletCoefficientsUnit)

private theorem singletFilterRec_bond (M : ℕ → QubitMatrixˣ) (j : ℕ) :
    (singletFilterRec M j : QubitMatrix) * M j * ((singletFilterRec M (j + 1) : QubitMatrix)ᵀ) =
      singletCoefficients := by
  change (↑(singletFilterRec M j * M j) : QubitMatrix) *
    (((↑((singletFilterRec M j * M j)⁻¹ * singletCoefficientsUnit) : QubitMatrix)ᵀ)ᵀ) = _
  rw [Matrix.transpose_transpose]
  change (↑((singletFilterRec M j * M j) * ((singletFilterRec M j * M j)⁻¹ * singletCoefficientsUnit)) :
    QubitMatrix) = _
  rw [← mul_assoc, mul_inv_cancel, one_mul]
  rfl

/-- On an open chain, every list of invertible two-qubit coefficient matrices can be
simultaneously transformed into singlet coefficients by invertible site filters. -/
theorem simultaneousSingletFilters {n : ℕ} (M : Fin n → QubitMatrixˣ) :
    ∃ L : Fin (n + 1) → QubitMatrixˣ, ∀ j : Fin n,
      (L j.castSucc : QubitMatrix) * M j * ((L j.succ : QubitMatrix)ᵀ) = singletCoefficients := by
  let A (j : ℕ) : QubitMatrixˣ := if h : j < n then M ⟨j, h⟩ else 1
  refine ⟨fun j => singletFilterRec A j.val, fun j => ?_⟩
  have hA : A j.val = M j := by simp [A, j.isLt]
  simpa only [Fin.val_castSucc, Fin.val_succ, hA] using singletFilterRec_bond A j.val

/-- A singular coefficient subspace containing one normalized product vector must share a
fixed factor. In these coordinates one of the second row or second column vanishes. -/
theorem singularQubitSubspace_fixed_factor (S : Submodule ℂ QubitMatrix)
    (hProduct : (Matrix.single 0 0 1 : QubitMatrix) ∈ S)
    (hSingular : ∀ A ∈ S, A.det = 0) :
    (∀ A ∈ S, A 0 1 = 0 ∧ A 1 1 = 0) ∨ (∀ A ∈ S, A 1 0 = 0 ∧ A 1 1 = 0) := by
  have hCorner (A : QubitMatrix) (hA : A ∈ S) : A 1 1 = 0 := by
    have h₁ := hSingular A hA
    have h₂ := hSingular _ (S.add_mem hProduct hA)
    rw [Matrix.det_fin_two] at h₁ h₂
    norm_num [Matrix.add_apply, Matrix.single_apply] at h₂
    linear_combination h₂ - h₁
  have hProductZero (A : QubitMatrix) (hA : A ∈ S) : A 0 1 * A 1 0 = 0 := by
    have h := hSingular A hA
    rw [Matrix.det_fin_two, hCorner A hA, mul_zero, zero_sub, neg_eq_zero] at h
    exact h
  by_cases h : ∀ A ∈ S, A 0 1 = 0
  · exact Or.inl (fun A hA => ⟨h A hA, hCorner A hA⟩)
  · push_neg at h
    obtain ⟨A, hA, hNonzero⟩ := h
    have hA0 : A 1 0 = 0 := (mul_eq_zero.mp (hProductZero A hA)).resolve_left hNonzero
    refine Or.inr (fun B hB => ⟨?_, hCorner B hB⟩)
    by_contra hb
    have hB0 : B 0 1 = 0 := (mul_eq_zero.mp (hProductZero B hB)).resolve_right hb
    have hAB := hProductZero (A + B) (S.add_mem hA hB)
    simp only [Matrix.add_apply, hA0, hB0, add_zero, zero_add] at hAB
    exact (mul_ne_zero hNonzero hb) hAB

/-- If an endpoint compression preserves a Hermitian projection, all of its moments lie
in the commutant. An off-block Hermitian operator therefore cannot be synthesized. -/
theorem endpointMoments_span_excludes {α : Type*} [Fintype α] [DecidableEq α]
    (P B A : Matrix α α ℂ) (hP : P.IsHermitian) (hB : Commute P B)
    (hA : ¬Commute P A) :
    A ∉ Submodule.span ℝ (Set.range fun s : ℕ => Bᴴ ^ s * B ^ s) := by
  let S : Submodule ℝ (Matrix α α ℂ) := {
    carrier := {X | Commute P X}
    zero_mem' := Commute.zero_right _
    add_mem' := fun hx hy => hx.add_right hy
    smul_mem' := fun c _ hx => hx.smul_right c }
  have hAdj : Commute P Bᴴ := by
    have h := congrArg Matrix.conjTranspose hB.eq
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP.eq] at h
    exact h.symm
  have hSpan : Submodule.span ℝ (Set.range fun s : ℕ => Bᴴ ^ s * B ^ s) ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, rfl⟩
    exact (hAdj.pow_right s).mul_right (hB.pow_right s)
  exact fun h => hA (hSpan h)

end

end QMA1D

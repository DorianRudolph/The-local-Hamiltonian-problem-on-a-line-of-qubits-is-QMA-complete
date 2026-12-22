import QMA1D.DataMinimumFactoredCut
import QMA1D.DataMinimumSingularSubspace
import QMA1D.FintypeSiteEnergy
import QMA1D.SitePenaltyBounds
import Mathlib.LinearAlgebra.Matrix.Vec

/-! Factor a Hermitian two-spin operator when every vector in its range has singular amplitudes. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

private abbrev Qubit := Fin 2
private abbrev LocalMatrix := Matrix Qubit Qubit ℂ
private abbrev PairMatrix := Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ

private def pairAmplitudes : (Qubit × Qubit → ℂ) →ₗ[ℂ] LocalMatrix where
  toFun ψ := Matrix.of fun i j => ψ (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem pairAmplitudes_vec (ψ : Qubit × Qubit → ℂ) : (pairAmplitudes ψ)ᵀ.vec = ψ :=
  funext fun ⟨_, _⟩ => rfl

private theorem pairAmplitudes_kronecker (U V : LocalMatrix) (ψ : Qubit × Qubit → ℂ) :
    pairAmplitudes ((U ⊗ₖ Vᵀ).mulVec ψ) = U * pairAmplitudes ψ * V := by
  apply Matrix.transpose_injective
  apply Matrix.vec_inj.mp
  rw [pairAmplitudes_vec]
  conv_lhs => rw [← pairAmplitudes_vec ψ, Matrix.kronecker_mulVec_vec]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

private def firstCoordinate : Qubit → ℂ := Pi.single 0 1

private theorem firstCoordinate_normalized : vecNormSq firstCoordinate = 1 := by
  rw [vecNormSq_sum_normSq, Fin.sum_univ_two]
  norm_num [firstCoordinate]

private theorem firstCoordinate_penalty_hermitian :
    (Matrix.vecMulVec firstCoordinate (star firstCoordinate)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_vecMulVec, star_star]

/-- A Hermitian bond whose range has no full-Schmidt-rank vector factors across the bond. -/
theorem singularRangePenalty_factors (P : PairMatrix) (hP : P.IsHermitian)
    (hSingular : ∀ ψ, (pairAmplitudes (P.mulVec ψ)).det = 0) :
    ∃ L R : LocalMatrix, L.IsHermitian ∧ R.IsHermitian ∧ P = L ⊗ₖ R := by
  let F := pairAmplitudes.comp P.mulVecLin
  let S := LinearMap.range F
  have hS (A : LocalMatrix) (hA : A ∈ S) : A.det = 0 := by
    obtain ⟨ψ, rfl⟩ := hA
    exact hSingular ψ
  rcases singularQubitSubspace_local_normal_form S hS with hZero | ⟨U, V, hFactor⟩
  · have hZeroH : (0 : LocalMatrix).IsHermitian := by simp [Matrix.IsHermitian]
    refine ⟨0, 0, hZeroH, hZeroH, ?_⟩
    have hP₀ : P = 0 := by
      apply Matrix.mulVec_injective
      funext ψ
      have h : F ψ ∈ S := ⟨ψ, rfl⟩
      rw [hZero, Submodule.mem_bot] at h
      have hv := pairAmplitudes_vec (P.mulVec ψ)
      change (pairAmplitudes (P.mulVec ψ)) = 0 at h
      simpa only [h, Matrix.transpose_zero, Matrix.vec_zero, Matrix.zero_mulVec] using hv.symm
    rw [hP₀]
    simp
  · let U₀ := (U : LocalMatrix)ᴴ
    let V₀ := ((V : LocalMatrix)ᵀ)ᴴ
    let W := U₀ ⊗ₖ V₀
    let Q := matrixPullback W P
    let U₁ := (↑U⁻¹ : LocalMatrix)ᴴ
    let V₁ := ((↑V⁻¹ : LocalMatrix)ᵀ)ᴴ
    let Z := U₁ ⊗ₖ V₁
    have hWZ : W * Z = 1 := by
      dsimp only [W, Z, U₀, U₁, V₀, V₁]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul,
        ← Matrix.transpose_mul, Units.inv_mul, Units.mul_inv, Matrix.transpose_one,
        Matrix.conjTranspose_one, Matrix.one_kronecker_one]
    have hRestore : matrixPullback Z Q = P := by
      change matrixPullback Z (matrixPullback W P) = P
      rw [matrixPullback_comp, hWZ]
      simp [matrixPullback]
    have hQ := matrixPullback_isHermitian W hP
    have hEntry (ψ : Qubit × Qubit → ℂ) :
        pairAmplitudes (Q.mulVec ψ) = (U : LocalMatrix) * F (W.mulVec ψ) * (V : LocalMatrix) := by
      change pairAmplitudes ((Wᴴ * P * W).mulVec ψ) = _
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      simp only [W, U₀, V₀, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
        pairAmplitudes_kronecker]
      rfl
    have hExtract {A B : LocalMatrix} (hA : A.IsHermitian) (hB : B.IsHermitian) (hQ' : Q = A ⊗ₖ B) :
        ∃ L R : LocalMatrix, L.IsHermitian ∧ R.IsHermitian ∧ P = L ⊗ₖ R := by
      refine ⟨matrixPullback U₁ A, matrixPullback V₁ B, matrixPullback_isHermitian _ hA,
        matrixPullback_isHermitian _ hB, ?_⟩
      rw [← hRestore, hQ']
      exact matrixPullback_kronecker U₁ V₁ A B
    rcases hFactor with hRight | hLeft
    · have hRange (ψ : Qubit × Qubit → ℂ) : ∃ f : Qubit → ℂ,
          Q.mulVec ψ = (rightFactorEncoding firstCoordinate).mulVec f := by
        let f (i : Qubit) := Q.mulVec ψ (i, 0)
        have h := hRight (F (W.mulVec ψ)) ⟨W.mulVec ψ, rfl⟩
        have h01 : (Q.mulVec ψ) (0, 1) = 0 := by
          change (pairAmplitudes (Q.mulVec ψ)) 0 1 = 0
          rw [hEntry]
          exact h.1
        have h11 : (Q.mulVec ψ) (1, 1) = 0 := by
          change (pairAmplitudes (Q.mulVec ψ)) 1 1 = 0
          rw [hEntry]
          exact h.2
        refine ⟨f, ?_⟩
        funext x
        have hEnc : ((rightFactorEncoding firstCoordinate).mulVec f) x = f x.1 * firstCoordinate x.2 := by
          simp only [Matrix.mulVec, dotProduct, rightFactorEncoding, Matrix.of_apply, ite_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_comm]
        rw [hEnc]
        rcases x with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [f, firstCoordinate, h01, h11]
      exact hExtract (matrixPullback_isHermitian _ hQ) firstCoordinate_penalty_hermitian
        (fixedRightFactor_penalty Q hQ firstCoordinate firstCoordinate_normalized hRange)
    · have hRange (ψ : Qubit × Qubit → ℂ) : ∃ f : Qubit → ℂ,
          ∀ x, (Q.mulVec ψ) x = f x.2 * firstCoordinate x.1 := by
        let f (j : Qubit) := Q.mulVec ψ (0, j)
        have h := hLeft (F (W.mulVec ψ)) ⟨W.mulVec ψ, rfl⟩
        have h10 : (Q.mulVec ψ) (1, 0) = 0 := by
          change (pairAmplitudes (Q.mulVec ψ)) 1 0 = 0
          rw [hEntry]
          exact h.1
        have h11 : (Q.mulVec ψ) (1, 1) = 0 := by
          change (pairAmplitudes (Q.mulVec ψ)) 1 1 = 0
          rw [hEntry]
          exact h.2
        refine ⟨f, fun ⟨i, j⟩ => ?_⟩
        fin_cases i <;> fin_cases j <;> simp [f, firstCoordinate, h10, h11]
      obtain ⟨B, hB, hQ'⟩ := fixedLeftFactor_penalty Q hQ firstCoordinate firstCoordinate_normalized hRange
      exact hExtract firstCoordinate_penalty_hermitian hB hQ'

/-- A Hermitian two-spin penalty either has an entangled range vector or factors. -/
theorem qubitBond_entangled_range_or_product (P : PairMatrix) (hP : P.IsHermitian) :
    (∃ (M : LocalMatrixˣ) (ψ : Qubit × Qubit → ℂ), P.mulVec ψ = Matrix.vec (M : LocalMatrix)ᵀ) ∨
      ∃ L R : LocalMatrix, L.IsHermitian ∧ R.IsHermitian ∧ P = L ⊗ₖ R := by
  by_cases h : ∀ ψ, (pairAmplitudes (P.mulVec ψ)).det = 0
  · exact Or.inr (singularRangePenalty_factors P hP h)
  · push_neg at h
    obtain ⟨ψ, hψ⟩ := h
    have hU : IsUnit (pairAmplitudes (P.mulVec ψ)) := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      exact hψ
    exact Or.inl ⟨hU.unit, ψ, by rw [hU.unit_spec, pairAmplitudes_vec]⟩

end

end QMA1D

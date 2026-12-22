import QMA1D.DataMinimumFilters
import QMA1D.DataMinimumInvertibleFilter
import QMA1D.DataMinimumSymmetricBound
import QMA1D.OrderedSiteContact
import Mathlib.LinearAlgebra.Matrix.Vec

/-! The seven-spin lower bound when each bond forbids an entangled state. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

set_option maxHeartbeats 1500000

private abbrev QubitCoefficients := Matrix (Fin 2) (Fin 2) ℂ

/-- The positive rank-one operator associated with a two-qubit amplitude matrix. -/
def bondAmplitudePenalty (M : QubitCoefficients) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.vecMulVec (Matrix.vec Mᵀ) (star (Matrix.vec Mᵀ))

private theorem vectorPenalty_pullback {α : Type*} [Fintype α] (W : Matrix α α ℂ) (v : α → ℂ) :
    matrixPullback W (Matrix.vecMulVec v (star v)) =
      Matrix.vecMulVec (Wᴴ.mulVec v) (star (Wᴴ.mulVec v)) := by
  change Wᴴ * Matrix.vecMulVec v (star v) * W = _
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  congr 1
  funext i
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul,
    Matrix.conjTranspose_apply, star_star]

private theorem bondAmplitudePenalty_pullback (L R M : QubitCoefficients) :
    matrixPullback (Lᴴ ⊗ₖ Rᴴ) (bondAmplitudePenalty M) =
      bondAmplitudePenalty (L * M * Rᵀ) := by
  unfold bondAmplitudePenalty
  rw [vectorPenalty_pullback, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.kronecker_mulVec_vec,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

private def qubitConfigPermutation {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Equiv.Perm (SpinConfig 2 n) where
  toFun x := x ∘ π
  invFun x := x ∘ π.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

private def swapPairMatrix : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun x y => if y = x.swap then 1 else 0

private theorem bondAmplitudePenalty_singlet :
    bondAmplitudePenalty singletCoefficients = 1 - swapPairMatrix := by
  have hVec (u : Fin 2 × Fin 2) : Matrix.vec singletCoefficientsᵀ u = singletCoefficients u.1 u.2 := rfl
  ext ⟨i, j⟩ ⟨k, l⟩ : 1
  simp only [bondAmplitudePenalty, Matrix.vecMulVec_apply, Pi.star_apply, hVec]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [singletCoefficients, Matrix.one_apply, Matrix.sub_apply, swapPairMatrix]

private theorem liftAdjacentSwapPair {n : ℕ} (i : Fin n) (hab : i.castSucc ≠ i.succ) :
    liftSitePair (ι := fun _ : Fin (n + 1) => Fin 2) i.castSucc i.succ hab swapPairMatrix =
      permutationMatrix (qubitConfigPermutation (Equiv.swap i.castSucc i.succ)) := by
  ext x y : 1
  let l := i.castSucc
  let r := i.succ
  have hiff : y = x ∘ Equiv.swap l r ↔
      (∀ j, j ≠ l → j ≠ r → x j = y j) ∧ (y l = x r ∧ y r = x l) := by
    constructor
    · rintro rfl
      refine ⟨fun j hl hr => ?_, ?_, ?_⟩
      · simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hl hr]
      · simp only [Function.comp_apply, Equiv.swap_apply_left]
      · simp only [Function.comp_apply, Equiv.swap_apply_right]
    · rintro ⟨hout, hl, hr⟩
      funext j
      by_cases hj : j = l
      · simpa only [hj, Function.comp_apply, Equiv.swap_apply_left] using hl
      by_cases hk : j = r
      · simpa only [hk, Function.comp_apply, Equiv.swap_apply_right] using hr
      · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hj hk]
        exact (hout j hj hk).symm
  rw [liftSitePair_apply (ι := fun _ : Fin (n + 1) => Fin 2)]
  simp only [swapPairMatrix, Matrix.of_apply, Prod.swap_prod_mk, Prod.mk.injEq, permutationMatrix]
  dsimp only [l, r] at hiff
  simp only [qubitConfigPermutation, Equiv.coe_fn_mk, hiff, ite_and]

private theorem singletBondKernel_adjacentInvariant {n : ℕ} (i : Fin n) (hab : i.castSucc ≠ i.succ)
    {ψ : SpinConfig 2 (n + 1) → ℂ}
    (h : (liftSitePair (ι := fun _ : Fin (n + 1) => Fin 2) i.castSucc i.succ hab
      (bondAmplitudePenalty singletCoefficients)).mulVec ψ = 0) (x : SpinConfig 2 (n + 1)) :
    ψ (x ∘ Equiv.swap i.castSucc i.succ) = ψ x := by
  let L := liftSitePairLinear (ι := fun _ : Fin (n + 1) => Fin 2) i.castSucc i.succ hab
  have hOne : L 1 = 1 := by
    change liftSitePair (ι := fun _ : Fin (n + 1) => Fin 2) i.castSucc i.succ hab 1 = _
    have hPair : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := Matrix.one_kronecker_one.symm
    rw [hPair, liftSitePair_tensor_one, liftSite_one]
  have hOp : L (bondAmplitudePenalty singletCoefficients) =
      1 - permutationMatrix (qubitConfigPermutation (Equiv.swap i.castSucc i.succ)) := by
    rw [bondAmplitudePenalty_singlet, map_sub, hOne]
    exact congrArg ((1 : Matrix (SpinConfig 2 (n + 1)) (SpinConfig 2 (n + 1)) ℂ) - ·)
      (liftAdjacentSwapPair i hab)
  change (L (bondAmplitudePenalty singletCoefficients)).mulVec ψ = 0 at h
  rw [hOp, Matrix.sub_mulVec, Matrix.one_mulVec, permutationMatrix_mulVec, sub_eq_zero] at h
  exact (congrFun h x).symm

private def adjointQubitUnit (A : QubitCoefficientsˣ) : QubitCoefficientsˣ :=
  ⟨(A : QubitCoefficients)ᴴ, (↑A⁻¹ : QubitCoefficients)ᴴ, by
    rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one], by
    rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one]⟩

/-- An eight-dimensional common code that is orthogonal to an entangled vector on every
adjacent bond requires at least seven spins. -/
theorem eightDimensionalDataCode_entangled_bonds {n : ℕ}
    (C : Submodule ℂ (SpinConfig 2 (n + 1) → ℂ)) (hC : Module.finrank ℂ C = 8)
    (M : Fin n → QubitCoefficientsˣ)
    (hBond : ∀ (i : Fin n) (hab : i.castSucc ≠ i.succ) (ψ : C),
      (liftSitePair (ι := fun _ : Fin (n + 1) => Fin 2) i.castSucc i.succ hab
        (bondAmplitudePenalty (M i))).mulVec ψ.val = 0) :
    7 ≤ n + 1 := by
  obtain ⟨L, hL⟩ := simultaneousSingletFilters M
  let V (i : Fin (n + 1)) := adjointQubitUnit (L i)
  let U := siteTensorUnit (ι := fun _ : Fin (n + 1) => Fin 2) V
  let W := (U : Matrix (SpinConfig 2 (n + 1)) (SpinConfig 2 (n + 1)) ℂ)
  let W' := (↑U⁻¹ : Matrix (SpinConfig 2 (n + 1)) (SpinConfig 2 (n + 1)) ℂ)
  have hInv : W * W' = 1 := U.mul_inv
  let F : C →ₗ[ℂ] (SpinConfig 2 (n + 1) → ℂ) := W'.mulVecLin.comp C.subtype
  have hF (ψ : C) : F ψ ∈ adjacentInvariantSpace n := by
    intro i x
    have hab : i.castSucc ≠ i.succ := by
      intro he
      have h := congrArg Fin.val he
      simp only [Fin.val_castSucc, Fin.val_succ] at h
      omega
    have hUndo : W.mulVec (F ψ) = ψ.val := by
      change W.mulVec (W'.mulVec ψ.val) = _
      rw [Matrix.mulVec_mulVec, hInv, Matrix.one_mulVec]
    have hFiltered := liftSitePair_filter_kernel (ι := fun _ : Fin (n + 1) => Fin 2)
      i.castSucc i.succ hab V (bondAmplitudePenalty (M i)) (F ψ) (by
        change (liftSitePair i.castSucc i.succ hab (bondAmplitudePenalty (M i))).mulVec (W.mulVec (F ψ)) = 0
        rw [hUndo]
        exact hBond i hab ψ)
    change (liftSitePair i.castSucc i.succ hab (matrixPullback
      ((L i.castSucc : QubitCoefficients)ᴴ ⊗ₖ (L i.succ : QubitCoefficients)ᴴ)
      (bondAmplitudePenalty (M i)))).mulVec (F ψ) = 0 at hFiltered
    rw [bondAmplitudePenalty_pullback, hL] at hFiltered
    exact singletBondKernel_adjacentInvariant i hab hFiltered x
  let F' := F.codRestrict (adjacentInvariantSpace n) hF
  apply eightDimensionalDataCode_at_least_seven hC F'
  intro ψ φ he
  have h := congrArg (fun v : adjacentInvariantSpace n => W.mulVec v.val) he
  change W.mulVec (W'.mulVec ψ.val) = W.mulVec (W'.mulVec φ.val) at h
  simp only [Matrix.mulVec_mulVec, hInv, Matrix.one_mulVec] at h
  exact Subtype.ext h

private theorem liftQubitBond_mul {n : ℕ} (i : Fin n) (hab : i.castSucc ≠ i.succ)
    (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    liftSitePair (ι := fun _ : Fin (n + 1) => Fin 2) i.castSucc i.succ hab (A * B) =
      liftSitePair (ι := fun _ : Fin (n + 1) => Fin 2) i.castSucc i.succ hab A *
      liftSitePair (ι := fun _ : Fin (n + 1) => Fin 2) i.castSucc i.succ hab B := by
  simp only [liftSitePair, liftSiteSupport, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- Convert entangled vectors in the ranges of the actual Hermitian bond penalties to the
rank-one constraints of the entangled-bond case. -/
theorem eightDimensionalDataCode_entangled_ranges {n : ℕ}
    (C : Submodule ℂ (SpinConfig 2 (n + 1) → ℂ)) (hC : Module.finrank ℂ C = 8)
    (P : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hP : ∀ i, (P i).IsHermitian)
    (hRange : ∀ i, ∃ (M : QubitCoefficientsˣ) (v : Fin 2 × Fin 2 → ℂ),
      (P i).mulVec v = Matrix.vec (M : QubitCoefficients)ᵀ)
    (hKer : ∀ (i : Fin n) (hab : i.castSucc ≠ i.succ) (ψ : C),
      (liftSitePair (ι := fun _ : Fin (n + 1) => Fin 2) i.castSucc i.succ hab (P i)).mulVec ψ.val = 0) :
    7 ≤ n + 1 := by
  choose M v hv using hRange
  apply eightDimensionalDataCode_entangled_bonds C hC M
  intro i hab ψ
  have hRank :
      bondAmplitudePenalty (M i) = P i * Matrix.vecMulVec (v i) (star (v i)) * P i := by
    have h := vectorPenalty_pullback (P i) (v i)
    change (P i)ᴴ * Matrix.vecMulVec (v i) (star (v i)) * P i =
      Matrix.vecMulVec ((P i)ᴴ.mulVec (v i)) (star ((P i)ᴴ.mulVec (v i))) at h
    rw [(hP i).eq, hv i] at h
    exact h.symm
  rw [hRank, liftQubitBond_mul, liftQubitBond_mul, ← Matrix.mulVec_mulVec, hKer, Matrix.mulVec_zero]

end

end QMA1D

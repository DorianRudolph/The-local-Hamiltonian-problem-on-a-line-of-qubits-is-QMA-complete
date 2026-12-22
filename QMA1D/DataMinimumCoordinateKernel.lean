import QMA1D.DataMinimumCutSpectrum
import QMA1D.SitePenaltyBounds

/-! Isometric coordinates for kernels and product-basis restrictions. -/

namespace QMA1D

open Matrix
open scoped ComplexOrder

noncomputable section

def coordinateEmbedding {ι : Type*} [DecidableEq ι] (p : ι → Prop) : Matrix ι (Subtype p) ℂ :=
  Matrix.of fun i j => if i = j.val then 1 else 0

theorem coordinateEmbedding_apply_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Prop) [DecidablePred p] (v : Subtype p → ℂ) (i : ι) :
    ((coordinateEmbedding p).mulVec v) i = if hi : p i then v ⟨i, hi⟩ else 0 := by
  classical
  simp only [Matrix.mulVec, dotProduct, coordinateEmbedding, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  split_ifs with hi
  · rw [Finset.sum_eq_single (⟨i, hi⟩ : Subtype p)]
    · simp
    · intro j _ hj
      have h : i ≠ j.val := fun he => hj (Subtype.ext he.symm)
      simp [h]
    · simp
  · refine Finset.sum_eq_zero fun j _ => ?_
    have h : i ≠ j.val := fun he => hi (he.symm ▸ j.property)
    simp [h]

theorem coordinateEmbedding_adjoint_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Prop) (v : ι → ℂ) (i : Subtype p) :
    ((coordinateEmbedding p)ᴴ.mulVec v) i = v i.val := by
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, coordinateEmbedding, Matrix.of_apply,
    apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i.val]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem coordinateEmbedding_isometry {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → Prop) [DecidablePred p] :
    (coordinateEmbedding p)ᴴ * coordinateEmbedding p = 1 := by
  apply Matrix.mulVec_injective
  funext v i
  rw [← Matrix.mulVec_mulVec, coordinateEmbedding_adjoint_mulVec, coordinateEmbedding_apply_mulVec,
    dif_pos i.property, Matrix.one_mulVec]

theorem coordinateEmbedding_range {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → Prop) [DecidablePred p]
    (v : ι → ℂ) : (∃ w, (coordinateEmbedding p).mulVec w = v) ↔ ∀ i, ¬p i → v i = 0 := by
  constructor
  · rintro ⟨w, rfl⟩ i hi
    rw [coordinateEmbedding_apply_mulVec, dif_neg hi]
  · intro h
    refine ⟨v ∘ Subtype.val, ?_⟩
    funext i
    rw [coordinateEmbedding_apply_mulVec]
    by_cases hi : p i
    · rw [dif_pos hi]
      rfl
    · rw [dif_neg hi, h i hi]

theorem coordinateEmbedding_pullback {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → Prop) [DecidablePred p]
    (A : Matrix ι ι ℂ) : matrixPullback (coordinateEmbedding p) A = A.submatrix Subtype.val Subtype.val := by
  let E := coordinateEmbedding p
  change Eᴴ * A * E = _
  rw [Matrix.mul_assoc]
  ext i j : 1
  change (Eᴴ.mulVec (fun k => (A * E) k j)) i = A i.val j.val
  rw [coordinateEmbedding_adjoint_mulVec]
  simp only [E, Matrix.mul_apply, coordinateEmbedding, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single j.val]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

/-- A Hermitian kernel has a concrete isometry obtained by retaining its zero eigenvectors. -/
theorem hermitianKernel_isometry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    ∃ (W : Matrix ι {i // hA.eigenvalues i = 0} ℂ), Wᴴ * W = 1 ∧
      (∀ v : ι → ℂ, A.mulVec v = 0 ↔ ∃ w, W.mulVec w = v) := by
  classical
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  let p (i : ι) := hA.eigenvalues i = 0
  let E := coordinateEmbedding p
  let W := U * E
  let D := Matrix.diagonal (fun i : ι => (hA.eigenvalues i : ℂ))
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hSpec : A = U * D * Uᴴ := hA.spectral_theorem
  have hUW (v : ι → ℂ) : A.mulVec v = 0 ↔ D.mulVec (Uᴴ.mulVec v) = 0 := by
    rw [hSpec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    constructor
    · intro h
      have h' := congrArg (Matrix.mulVec Uᴴ) h
      rwa [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, Matrix.mulVec_zero] at h'
    · intro h
      rw [h, Matrix.mulVec_zero]
  have hD (v : ι → ℂ) : D.mulVec v = 0 ↔ ∀ i, ¬p i → v i = 0 := by
    constructor
    · intro h i hi
      have h' := congrFun h i
      change (D.mulVec v) i = 0 at h'
      dsimp only [D] at h'
      rw [Matrix.mulVec_diagonal] at h'
      exact (mul_eq_zero.mp h').resolve_left (Complex.ofReal_ne_zero.mpr hi)
    · intro h
      funext i
      change (D.mulVec v) i = 0
      dsimp only [D]
      rw [Matrix.mulVec_diagonal]
      by_cases hi : p i
      · simp [p] at hi
        simp [hi]
      · rw [h i hi, mul_zero]
  refine ⟨W, ?_, fun v => ?_⟩
  · change (U * E)ᴴ * (U * E) = 1
    rw [Matrix.conjTranspose_mul]
    calc
      _ = Eᴴ * (Uᴴ * U) * E := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU, Matrix.mul_one]; exact coordinateEmbedding_isometry p
  · rw [hUW, hD, ← coordinateEmbedding_range p]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨w, ?_⟩
      change (U * E).mulVec w = v
      rw [← Matrix.mulVec_mulVec, hw, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
    · rintro ⟨w, hw⟩
      refine ⟨w, ?_⟩
      rw [← hw]
      change E.mulVec w = Uᴴ.mulVec ((U * E).mulVec w)
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

/-- Positivity makes the kernel of a compression the exact preimage of the kernel. -/
theorem matrixPullback_posSemidef_mulVec_zero_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix ι κ ℂ) {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (v : κ → ℂ) :
    (matrixPullback W A).mulVec v = 0 ↔ A.mulVec (W.mulVec v) = 0 := by
  have hPull : (matrixPullback W A).PosSemidef := hA.conjTranspose_mul_mul_same W
  rw [← hPull.dotProduct_mulVec_zero_iff, ← hA.dotProduct_mulVec_zero_iff]
  change star v ⬝ᵥ (Wᴴ * A * W).mulVec v = 0 ↔ star (W.mulVec v) ⬝ᵥ A.mulVec (W.mulVec v) = 0
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]

end

end QMA1D

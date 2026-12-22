import QMA1D.KroneckerNorm
import Mathlib.Analysis.Matrix.Order

/-! Products of finite site spaces with possibly different local dimensions. -/

namespace QMA1D

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

variable {σ : Type*} [Fintype σ] {ι κ μ : σ → Type*}

/-- Tensor product of a family of matrices, indexed by site configurations. -/
def siteTensor (A : ∀ j, Matrix (ι j) (κ j) ℂ) : Matrix (∀ j, ι j) (∀ j, κ j) ℂ :=
  fun x y => ∏ j, A j (x j) (y j)

theorem siteTensor_apply (A : ∀ j, Matrix (ι j) (κ j) ℂ) (x : ∀ j, ι j) (y : ∀ j, κ j) :
    siteTensor A x y = ∏ j, A j (x j) (y j) := rfl

variable [DecidableEq σ]

theorem siteTensor_mul [∀ j, Fintype (κ j)] (A : ∀ j, Matrix (ι j) (κ j) ℂ)
    (B : ∀ j, Matrix (κ j) (μ j) ℂ) :
    siteTensor A * siteTensor B = siteTensor (fun j => A j * B j) := by
  ext x z
  simp only [Matrix.mul_apply, siteTensor_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun j y => A j (x j) y * B j y (z j))).symm

omit [DecidableEq σ] in
theorem siteTensor_conjTranspose (A : ∀ j, Matrix (ι j) (κ j) ℂ) :
    (siteTensor A)ᴴ = siteTensor (fun j => (A j)ᴴ) := by
  ext x y
  simp only [Matrix.conjTranspose_apply, siteTensor_apply, star_prod]

omit [DecidableEq σ] in
theorem siteTensor_one [∀ j, DecidableEq (ι j)] :
    siteTensor (fun j => (1 : Matrix (ι j) (ι j) ℂ)) = 1 := by
  classical
  ext x y
  simp only [siteTensor_apply, Matrix.one_apply, Fintype.prod_ite_zero, Finset.prod_const_one,
    ← funext_iff]

theorem siteTensor_isometry [∀ j, Fintype (ι j)] [∀ j, DecidableEq (κ j)]
    (W : ∀ j, Matrix (ι j) (κ j) ℂ) (hW : ∀ j, (W j)ᴴ * W j = 1) :
    (siteTensor W)ᴴ * siteTensor W = 1 := by
  rw [siteTensor_conjTranspose, siteTensor_mul]
  simp only [hW, siteTensor_one]

theorem siteTensor_posSemidef [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (A : ∀ j, Matrix (ι j) (ι j) ℂ) (hA : ∀ j, (A j).PosSemidef) :
    (siteTensor A).PosSemidef := by
  choose B hB using fun j => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hA j).nonneg
  have h : siteTensor A = (siteTensor B)ᴴ * siteTensor B := by
    rw [siteTensor_conjTranspose, siteTensor_mul]
    congr 1
    funext j
    exact hB j
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

variable [∀ j, DecidableEq (ι j)]

/-- Insert a one-site operator with identity on every other site. -/
def liftSite (j : σ) (A : Matrix (ι j) (ι j) ℂ) : Matrix (∀ i, ι i) (∀ i, ι i) ℂ :=
  siteTensor (Function.update (fun _ => 1) j A)

theorem liftSite_eq_reindex (j : σ) (A : Matrix (ι j) (ι j) ℂ) :
    liftSite j A =
      Matrix.reindex (Equiv.piSplitAt j ι).symm (Equiv.piSplitAt j ι).symm
        (A ⊗ₖ (1 : Matrix (∀ i : {i // i ≠ j}, ι i) (∀ i : {i // i ≠ j}, ι i) ℂ)) := by
  classical
  ext x y
  change (∏ i, Function.update (fun (i : σ) => (1 : Matrix (ι i) (ι i) ℂ)) j A i (x i) (y i)) =
    A (x j) (y j) * (1 : Matrix (∀ i : {i // i ≠ j}, ι i) (∀ i : {i // i ≠ j}, ι i) ℂ)
      (fun i => x i) (fun i => y i)
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ j, Function.update_self]
  congr 1
  have hf (i : {i // i ≠ j}) :
      Function.update (fun (i : σ) => (1 : Matrix (ι i) (ι i) ℂ)) j A i = 1 :=
    Function.update_of_ne i.property _ _
  simp only [hf, Matrix.one_apply, Fintype.prod_ite_zero, Finset.prod_const_one, ← funext_iff]

@[simp] theorem liftSite_one (j : σ) : liftSite j (1 : Matrix (ι j) (ι j) ℂ) = 1 := by
  show siteTensor (Function.update (fun _ => 1) j 1) = 1
  rw [Function.update_eq_self, siteTensor_one]

theorem liftSite_sub (j : σ) (A B : Matrix (ι j) (ι j) ℂ) :
    liftSite j (A - B) = liftSite j A - liftSite j B := by
  ext x y
  simp only [liftSite_eq_reindex, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.sub_apply, Matrix.kroneckerMap_apply, sub_mul]

theorem liftSite_smul (j : σ) (c : ℂ) (A : Matrix (ι j) (ι j) ℂ) :
    liftSite j (c • A) = c • liftSite j A := by
  simp only [liftSite_eq_reindex, Matrix.smul_kronecker]
  rfl

theorem liftSite_posSemidef [∀ j, Fintype (ι j)] (j : σ)
    {A : Matrix (ι j) (ι j) ℂ} (hA : A.PosSemidef) : (liftSite j A).PosSemidef := by
  apply siteTensor_posSemidef
  intro i
  by_cases h : i = j
  · subst i
    simpa only [Function.update_self] using hA
  · rw [Function.update_of_ne h]
    exact Matrix.PosSemidef.one

end
end QMA1D

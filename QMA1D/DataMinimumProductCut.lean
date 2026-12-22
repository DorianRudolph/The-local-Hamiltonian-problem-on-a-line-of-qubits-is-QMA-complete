import QMA1D.DataMinimumFilters
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! The two endpoint moment families cannot both span for a product-diagonal code. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

private theorem endpointMoments_span_requires_same_labels {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq κ] (label : ι → κ) (B : Matrix ι ι ℂ)
    (hB : ∀ i j, label i ≠ label j → B i j = 0)
    (hSpan : ∀ A : Matrix ι ι ℂ, A.IsHermitian → A ∈ Submodule.span ℝ (Set.range fun s : ℕ => Bᴴ ^ s * B ^ s)) :
    ∀ x y, label x = label y := by
  intro x y
  by_contra hxy
  have hne : x ≠ y := fun h => hxy (congrArg label h)
  let a (i : ι) : ℂ := if label i = label x then 1 else 0
  let P := Matrix.diagonal a
  have hP : P.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1
    funext j
    by_cases h : label j = label x <;> simp [a, h]
  have hComm : Commute P B := by
    show P * B = B * P
    ext i j : 1
    simp only [P, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : label i = label j
    · have hEq : a i = a j := by simp only [a, h]
      rw [hEq, mul_comm]
    · rw [hB i j h, mul_zero, zero_mul]
  let A : Matrix ι ι ℂ := Matrix.single x y 1 + Matrix.single y x 1
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_single, Matrix.conjTranspose_single]
    simp only [star_one]
    exact add_comm ..
  have hNoncomm : ¬ Commute P A := by
    intro h
    have hEntry := congrArg (fun M : Matrix ι ι ℂ => M x y) h.eq
    simp only [P, Matrix.diagonal_mul, Matrix.mul_diagonal] at hEntry
    have hAxy : A x y = 1 := by simp [A, hne]
    have he : label y = label x := by simpa [a, hAxy] using hEntry
    exact hxy he.symm
  exact endpointMoments_span_excludes P B A hP hComm hNoncomm (hSpan A hA)

/-- In a subset of a product basis, if both sides have full local moment spans then the subset
has at most one element. This covers all cut-kernel sectors, including a zero cut penalty. -/
theorem productDiagonalCode_endpointMoments_subsingleton {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (p : α × β → Prop) [DecidablePred p]
    (L : Matrix α α ℂ) (R : Matrix β β ℂ)
    (hLeft : let B := (L ⊗ₖ (1 : Matrix β β ℂ)).submatrix (Subtype.val : Subtype p → _) Subtype.val
      ∀ A : Matrix (Subtype p) (Subtype p) ℂ, A.IsHermitian →
        A ∈ Submodule.span ℝ (Set.range fun s : ℕ => Bᴴ ^ s * B ^ s))
    (hRight : let B := ((1 : Matrix α α ℂ) ⊗ₖ R).submatrix (Subtype.val : Subtype p → _) Subtype.val
      ∀ A : Matrix (Subtype p) (Subtype p) ℂ, A.IsHermitian →
        A ∈ Submodule.span ℝ (Set.range fun s : ℕ => Bᴴ ^ s * B ^ s)) :
    Subsingleton (Subtype p) := by
  let BL : Matrix (Subtype p) (Subtype p) ℂ := (L ⊗ₖ (1 : Matrix β β ℂ)).submatrix Subtype.val Subtype.val
  let BR : Matrix (Subtype p) (Subtype p) ℂ := ((1 : Matrix α α ℂ) ⊗ₖ R).submatrix Subtype.val Subtype.val
  have hBL (i j : Subtype p) (h : i.val.2 ≠ j.val.2) : BL i j = 0 := by
    simp only [BL, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_ne h, mul_zero]
  have hBR (i j : Subtype p) (h : i.val.1 ≠ j.val.1) : BR i j = 0 := by
    simp only [BR, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_ne h, zero_mul]
  refine ⟨fun x y => Subtype.ext (Prod.ext ?_ ?_)⟩
  · exact endpointMoments_span_requires_same_labels (fun v : Subtype p => v.val.1) BR hBR hRight x y
  · exact endpointMoments_span_requires_same_labels (fun v : Subtype p => v.val.2) BL hBL hLeft x y

end

end QMA1D

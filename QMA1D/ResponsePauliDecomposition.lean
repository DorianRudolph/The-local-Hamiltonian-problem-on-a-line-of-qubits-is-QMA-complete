import QMA1D.ResponsePauliExpansion

/-! Separate the programmed interactions from the scalar and on-site response terms. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

set_option maxHeartbeats 1000000

private def responsePairKronecker :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.kroneckerMapBilinear (Algebra.lmul ℂ ℂ).toLinearMap

abbrev responsePairBasisEquiv : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv

/-- Insert a one-qubit term on the first qubit in pair coordinates. -/
def responsePairLeft : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  (Matrix.reindexLinearEquiv ℂ ℂ responsePairBasisEquiv responsePairBasisEquiv).toLinearMap.comp
    (responsePairKronecker.flip 1)

/-- Insert a one-qubit term on the second qubit in pair coordinates. -/
def responsePairRight : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  (Matrix.reindexLinearEquiv ℂ ℂ responsePairBasisEquiv responsePairBasisEquiv).toLinearMap.comp
    (responsePairKronecker 1)

theorem responsePairLeft_apply (A : Matrix (Fin 2) (Fin 2) ℂ) :
    responsePairLeft A = Matrix.reindex responsePairBasisEquiv responsePairBasisEquiv
      (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
  rfl

theorem responsePairRight_apply (A : Matrix (Fin 2) (Fin 2) ℂ) :
    responsePairRight A = Matrix.reindex responsePairBasisEquiv responsePairBasisEquiv
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ A) :=
  rfl

def responsePauliScalar (A : Matrix (Fin 4) (Fin 4) ℂ) : ℝ :=
  (responsePauliProductCoordinate A (0, 0)).re

def responsePauliLeft (A : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ r : Fin 3, ((responsePauliProductCoordinate A (r.succ, 0)).re : ℂ) • responseSinglePauli r.succ

def responsePauliRight (A : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ s : Fin 3, ((responsePauliProductCoordinate A (0, s.succ)).re : ℂ) • responseSinglePauli s.succ

private theorem responseChartPauliPair_prod (rs : Fin 3 × Fin 3) :
    responseChartPauliPair (finProdFinEquiv rs) = (rs.1.succ, rs.2.succ) :=
  (by decide +kernel : ∀ rs : Fin 3 × Fin 3,
    responseChartPauliPair (finProdFinEquiv rs) = (rs.1.succ, rs.2.succ)) rs

/-- Split the Pauli expansion into the scalar, the two local terms, and the nine interactions. -/
theorem responsePauli_decomposition (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.IsHermitian) :
    A = (responsePauliScalar A : ℂ) • 1 + responsePairLeft (responsePauliLeft A) +
      responsePairRight (responsePauliRight A) +
      ∑ a : Fin 9, ((responsePauliProductCoordinate A (responseChartPauliPair a)).re : ℂ) •
        responsePauliProduct (responseChartPauliPair a) := by
  let f (a b : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
    ((responsePauliProductCoordinate A (a, b)).re : ℂ) • responsePauliProduct (a, b)
  have h : (∑ a : Fin 4, ∑ b : Fin 4, f a b) = A := by
    simpa only [Fintype.sum_prod_type] using responsePauliProduct_expansion_real A hA
  have hI : responseSinglePauli 0 = 1 := by rw [responseSinglePauli_values]; rfl
  have h0 : f 0 0 = (responsePauliScalar A : ℂ) • 1 := by
    dsimp only [f, responsePauliScalar]
    rw [responsePauliProduct_matrix, hI, Matrix.one_kronecker_one]
    rw [Matrix.reindex_apply, Matrix.submatrix_one_equiv]
  have hL : (∑ a : Fin 3, f a.succ 0) = responsePairLeft (responsePauliLeft A) := by
    rw [responsePauliLeft, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [f]
    rw [map_smul, responsePauliProduct_matrix, hI]
    rfl
  have hR : (∑ b : Fin 3, f 0 b.succ) = responsePairRight (responsePauliRight A) := by
    rw [responsePauliRight, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [f]
    rw [map_smul, responsePauliProduct_matrix, hI]
    rfl
  have hLR : (∑ a : Fin 3, ∑ b : Fin 3, f a.succ b.succ) =
      ∑ a : Fin 9, ((responsePauliProductCoordinate A (responseChartPauliPair a)).re : ℂ) •
        responsePauliProduct (responseChartPauliPair a) := by
    have hf := Fintype.sum_equiv (finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9)
      (fun rs => f rs.1.succ rs.2.succ)
      (fun a => ((responsePauliProductCoordinate A (responseChartPauliPair a)).re : ℂ) •
        responsePauliProduct (responseChartPauliPair a)) (fun rs => by
        rw [responseChartPauliPair_prod])
    simpa only [Fintype.sum_prod_type] using hf
  calc
    A = ∑ a : Fin 4, ∑ b : Fin 4, f a b := h.symm
    _ = _ := by
      simp only [Fin.sum_univ_succ (n := 3), Finset.sum_add_distrib, h0, hL, hR, hLR]
      abel

private theorem responseSinglePauli_isHermitian (r : Fin 3) : (responseSinglePauli r.succ).IsHermitian := by
  rw [responseSinglePauli_values]
  fin_cases r
  · exact pauliMat_isHermitian .X
  · exact pauliMat_isHermitian .Y
  · exact pauliMat_isHermitian .Z

theorem responsePauliLeft_isHermitian (A : Matrix (Fin 4) (Fin 4) ℂ) :
    (responsePauliLeft A).IsHermitian := by
  rw [Matrix.IsHermitian, responsePauliLeft, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun r _ =>
    ((responseSinglePauli_isHermitian r).smul (Complex.conj_ofReal _)).eq

theorem responsePauliRight_isHermitian (A : Matrix (Fin 4) (Fin 4) ℂ) :
    (responsePauliRight A).IsHermitian := by
  rw [Matrix.IsHermitian, responsePauliRight, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun r _ =>
    ((responseSinglePauli_isHermitian r).smul (Complex.conj_ofReal _)).eq

end

end QMA1D

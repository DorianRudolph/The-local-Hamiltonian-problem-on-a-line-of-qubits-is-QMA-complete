import QMA1D.ResponseResidualFrobenius

/-! Block decomposition of the numerical witness checks. -/

namespace QMA1D

open Matrix

/-- Decompose the sparse row range into the witness's groups of 64 consecutive rows. -/
theorem response_sum_witness_rows {α : Type*} [AddCommMonoid α] (f : Fin 65472 → α) :
    (∑ i, f i) = ∑ b : Fin 1023, ∑ k : Fin 64, f (finProdFinEquiv (b, k)) := by
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin 1023 × Fin 64 ≃ Fin 65472) f,
    Fintype.sum_prod_type]

/-- Squared Frobenius numerator contributed by one group of witness rows. -/
def responseResidualBlockSquare {n : Type*} [Fintype n]
    (R : Matrix (Fin 65472) n GaussianInt) (b : Fin 1023) : ℤ :=
  ∑ k : Fin 64, ∑ j : n,
    ((R (finProdFinEquiv (b, k)) j).re ^ 2 + (R (finProdFinEquiv (b, k)) j).im ^ 2)

theorem responseIntegerFrobeniusSq_blocks {n : Type*} [Fintype n]
    (R : Matrix (Fin 65472) n GaussianInt) :
    responseIntegerFrobeniusSq R = ∑ b, responseResidualBlockSquare R b := by
  exact response_sum_witness_rows _

theorem responseIntegerFrobeniusSq_le_of_block_caps {n : Type*} [Fintype n]
    (R : Matrix (Fin 65472) n GaussianInt) (cap : Fin 1023 → ℤ) {threshold : ℤ}
    (hLocal : ∀ b, responseResidualBlockSquare R b ≤ cap b) (hSum : ∑ b, cap b ≤ threshold) :
    responseIntegerFrobeniusSq R ≤ threshold := by
  rw [responseIntegerFrobeniusSq_blocks]
  exact (Finset.sum_le_sum (fun b _ => hLocal b)).trans hSum

end QMA1D

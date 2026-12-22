import QMA1D.ResponseWitnessComputation
import QMA1D.ResponseResidualBlocks

/-! Block decomposition of the dyadic Gram estimate. -/

namespace QMA1D

open Matrix

set_option exponentiation.threshold 2048

/-- The contribution of a single witness row to the integer Gram estimate.
The second matrix argument can reuse the computed operator action. -/
def responseGramRowContribution (X DX : Matrix (Fin 65472) (Fin 24) GaussianInt) (r : Fin 65472) :
    Matrix (Fin 24) (Fin 24) GaussianInt :=
  fun i j =>
    (2 : GaussianInt)^62 *
      (star (responseNumericalSourceNumerator r i) * X r j +
        star (X r i) * responseNumericalSourceNumerator r j) -
    star (X r i) * DX r j

/-- The integer Gram terms contributed by one group of 64 witness rows. -/
def responseGramBlock (X DX : Matrix (Fin 65472) (Fin 24) GaussianInt) (b : Fin 1023) :
    Matrix (Fin 24) (Fin 24) GaussianInt :=
  ∑ k : Fin 64, responseGramRowContribution X DX (finProdFinEquiv (b, k))

theorem responseComputedGram_blocks (X : Matrix (Fin 65472) (Fin 24) GaussianInt) :
    responseComputedGram X = ∑ b, responseGramBlock X (responseComputedAction X) b := by
  apply Matrix.ext
  intro i j
  simp only [responseGramBlock, Matrix.sum_apply]
  simp only [responseComputedGram, responseGramRowContribution, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply]
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact response_sum_witness_rows (fun r => responseGramRowContribution X (responseComputedAction X) r i j)

/-- A table of exact block contributions proves the complete Gram estimator equality. -/
theorem responseComputedGram_eq_of_blocks
    (X : Matrix (Fin 65472) (Fin 24) GaussianInt)
    (blocks : Fin 1023 → Matrix (Fin 24) (Fin 24) GaussianInt)
    (hLocal : ∀ b, responseGramBlock X (responseComputedAction X) b = blocks b)
    (hTotal : ∑ b, blocks b = responseGramNumerator) :
    responseComputedGram X = responseGramNumerator := by
  rw [responseComputedGram_blocks, ← hTotal]
  exact Finset.sum_congr rfl fun b _ => hLocal b

/-- Kernel-checked residual caps and Gram contributions for the stored witness imply
the physical response chart once the block totals meet the two integer checks. -/
theorem certifiedPhysicalResponseChart_of_stored_blocks
    (cap : Fin 1023 → ℤ) (gram : Fin 1023 → Matrix (Fin 24) (Fin 24) GaussianInt)
    (hLocalResidual : ∀ b,
      responseResidualBlockSquare (responseComputedResidual responseStoredWitnessNumerator) b ≤ cap b)
    (hTotalResidual : ∑ b, cap b ≤ (2 : ℤ)^544)
    (hLocalGram : ∀ b,
      responseGramBlock responseStoredWitnessNumerator
        (responseComputedAction responseStoredWitnessNumerator) b = gram b)
    (hTotalGram : ∑ b, gram b = responseGramNumerator)
    (t : Fin 9 → ℝ) (ht : ‖t‖ ≤ responseChartTargetScale) :
    (∃! x, responseChartBox x ∧ responseQuadratic (responseGramForms responsePhysicalGram) x = t) ∧
      ∀ x, responseChartBox x → IsUnit (responseJacobian responseFree
        (responseGramForms responsePhysicalGram) x) := by
  refine certifiedPhysicalResponseChart_of_integer_witness responseStoredWitnessNumerator ?_ ?_ t ht
  · rw [← responseComputedResidual_correct]
    exact responseIntegerFrobeniusSq_le_of_block_caps _ _ hLocalResidual hTotalResidual
  · rw [← responseComputedGram_correct]
    exact responseComputedGram_eq_of_blocks _ _ hLocalGram hTotalGram


set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
/-- Reduce an off-diagonal entry of the first Gram block for the supplied witness. -/
theorem responseStoredGramBlock_sample :
    responseGramBlock responseStoredWitnessNumerator
      (responseComputedAction responseStoredWitnessNumerator) 0 0 23 =
    ⟨592790053006184767297280506253065396636691226396010007025184003367591143245664507691008762094, 897503022197402506011969609115331668264893181734035761002915898433933044063976267720633562520⟩ := by
  decide +kernel

end QMA1D

import QMA1D.ResponseChunkedResidual
import QMA1D.ResponsePackedGramBound

/-! A physical response certificate from checked short chunks of the supplied witness. -/

namespace QMA1D

open Matrix

/-- Each action chunk can be compared independently with the numerical candidate word. -/
def responseActionChunkMatches (data : Fin 1024 → ℕ × ℕ) (c : Fin 1024) : Prop :=
  (responseActionChunkCandidate (data c)).packed 1920 64 = responseChunkedWitnessAction c

noncomputable instance (data : Fin 1024 → ℕ × ℕ) (c : Fin 1024) :
    Decidable (responseActionChunkMatches data c) := by
  unfold responseActionChunkMatches
  infer_instance

theorem responseResidualOfChunkData_eq (data : Fin 1024 → ℕ × ℕ)
    (h : ∀ c, responseActionChunkMatches data c) :
    responseResidualOfChunkData data = responseComputedResidual responseWholeWitnessNumerator := by
  apply Matrix.ext
  intro i j
  exact responseResidualOfChunkData_entry data i j (h (responseActionChunkIndex i))

noncomputable def responsePackedGramBlockOfChunks (data : Fin 1024 → ℕ × ℕ) (b : Fin 1023) :
    GaussianInt :=
  ∑ k : Fin 64,
    let r := finProdFinEquiv (b, k)
    responsePackedGramRowWithResidual (responseChunkedWitnessEntry r) (responseResidualOfChunkData data r) r

theorem responsePackedGramBlockOfChunks_eq (data : Fin 1024 → ℕ × ℕ)
    (h : ∀ c, responseActionChunkMatches data c) (b : Fin 1023) :
    responsePackedGramBlockOfChunks data b = responsePackMatrix responseGramPackingRadius
      (responseGramBlock responseWholeWitnessNumerator (responseComputedAction responseWholeWitnessNumerator) b) := by
  unfold responsePackedGramBlockOfChunks responseGramBlock
  rw [responseResidualOfChunkData_eq data h, responsePackMatrix_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  have he : responseChunkedWitnessEntry (finProdFinEquiv (b, k)) =
      responseWholeWitnessNumerator (finProdFinEquiv (b, k)) :=
    funext (responseChunkedWitnessEntry_eq (finProdFinEquiv (b, k)))
  rw [he, responsePackedGramRowWithResidual_correct]

theorem certifiedPhysicalResponseChart_of_chunk_checks
    (data : Fin 1024 → ℕ × ℕ) (hChunks : ∀ c, responseActionChunkMatches data c)
    (hResidual : ∀ b,
      responseResidualBlockSquare (responseResidualOfChunkData data) b ≤ responseStoredResidualCap b)
    (hGram : (∑ b, responsePackedGramBlockOfChunks data b) =
      responsePackMatrix responseGramPackingRadius responseGramNumerator)
    (t : Fin 9 → ℝ) (ht : ‖t‖ ≤ responseChartTargetScale) :
    (∃! x, responseChartBox x ∧ responseQuadratic (responseGramForms responsePhysicalGram) x = t) ∧
      ∀ x, responseChartBox x → IsUnit (responseJacobian responseFree
        (responseGramForms responsePhysicalGram) x) := by
  refine certifiedPhysicalResponseChart_of_integer_witness responseWholeWitnessNumerator ?_ ?_ t ht
  · rw [← responseComputedResidual_correct, ← responseResidualOfChunkData_eq data hChunks]
    exact responseIntegerFrobeniusSq_le_of_block_caps _ _ hResidual responseStoredResidualCap_total
  · rw [← responseComputedGram_correct]
    apply responseComputedGram_of_packed_total_of_bound _
      responseWholeWitnessNumerator_component_bound
    rw [responseComputedGram_blocks, responsePackMatrix_sum]
    simpa only [responsePackedGramBlockOfChunks_eq data hChunks] using hGram

end QMA1D

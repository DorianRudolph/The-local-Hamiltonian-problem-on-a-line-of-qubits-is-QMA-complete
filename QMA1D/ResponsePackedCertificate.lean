import QMA1D.ResponsePackedActionTable
import QMA1D.ResponsePackedGramBound

/-! The finite packed checks suffice to establish the physical response chart. -/

namespace QMA1D

open Matrix

/-- Packed Gram contribution computed from the candidate actions for one block. -/
noncomputable def responsePackedGramCandidateBlock (b : Fin 1023) : GaussianInt :=
  ∑ k : Fin 64,
    let r := finProdFinEquiv (b, k)
    responsePackedGramRow (responsePackedActionCandidate r) r

theorem responsePackedGramCandidateBlock_correct (b : Fin 1023)
    (h : responsePackedActionBlockMatches b) :
    responsePackedGramCandidateBlock b =
      responsePackMatrix responseGramPackingRadius
        (responseGramBlock responseStoredWitnessNumerator
          (responseComputedAction responseStoredWitnessNumerator) b) :=
  responsePackedGramBlock_correct b
    (fun k => responsePackedActionCandidate (finProdFinEquiv (b, k))) h

theorem responsePackedGramCandidate_total_correct
    (h : ∀ b, responsePackedActionBlockMatches b) :
    (∑ b, responsePackedGramCandidateBlock b) =
      responsePackMatrix responseGramPackingRadius
        (responseComputedGram responseStoredWitnessNumerator) := by
  rw [responseComputedGram_blocks, responsePackMatrix_sum]
  exact Finset.sum_congr rfl fun b _ => responsePackedGramCandidateBlock_correct b (h b)

/-- The check of a packed Gram total replaces individual checks of the 576 entries. -/
theorem certifiedPhysicalResponseChart_of_packed_checks
    (hRows : ∀ b, responsePackedActionBlockMatches b)
    (hCaps : ∀ b, responsePackedResidualCapMatches b)
    (hGram : (∑ b, responsePackedGramCandidateBlock b) =
      responsePackMatrix responseGramPackingRadius responseGramNumerator)
    (t : Fin 9 → ℝ) (ht : ‖t‖ ≤ responseChartTargetScale) :
    (∃! x, responseChartBox x ∧ responseQuadratic (responseGramForms responsePhysicalGram) x = t) ∧
      ∀ x, responseChartBox x → IsUnit (responseJacobian responseFree
        (responseGramForms responsePhysicalGram) x) := by
  refine certifiedPhysicalResponseChart_of_integer_witness responseStoredWitnessNumerator ?_ ?_ t ht
  · rw [← responseComputedResidual_correct]
    exact responseIntegerFrobeniusSq_le_of_block_caps _ _
      (fun b => responsePackedResidualCapMatches_sound b (hRows b) (hCaps b))
      responseStoredResidualCap_total
  · rw [← responseComputedGram_correct]
    apply responseComputedGram_of_packed_total
    exact (responsePackedGramCandidate_total_correct hRows).symm.trans hGram

end QMA1D

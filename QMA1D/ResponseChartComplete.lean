import QMA1D.ResponseChunkedGramComplete
import QMA1D.ResponseChunkedResidualComplete

/-! The physical local inverse obtained from all of the exact witness comparisons. -/

namespace QMA1D

theorem certifiedPhysicalResponseChart (t : Fin 9 → ℝ) (ht : ‖t‖ ≤ responseChartTargetScale) :
    (∃! x, responseChartBox x ∧ responseQuadratic (responseGramForms responsePhysicalGram) x = t) ∧
      ∀ x, responseChartBox x → IsUnit (responseJacobian responseFree
        (responseGramForms responsePhysicalGram) x) :=
  certifiedPhysicalResponseChart_of_chunk_checks responseActionChunkTable
    responseActionChunkTable_complete responseResidualChunkTable_complete
    responsePackedGramChunkTable_complete t ht

end QMA1D

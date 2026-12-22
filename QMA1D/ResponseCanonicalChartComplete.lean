import QMA1D.ResponseCanonicalChart
import QMA1D.ResponseChartComplete

/-! The exact witness checks also certify the chart in canonical polar coordinates. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

theorem responseCanonicalGram_enclosure :
    ‖responseCanonicalGram-responseGramApproximation‖ ≤ responseChartError := by
  have hGram : responseWitnessGramNumerator responseWholeWitnessNumerator = responseGramNumerator := by
    rw [← responseComputedGram_correct]
    apply responseComputedGram_of_packed_total_of_bound _
      responseWholeWitnessNumerator_component_bound
    rw [responseComputedGram_blocks, responsePackMatrix_sum]
    simpa only [responsePackedGramBlockOfChunks_eq responseActionChunkTable
      responseActionChunkTable_complete] using responsePackedGramChunkTable_complete
  have hResidual : responseIntegerFrobeniusSq
      (responseWitnessResidualNumerator responseWholeWitnessNumerator) ≤ (2 : ℤ)^544 := by
    rw [← responseComputedResidual_correct, ← responseResidualOfChunkData_eq responseActionChunkTable
      responseActionChunkTable_complete]
    exact responseIntegerFrobeniusSq_le_of_block_caps _ _ responseResidualChunkTable_complete
      responseStoredResidualCap_total
  refine responseCanonicalGram_enclosure_of_witness
    (responseNumericalWitness responseWholeWitnessNumerator) ?_ ?_
  · rw [responseWitnessGramNumerator_correct, hGram]
    apply Matrix.ext
    intro i j
    simp [responseGramApproximation, div_eq_mul_inv, mul_comm]
  · have hNorm := responseResidualNorm_of_integer_frobenius _ hResidual
    rw [← responseWitnessResidualNumerator_correct] at hNorm
    let R := responseDyadicSource - responseDyadicHamiltonian responseCalibrationEnergy *
      responseNumericalWitness responseWholeWitnessNumerator
    have hReindex : ‖R.submatrix responseCertificateRowEquiv.symm (fun j => j)‖ = ‖R‖ := by
      change ‖Matrix.reindex responseCertificateRowEquiv (Equiv.refl (Fin 24)) R‖ = ‖R‖
      rw [← operatorNorm_eq_l2, operatorNorm_reindex, operatorNorm_eq_l2]
    change ‖R‖ ≤ _
    rw [← hReindex]
    exact hNorm

theorem certifiedCanonicalResponseChart (t : Fin 9 → ℝ) (ht : ‖t‖ ≤ responseChartTargetScale) :
    (∃! x, responseChartBox x ∧ responseQuadratic (responseGramForms responseCanonicalGram) x = t) ∧
      ∀ x, responseChartBox x → IsUnit (responseJacobian responseFree
        (responseGramForms responseCanonicalGram) x) :=
  certifiedResponseGramChart _ responseCanonicalGram_hermitian responseCanonicalGram_enclosure t ht

end QMA1D

import QMA1D.ResponsePackedActionTable

/-! Exact packed checks of the first four groups of 64 witness rows. -/

namespace QMA1D

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem responsePackedResidualChecks_prefix (b : Fin 4) :
    let k : Fin 1023 := ⟨b.val, by omega⟩
    responsePackedActionBlockMatches k ∧ responsePackedResidualCapMatches k := by
  fin_cases b <;> decide +kernel

/-- The stored caps cover the first 256 rows of the published residual. -/
theorem responseStoredResidualBlock_prefix (b : Fin 4) :
    let k : Fin 1023 := ⟨b.val, by omega⟩
    responseResidualBlockSquare (responseComputedResidual responseStoredWitnessNumerator) k ≤
      responseStoredResidualCap k := by
  let k : Fin 1023 := ⟨b.val, by omega⟩
  have h := responsePackedResidualChecks_prefix b
  exact responsePackedResidualCapMatches_sound k h.1 h.2

end QMA1D

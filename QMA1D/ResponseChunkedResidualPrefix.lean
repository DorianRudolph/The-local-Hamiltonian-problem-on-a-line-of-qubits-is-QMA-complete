import QMA1D.ResponseChunkedActionPrefix

/-! The squared residual caps covered by the first 32 verified physical chunks. -/

namespace QMA1D

open Matrix

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem responseChunkedResidualCap_prefix (b : Fin 31) :
    responseResidualBlockSquare (responseResidualOfChunkData responseActionChunkTable)
      ⟨b.val, by omega⟩ ≤ responseStoredResidualCap ⟨b.val, by omega⟩ := by
  fin_cases b <;> decide +kernel

/-- Thirty-one residual blocks in the original witness order have checked squared caps. -/
theorem responseChunkedResidualBlock_prefix (b : Fin 31) :
    responseResidualBlockSquare (responseComputedResidual responseWholeWitnessNumerator)
      ⟨b.val, by omega⟩ ≤ responseStoredResidualCap ⟨b.val, by omega⟩ := by
  refine (responseResidualBlockSquare_of_chunkData responseActionChunkTable ⟨b.val, by omega⟩ ?_).ge.trans
    (responseChunkedResidualCap_prefix b)
  intro k
  let i := finProdFinEquiv ((⟨b.val, by omega⟩ : Fin 1023), k)
  let c := responseActionChunkIndex i
  have hc : c.val < 32 := by
    change (responseCertificateFullRow i).val / 64 < 32
    apply Nat.div_lt_of_lt_mul
    change i.val / 8184 * 8192 + (i.val / 8 % 1023 + 1) * 8 + i.val % 8 < 64 * 32
    simp only [i, finProdFinEquiv_apply_val]
    omega
  exact responseActionChunkTable_prefix ⟨c.val, hc⟩

end QMA1D

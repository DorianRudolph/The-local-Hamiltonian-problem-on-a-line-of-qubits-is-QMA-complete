import QMA1D.ResponseChunkedActionTable
import QMA1D.ResponseChunkedCertificate

namespace QMA1D

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem responseResidualChunkTable_group_06 (r : Fin 32) :
    responseResidualBlockSquare (responseResidualOfChunkData responseActionChunkTable)
      ⟨192 + r.val, by omega⟩ ≤ responseStoredResidualCap ⟨192 + r.val, by omega⟩ := by
  fin_cases r <;> decide +kernel

end QMA1D

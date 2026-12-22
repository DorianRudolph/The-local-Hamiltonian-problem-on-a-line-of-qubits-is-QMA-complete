import QMA1D.ResponseChunkedActionTable
import QMA1D.ResponseChunkedCertificate

namespace QMA1D

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem responseResidualChunkTable_group_31 (r : Fin 31) :
    responseResidualBlockSquare (responseResidualOfChunkData responseActionChunkTable)
      ⟨992 + r.val, by omega⟩ ≤ responseStoredResidualCap ⟨992 + r.val, by omega⟩ := by
  fin_cases r <;> decide +kernel

end QMA1D

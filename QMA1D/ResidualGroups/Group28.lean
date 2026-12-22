import QMA1D.ResponseChunkedActionTable
import QMA1D.ResponseChunkedCertificate

namespace QMA1D

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem responseResidualChunkTable_group_28 (r : Fin 32) :
    responseResidualBlockSquare (responseResidualOfChunkData responseActionChunkTable)
      ⟨896 + r.val, by omega⟩ ≤ responseStoredResidualCap ⟨896 + r.val, by omega⟩ := by
  fin_cases r <;> decide +kernel

end QMA1D

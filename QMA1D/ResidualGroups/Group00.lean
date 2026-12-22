import QMA1D.ResponseChunkedActionTable
import QMA1D.ResponseChunkedCertificate

namespace QMA1D

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem responseResidualChunkTable_group_00 (r : Fin 1) :
    responseResidualBlockSquare (responseResidualOfChunkData responseActionChunkTable)
      ⟨31 + r.val, by omega⟩ ≤ responseStoredResidualCap ⟨31 + r.val, by omega⟩ := by
  fin_cases r <;> decide +kernel

end QMA1D

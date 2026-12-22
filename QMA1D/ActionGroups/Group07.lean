import QMA1D.ResponseChunkedActionTable
import QMA1D.ResponseChunkedCertificate

namespace QMA1D

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem responseActionChunkTable_group_07 (r : Fin 32) :
    responseActionChunkMatches responseActionChunkTable ⟨224 + r.val, by omega⟩ := by
  fin_cases r <;> decide +kernel

end QMA1D

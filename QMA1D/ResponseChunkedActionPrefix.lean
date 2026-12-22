import QMA1D.ResponseChunkedActionTable
import QMA1D.ResponseChunkedCertificate

/-! Kernel checks of the first 32 packed output chunks. -/

namespace QMA1D

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem responseActionChunkTable_prefix (c : Fin 32) :
    responseActionChunkMatches responseActionChunkTable ⟨c.val, by omega⟩ := by
  fin_cases c <;> decide +kernel

end QMA1D

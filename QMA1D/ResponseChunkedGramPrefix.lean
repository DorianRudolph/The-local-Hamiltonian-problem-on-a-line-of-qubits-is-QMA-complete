import QMA1D.ResponseChunkedGramCheck

/-! Kernel checks of eight Gram words from the full candidate table. -/

namespace QMA1D

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem responseGramChunkTable_prefix (b : Fin 8) :
    responseGramChunkMatches ⟨b.val, by omega⟩ := by
  fin_cases b <;> decide +kernel

end QMA1D

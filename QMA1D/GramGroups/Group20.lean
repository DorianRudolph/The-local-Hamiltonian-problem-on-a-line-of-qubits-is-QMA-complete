import QMA1D.ResponseChunkedGramConvolution
import QMA1D.ResponseChunkedGramCheck

namespace QMA1D

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 4096 in
theorem responseGramChunkTable_group_20 (r : Fin 32) :
    responseGramChunkMatches ⟨640 + r.val, by omega⟩ := by
  apply responseGramChunkShiftCheck_correct
  fin_cases r <;> decide +kernel

end QMA1D

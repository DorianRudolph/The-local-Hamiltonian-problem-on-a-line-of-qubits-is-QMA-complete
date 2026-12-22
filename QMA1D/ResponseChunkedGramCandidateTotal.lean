import QMA1D.ResponseChunkedGramCheck

/-! The exact total of the candidate Gram words from the supplied integer data. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem responseGramChunkTable_total :
    (∑ b, responseGramChunkTable b) =
      responsePackMatrix responseGramPackingRadius responseGramNumerator := by
  decide +kernel

end QMA1D

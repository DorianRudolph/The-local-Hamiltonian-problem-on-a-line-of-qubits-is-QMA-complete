import QMA1D.ResponseChunkedActionData

/-! Exact candidate output words in physical chunk order. -/

namespace QMA1D

set_option maxHeartbeats 0 in
private noncomputable def responseCandidateActionChunks : Array (Array (ℕ × ℕ)) :=
  deriveResponseActionChunkTable "../data/active_inverse_witness.bin"

noncomputable def responseActionChunkTable (c : Fin 1024) : ℕ × ℕ :=
  (responseCandidateActionChunks[c.val / 32]!)[c.val % 32]!

end QMA1D

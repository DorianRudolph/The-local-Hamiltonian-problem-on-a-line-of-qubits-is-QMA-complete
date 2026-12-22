import QMA1D.ResponseChunkedActionData

/-! Two complete checked output chunks covering the next residual block. -/

namespace QMA1D

set_option maxHeartbeats 0 in
noncomputable def responseActionChunkFourRaw : ℕ × ℕ :=
  deriveResponseActionChunk "../data/active_inverse_witness.bin" chunk 4

set_option maxHeartbeats 0 in
noncomputable def responseActionChunkFiveRaw : ℕ × ℕ :=
  deriveResponseActionChunk "../data/active_inverse_witness.bin" chunk 5

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem responseActionChunk_four_checked :
    (responseActionChunkCandidate responseActionChunkFourRaw).packed 1920 64 =
      responseChunkedWitnessAction 4 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem responseActionChunk_five_checked :
    (responseActionChunkCandidate responseActionChunkFiveRaw).packed 1920 64 =
      responseChunkedWitnessAction 5 := by
  decide +kernel

end QMA1D

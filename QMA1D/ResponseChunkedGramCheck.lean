import QMA1D.ResponseChunkedGramTable
import QMA1D.ResponseChunkedActionTable

/-! Blockwise checks for reconstructing the exact Gram word of the witness. -/

namespace QMA1D

open Matrix

def responseGramChunkMatches (b : Fin 1023) : Prop :=
  responsePackedGramBlockOfChunks responseActionChunkTable b = responseGramChunkTable b

noncomputable instance (b : Fin 1023) : Decidable (responseGramChunkMatches b) := by
  unfold responseGramChunkMatches
  infer_instance

theorem responsePackedGram_total_of_table
    (hBlocks : ∀ b, responseGramChunkMatches b)
    (hTotal : (∑ b, responseGramChunkTable b) =
      responsePackMatrix responseGramPackingRadius responseGramNumerator) :
    (∑ b, responsePackedGramBlockOfChunks responseActionChunkTable b) =
      responsePackMatrix responseGramPackingRadius responseGramNumerator := by
  exact (Finset.sum_congr rfl fun b _ => hBlocks b).trans hTotal

end QMA1D

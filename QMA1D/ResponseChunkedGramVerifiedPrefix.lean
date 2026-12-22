import QMA1D.ResponseChunkedGramPrefix
import QMA1D.ResponseChunkedGramSamples

/-! The first eight Gram blocks checked against the physical witness action. -/

namespace QMA1D

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem responsePhysicalGramBlock_firstEight (b : Fin 8) :
    let b' : Fin 1023 := ⟨b.val, by omega⟩
    responsePackMatrix responseGramPackingRadius
      (responseGramBlock responseWholeWitnessNumerator (responseComputedAction responseWholeWitnessNumerator) b') =
      responseGramChunkTable b' := by
  intro b'
  have hRows : ∀ (k : Fin 8) (r : Fin 64),
      (responseActionChunkIndex (finProdFinEquiv ((⟨k.val, by omega⟩ : Fin 1023), r))).val < 32 := by
    decide +kernel
  rw [← responsePackedGramBlockOfChunks_eq_of_rows responseActionChunkTable b']
  · exact responseGramChunkTable_prefix b
  · intro r
    exact responseActionChunkTable_prefix ⟨_, hRows b r⟩

end QMA1D

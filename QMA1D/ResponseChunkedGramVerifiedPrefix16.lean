import QMA1D.ResponseBlockCoverage
import QMA1D.ResponseChunkedGramVerifiedPrefix
import QMA1D.ResponseChunkedRowBound
import QMA1D.GramGroups.Group00B

/-! The first sixteen Gram blocks checked against the physical witness action. -/

namespace QMA1D

theorem responsePhysicalGramBlock_firstSixteen (b : Fin 16) :
    let b' : Fin 1023 := ⟨b.val, by omega⟩
    responsePackMatrix responseGramPackingRadius
      (responseGramBlock responseWholeWitnessNumerator (responseComputedAction responseWholeWitnessNumerator) b') =
      responseGramChunkTable b' := by
  intro b'
  have hGram : ∀ b : Fin 1023, b.val < 16 → responseGramChunkMatches b :=
    responseCoveredPrefix_extend (start := 8) (length := 8) responseGramChunkMatches (by decide)
      (fun b hb => responseGramChunkTable_prefix ⟨b.val, hb⟩) responseGramChunkTable_group_00B
  rw [← responsePackedGramBlockOfChunks_eq_of_rows responseActionChunkTable b']
  · exact hGram b' b.isLt
  · intro r
    have h := responseActionChunkIndex_le_block_succ b' r
    have hsmall : (responseActionChunkIndex (finProdFinEquiv (b', r))).val < 32 := by
      have hb := b.isLt
      change (responseActionChunkIndex (finProdFinEquiv (b', r))).val ≤ b.val + 1 at h
      omega
    exact responseActionChunkTable_prefix ⟨_, hsmall⟩

end QMA1D

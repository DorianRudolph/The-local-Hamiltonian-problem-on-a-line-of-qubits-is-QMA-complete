import QMA1D.ResponseChunkedGramVerifiedPrefix16
import QMA1D.GramGroups.Group00C
import QMA1D.GramGroups.Group00D
import QMA1D.ActionGroups.Group01

/-! The first full group of Gram comparisons in the physical response certificate. -/

namespace QMA1D

theorem responsePhysicalGramBlock_firstThirtyTwo (b : Fin 32) :
    let b' : Fin 1023 := ⟨b.val, by omega⟩
    responsePackMatrix responseGramPackingRadius
      (responseGramBlock responseWholeWitnessNumerator (responseComputedAction responseWholeWitnessNumerator) b') =
        responseGramChunkTable b' := by
  intro b'
  have hGram16 : ∀ b : Fin 1023, b.val < 16 → responseGramChunkMatches b :=
    responseCoveredPrefix_extend (start := 8) (length := 8) responseGramChunkMatches (by decide)
      (fun b hb => responseGramChunkTable_prefix ⟨b.val, hb⟩) responseGramChunkTable_group_00B
  have hGram24 : ∀ b : Fin 1023, b.val < 24 → responseGramChunkMatches b :=
    responseCoveredPrefix_extend (start := 16) (length := 8) responseGramChunkMatches (by decide)
      hGram16 responseGramChunkTable_group_00C
  have hGram32 : ∀ b : Fin 1023, b.val < 32 → responseGramChunkMatches b :=
    responseCoveredPrefix_extend (start := 24) (length := 8) responseGramChunkMatches (by decide)
      hGram24 responseGramChunkTable_group_00D
  have hAction : ∀ c : Fin 1024, c.val < 64 → responseActionChunkMatches responseActionChunkTable c :=
    responseCoveredPrefix_extend (start := 32) (length := 32)
      (responseActionChunkMatches responseActionChunkTable) (by decide)
      (fun c hc => responseActionChunkTable_prefix ⟨c.val, hc⟩) responseActionChunkTable_group_01
  rw [← responsePackedGramBlockOfChunks_eq_of_rows responseActionChunkTable b']
  · exact hGram32 b' b.isLt
  · intro r
    apply hAction
    have h := responseActionChunkIndex_le_block_succ b' r
    have hb := b.isLt
    change (responseActionChunkIndex (finProdFinEquiv (b', r))).val ≤ b.val + 1 at h
    omega

end QMA1D

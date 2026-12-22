import QMA1D.ResponseChunkedActionSamples
import QMA1D.ResponsePackedCheck

/-! Residual checks from short verified output chunks. -/

namespace QMA1D

open Matrix

set_option exponentiation.threshold 4096

theorem responseWholeWitnessNumerator_component_bound (i : Fin 65472) (j : Fin 24) :
    responseComponentBound (responseWholeWitnessNumerator i j) (2^63) :=
  ⟨responseWideWitnessWord_bound _ _, responseWideWitnessWord_bound _ _⟩

noncomputable def responseChunkedWitnessEntry (i : Fin 65472) (j : Fin 24) : GaussianInt :=
  responsePackedActionDigit
    (responseBiasedChunkRow 1920 6 responseChunkedWitnessWord (responseCertificateFullRow i).val) j

theorem responseChunkedWitnessEntry_eq (i : Fin 65472) (j : Fin 24) :
    responseChunkedWitnessEntry i j = responseWholeWitnessNumerator i j := by
  let r := responseCertificateFullRow i
  have h := responseWholeWitnessWordsFromData_lift responseWholeWitnessRaw r.val r.isLt
  have hre (k : Fin 24) :
      -(responseWitnessRadius : ℤ) ≤ (responseWholeWitnessNumerator i k).re ∧
        (responseWholeWitnessNumerator i k).re < responseWitnessRadius := by
    have hh := abs_le.mp (responseWholeWitnessNumerator_component_bound i k).1
    norm_num [responseWitnessRadius] at hh ⊢
    omega
  have him (k : Fin 24) :
      -(responseWitnessRadius : ℤ) ≤ (responseWholeWitnessNumerator i k).im ∧
        (responseWholeWitnessNumerator i k).im < responseWitnessRadius := by
    have hh := abs_le.mp (responseWholeWitnessNumerator_component_bound i k).2
    norm_num [responseWitnessRadius] at hh ⊢
    omega
  unfold responseChunkedWitnessEntry
  change responsePackedActionDigit (responseBiasedChunkRow 1920 6 responseChunkedWitnessWord r.val) j = _
  rw [responseChunkedWitness_row _ r.isLt]
  change responsePackedActionDigit ((responseWholeWitnessWordsFromData responseWholeWitnessRaw).row
    1920 r.val) j = _
  rw [h, responseLiftWitness_full, ← responseWholeWitnessNumerator, responsePackedActionDigit, responsePackColumns_re,
    responsePackColumns_im, responseSignedUnpack_pack _ _ hre, responseSignedUnpack_pack _ _ him]

noncomputable def responseResidualOfChunkData (data : Fin 1024 → ℕ × ℕ)
    (i : Fin 65472) (j : Fin 24) : GaussianInt :=
  let a := (responseActionChunkCandidate (data (responseActionChunkIndex i))).row 1920
    (responseActionChunkLane i).val
  (2 : GaussianInt)^62 * responseNumericalSourceNumerator i j -
    ((2 : GaussianInt)^256 * responsePackedActionDigit a j +
      (responseCertificateShiftNum : GaussianInt) * responseChunkedWitnessEntry i j)

theorem responseResidualOfChunkData_entry (data : Fin 1024 → ℕ × ℕ)
    (i : Fin 65472) (j : Fin 24)
    (h : (responseActionChunkCandidate (data (responseActionChunkIndex i))).packed 1920 64 =
      responseChunkedWitnessAction (responseActionChunkIndex i)) :
    responseResidualOfChunkData data i j = responseComputedResidual responseWholeWitnessNumerator i j := by
  have hh (k : Fin 24) := responseFastStencilMultiply_component_bound responseWholeWitnessNumerator
    (2^63) (by positivity) responseWholeWitnessNumerator_component_bound i k
  have hre (k : Fin 24) :
      -(responseWitnessRadius : ℤ) ≤ (responseFastStencilMultiply responseWholeWitnessNumerator i k).re ∧
        (responseFastStencilMultiply responseWholeWitnessNumerator i k).re < responseWitnessRadius := by
    have he := abs_le.mp (hh k).1
    norm_num [responseWitnessRadius] at he ⊢
    omega
  have him (k : Fin 24) :
      -(responseWitnessRadius : ℤ) ≤ (responseFastStencilMultiply responseWholeWitnessNumerator i k).im ∧
        (responseFastStencilMultiply responseWholeWitnessNumerator i k).im < responseWitnessRadius := by
    have he := abs_le.mp (hh k).2
    norm_num [responseWitnessRadius] at he ⊢
    omega
  rw [responseResidualOfChunkData, responseActionChunkCandidate_retained _ _ h, responseChunkedWitnessEntry_eq,
    responsePackedActionDigit, responseFastStencilMultiply_unpack _ _ _ _ hre him]
  rfl

theorem responseResidualBlockSquare_of_chunkData (data : Fin 1024 → ℕ × ℕ) (b : Fin 1023)
    (h : ∀ k : Fin 64,
      let i := responseActionChunkIndex (finProdFinEquiv (b, k))
      (responseActionChunkCandidate (data i)).packed 1920 64 = responseChunkedWitnessAction i) :
    responseResidualBlockSquare (responseResidualOfChunkData data) b =
      responseResidualBlockSquare (responseComputedResidual responseWholeWitnessNumerator) b := by
  unfold responseResidualBlockSquare
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [responseResidualOfChunkData_entry _ _ _ (h k)]

private noncomputable def responseBlockFourChunkData (c : Fin 1024) : ℕ × ℕ :=
  if c = 4 then responseActionChunkFourRaw else responseActionChunkFiveRaw

private theorem responseBlockFour_chunkIndex :
    ∀ k : Fin 64,
      let c := responseActionChunkIndex (finProdFinEquiv ((4 : Fin 1023), k))
      c = 4 ∨ c = 5 := by
  decide +kernel

private theorem responseBlockFourChunkData_checked (k : Fin 64) :
    let i := responseActionChunkIndex (finProdFinEquiv ((4 : Fin 1023), k))
    (responseActionChunkCandidate (responseBlockFourChunkData i)).packed 1920 64 =
      responseChunkedWitnessAction i := by
  dsimp only
  have h := responseBlockFour_chunkIndex k
  rcases h with h | h
  · rw [h, responseBlockFourChunkData, ite_eq_left rfl, responseActionChunk_four_checked]
  · have hn : (5 : Fin 1024) ≠ 4 := by decide
    rw [h, responseBlockFourChunkData, ite_eq_right hn, responseActionChunk_five_checked]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The published cap covers the fifth residual block, using the chunked action. -/
theorem responseWholeResidualBlock_four :
    responseResidualBlockSquare (responseComputedResidual responseWholeWitnessNumerator) 4 ≤
      responseStoredResidualCap 4 := by
  rw [← responseResidualBlockSquare_of_chunkData responseBlockFourChunkData 4
    responseBlockFourChunkData_checked]
  decide +kernel

end QMA1D

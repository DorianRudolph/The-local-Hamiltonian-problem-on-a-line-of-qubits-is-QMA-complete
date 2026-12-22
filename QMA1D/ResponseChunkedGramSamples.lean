import QMA1D.ResponseChunkedActionPrefix

/-! A checked packed Gram contribution using the short output chunks. -/

namespace QMA1D

open Lean Lean.Elab Term

elab "deriveResponseGramBlock " path:str " block " b:num : term => do
  let bytes ← responseReadWitnessBytes path.getString
  let raw := fun i : Fin 65472 => responsePackWitnessRow bytes i.val
  let X : Matrix (Fin 65472) (Fin 24) GaussianInt := fun i j =>
    let w := raw i
    ⟨responseWideWitnessWord w j, responseWideWitnessWord (w >>> 1920) j⟩
  let Xp : Matrix (Fin 65472) Unit GaussianInt := fun i _ =>
    let w := raw i
    ⟨responseWideWitnessSigned w, responseWideWitnessSigned (w >>> 1920)⟩
  let a := responseFastStencilMultiply Xp
  let pack := ∑ k : Fin 64,
    let r := Fin.ofNat 65472 (64 * b.getNat + k.val)
    let e : Fin 24 → GaussianInt := fun j =>
      (2 : GaussianInt)^62 * responseNumericalSourceNumerator r j -
        ((2 : GaussianInt)^256 * responsePackedActionDigit (a r ()) j +
          (responseCertificateShiftNum : GaussianInt) * X r j)
    responsePackedGramRowWithResidual (X r) e r
  return mkApp3 (.const ``Zsqrtd.mk []) (mkIntLit (-1)) (mkIntLit pack.re) (mkIntLit pack.im)

set_option maxHeartbeats 0 in
noncomputable def responseGramBlockFourPacked : GaussianInt :=
  deriveResponseGramBlock "../data/active_inverse_witness.bin" block 4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem responseChunkedGramBlock_four_checked :
    responsePackedGramBlockOfChunks responseActionChunkTable 4 = responseGramBlockFourPacked := by
  decide +kernel

/-- A locally verified action suffices for the Gram contribution of its residual block. -/
theorem responsePackedGramBlockOfChunks_eq_of_rows (data : Fin 1024 → ℕ × ℕ) (b : Fin 1023)
    (h : ∀ k : Fin 64, responseActionChunkMatches data
      (responseActionChunkIndex (finProdFinEquiv (b, k)))) :
    responsePackedGramBlockOfChunks data b = responsePackMatrix responseGramPackingRadius
      (responseGramBlock responseWholeWitnessNumerator (responseComputedAction responseWholeWitnessNumerator) b) := by
  unfold responsePackedGramBlockOfChunks responseGramBlock
  rw [responsePackMatrix_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  let r := finProdFinEquiv (b, k)
  change responsePackedGramRowWithResidual (responseChunkedWitnessEntry r) (responseResidualOfChunkData data r) r = _
  have hx : responseChunkedWitnessEntry r = responseWholeWitnessNumerator r :=
    funext (responseChunkedWitnessEntry_eq r)
  have he : responseResidualOfChunkData data r = responseComputedResidual responseWholeWitnessNumerator r :=
    funext (fun j => responseResidualOfChunkData_entry data r j (h k))
  rw [hx, he, responsePackedGramRowWithResidual_correct]

private theorem responseActionChunk_blockFour_lt_prefix :
    ∀ k : Fin 64, (responseActionChunkIndex (finProdFinEquiv ((4 : Fin 1023), k))).val < 32 := by
  decide +kernel

theorem responseChunkedGramBlock_four :
    responsePackMatrix responseGramPackingRadius
      (responseGramBlock responseWholeWitnessNumerator (responseComputedAction responseWholeWitnessNumerator) 4) =
      responseGramBlockFourPacked := by
  rw [← responsePackedGramBlockOfChunks_eq_of_rows responseActionChunkTable 4]
  · exact responseChunkedGramBlock_four_checked
  · intro k
    exact responseActionChunkTable_prefix ⟨_, responseActionChunk_blockFour_lt_prefix k⟩

/-- Decoding any of the 576 packed digits gives its exact Gram entry. -/
theorem responseChunkedGramBlock_four_digit (i j : Fin 24) :
    ⟨responseSignedUnpack responseGramPackingRadius responseGramBlockFourPacked.re (finProdFinEquiv (i, j)),
      responseSignedUnpack responseGramPackingRadius responseGramBlockFourPacked.im (finProdFinEquiv (i, j))⟩ =
      responseGramBlock responseWholeWitnessNumerator
        (responseComputedAction responseWholeWitnessNumerator) 4 i j := by
  rw [← responseChunkedGramBlock_four]
  exact responsePackMatrix_digit responseGramPackingRadius _
    (fun p q => (responseGramBlock_digit_range_of_bound responseWholeWitnessNumerator
      responseWholeWitnessNumerator_component_bound 4 p q).1)
    (fun p q => (responseGramBlock_digit_range_of_bound responseWholeWitnessNumerator
      responseWholeWitnessNumerator_component_bound 4 p q).2) i j

end QMA1D

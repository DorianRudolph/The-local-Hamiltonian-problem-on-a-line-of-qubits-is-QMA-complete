import QMA1D.ResponseWholeWitnessBound
import QMA1D.ResponsePackedChunkStencil

/-! Extract 64-row input chunks and verify their reconstruction of the complete witness word. -/

namespace QMA1D

open Lean Lean.Elab Term

def responseExtractBiasedChunk (x : ResponseBiasedWords) (c : ℕ) : ResponseBiasedWords :=
  let start := c * (1920 * 64)
  let modulus : ℕ := 1 <<< (1920 * 64)
  ⟨(x.re >>> start) % modulus, (x.im >>> start) % modulus,
    (x.reBias >>> start) % modulus, (x.imBias >>> start) % modulus⟩

elab "deriveResponseChunkedWitness " path:str : term => do
  let raw ← responseReadWholeWitness path.getString
  let data := responseWholeWitnessWordsFromData raw
  let entryType := Lean.mkConst ``ResponseBiasedWords
  let mut groups : Array Expr := #[]
  for g in [:32] do
    let mut group : Array Expr := #[]
    for b in [:32] do
      let x := responseExtractBiasedChunk data (32 * g + b)
      group := group.push (mkApp4 (Lean.mkConst ``ResponseBiasedWords.mk) (mkNatLit x.re) (mkNatLit x.im)
        (mkNatLit x.reBias) (mkNatLit x.imBias))
    groups := groups.push (← Meta.mkArrayLit entryType group.toList)
  Meta.mkArrayLit (mkApp (.const ``Array [.zero]) entryType) groups.toList

set_option maxHeartbeats 0 in
private noncomputable def responseChunkedWitnessData : Array (Array ResponseBiasedWords) :=
  deriveResponseChunkedWitness "../data/active_inverse_witness.bin"

noncomputable def responseChunkedWitnessWord (c : ℕ) : ResponseBiasedWords :=
  ((responseChunkedWitnessData[c / 32]?.getD #[])[c % 32]?.getD ⟨0, 0, 0, 0⟩)

private def responseJoinWitnessCells (read : ℕ → ℕ) : ℕ :=
  responseJoinWordChunks 1920 64 read 0 10

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem responseChunkedWitness_join :
    responseJoinWitnessCells (fun c => (responseChunkedWitnessWord c).re) = responseWholeWitnessWords.re ∧
    responseJoinWitnessCells (fun c => (responseChunkedWitnessWord c).im) = responseWholeWitnessWords.im ∧
    responseJoinWitnessCells (fun c => (responseChunkedWitnessWord c).reBias) = responseWholeWitnessWords.reBias ∧
    responseJoinWitnessCells (fun c => (responseChunkedWitnessWord c).imBias) = responseWholeWitnessWords.imBias := by
  decide +kernel

/-- At each physical row, the chunked input is the same verified witness as the full word. -/
theorem responseChunkedWitness_row (r : ℕ) (hr : r < 65536) :
    responseBiasedChunkRow 1920 6 responseChunkedWitnessWord r = responseWholeWitnessWords.row 1920 r := by
  obtain ⟨hre, him, hrb, hib⟩ := responseChunkedWitness_join
  simp only [responseBiasedChunkRow, ResponseBiasedWords.row, ← hre, ← him, ← hrb, ← hib,
    responseJoinWitnessCells,
    responseJoinWordChunks_lane 1920 64 (by decide) _ 0 10 r (show r < 64 * 2^10 from hr),
    zero_add]
  rfl

end QMA1D

import QMA1D.ResponseChunkedWitnessData

/-! Extract the exact physical stencil action from a checked 64-row output word. -/

namespace QMA1D

open Matrix

set_option exponentiation.threshold 4096

noncomputable def responseChunkedWitnessAction (c : Fin 1024) : GaussianInt :=
  responsePackedChunkPhysicalStencil 1919 6 (64 * c.val) responseChunkedWitnessWord

private theorem responseChunkedWitnessAction_digit (c : Fin 1024) (k : Fin 64) :
    let a := responseChunkedWitnessAction c
    ⟨responseSignedUnpack (2^1919) a.re k, responseSignedUnpack (2^1919) a.im k⟩ =
      responseFullWindowStencil (responseWholeWitnessWords.row 1920) (64 * c.val + k.val) := by
  let f := fun r : Fin 64 => responseFullWindowStencil (responseWholeWitnessWords.row 1920)
    (64 * c.val + r.val)
  have he (r : Fin 64) : responseFullWindowStencil
      (responseBiasedChunkRow (1919 + 1) 6 responseChunkedWitnessWord) (64 * c.val + r.val) = f r := by
    exact responseFullWindowStencil_congr responseChunkedWitness_row (by omega)
  have hp : responseChunkedWitnessAction c = responsePackRows 1919 f := by
    simp only [responseChunkedWitnessAction, responsePackedChunkPhysicalStencil_eq, he]
  have hr (r : Fin 64) := (responseWholeWindowStencil_row_range responseWholeWitnessRaw (64 * c.val + r.val)).1
  have hi (r : Fin 64) := (responseWholeWindowStencil_row_range responseWholeWitnessRaw (64 * c.val + r.val)).2
  have hre (r : Fin 64) : -(↑((2 : ℕ)^1919) : ℤ) ≤ (f r).re ∧
      (f r).re < (↑((2 : ℕ)^1919) : ℤ) := by
    simpa only [f, responseWholeWitnessWords, Nat.cast_pow, Nat.cast_ofNat] using hr r
  have him (r : Fin 64) : -(↑((2 : ℕ)^1919) : ℤ) ≤ (f r).im ∧
      (f r).im < (↑((2 : ℕ)^1919) : ℤ) := by
    simpa only [f, responseWholeWitnessWords, Nat.cast_pow, Nat.cast_ofNat] using hi r
  simp only [hp, responsePackRows, responsePackColumns_re, responsePackColumns_im, Matrix.of_apply]
  change (⟨responseSignedUnpack (2^1919) (responseSignedPack (2^1919) (fun r => (f r).re)) k,
    responseSignedUnpack (2^1919) (responseSignedPack (2^1919) (fun r => (f r).im)) k⟩ : GaussianInt) = f k
  rw [responseSignedUnpack_pack _ _ hre, responseSignedUnpack_pack _ _ him]

def responseActionChunkIndex (i : Fin 65472) : Fin 1024 :=
  ⟨(responseCertificateFullRow i).val / 64, by have := (responseCertificateFullRow i).isLt; omega⟩

def responseActionChunkLane (i : Fin 65472) : Fin 64 :=
  ⟨(responseCertificateFullRow i).val % 64, Nat.mod_lt _ (by decide)⟩

theorem responseChunkedWitnessAction_retained (i : Fin 65472) :
    let a := responseChunkedWitnessAction (responseActionChunkIndex i)
    let k := responseActionChunkLane i
    ⟨responseSignedUnpack (2^1919) a.re k, responseSignedUnpack (2^1919) a.im k⟩ =
      responseFastStencilMultiply (responsePackColumns responseWitnessRadius responseWholeWitnessNumerator)
        i () := by
  dsimp only
  rw [responseChunkedWitnessAction_digit]
  have he : 64 * (responseActionChunkIndex i).val + (responseActionChunkLane i).val =
      (responseCertificateFullRow i).val := by
    simp only [responseActionChunkIndex, responseActionChunkLane]
    have := Nat.mod_add_div (responseCertificateFullRow i).val 64
    omega
  rw [he, responseWholeWitnessWords, responseFullWindowStencil_congr (responseWholeWitnessWordsFromData_lift responseWholeWitnessRaw)
    (responseCertificateFullRow i).isLt, responseFastStencilMultiply_eq, responseStencilMultiply_eq,
    responseStencilMultiply_windows]
  rfl

/-- A uniform 1920-bit row bias makes both checked action components nonnegative. -/
def responseActionChunkBias : ℕ := responseRepeatWord 1920 (1 <<< 1919) 6

private theorem responseActionChunkBias_lane (k : Fin 64) :
    responseWordLane 1920 responseActionChunkBias k.val = 2^1919 := by
  rw [responseActionChunkBias, responseWordLane_repeat 1920 1 (1 <<< 1919) 6 _
    (by decide) (by decide +kernel)]
  simp only [one_mul, Nat.reducePow, Nat.mod_one, k.isLt, ite_true, responseWordLane,
    Nat.mul_zero, Nat.shiftRight_zero, Nat.shiftLeft_eq]

def responseActionChunkCandidate (raw : ℕ × ℕ) : ResponseBiasedWords :=
  ⟨raw.1, raw.2, responseActionChunkBias, responseActionChunkBias⟩

/-- Packed equality of a numerical chunk certifies every retained action row therein. -/
theorem responseActionChunkCandidate_retained (raw : ℕ × ℕ) (i : Fin 65472)
    (h : (responseActionChunkCandidate raw).packed 1920 64 =
      responseChunkedWitnessAction (responseActionChunkIndex i)) :
    (responseActionChunkCandidate raw).row 1920 (responseActionChunkLane i).val =
      responseFastStencilMultiply (responsePackColumns responseWitnessRadius responseWholeWitnessNumerator)
        i () := by
  let f := fun r : Fin 64 => (responseActionChunkCandidate raw).row 1920 r.val
  have hre (r : Fin 64) : -(↑((2 : ℕ)^1919) : ℤ) ≤ (f r).re ∧
      (f r).re < (↑((2 : ℕ)^1919) : ℤ) := by
    have hr : responseWordLane 1920 raw.1 r.val < 2^1920 := Nat.mod_lt _ (by positivity)
    dsimp only [f, responseActionChunkCandidate, ResponseBiasedWords.row]
    rw [responseActionChunkBias_lane]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    omega
  have him (r : Fin 64) : -(↑((2 : ℕ)^1919) : ℤ) ≤ (f r).im ∧
      (f r).im < (↑((2 : ℕ)^1919) : ℤ) := by
    have hr : responseWordLane 1920 raw.2 r.val < 2^1920 := Nat.mod_lt _ (by positivity)
    dsimp only [f, responseActionChunkCandidate, ResponseBiasedWords.row]
    rw [responseActionChunkBias_lane]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    omega
  have hx := responseChunkedWitnessAction_retained i
  simp only [← h, ResponseBiasedWords.packed_eq, responsePackRows, responsePackColumns_re,
    responsePackColumns_im, Matrix.of_apply] at hx
  let k := responseActionChunkLane i
  change (⟨responseSignedUnpack (2^1919) (responseSignedPack (2^1919) (fun r => (f r).re)) k,
    responseSignedUnpack (2^1919) (responseSignedPack (2^1919) (fun r => (f r).im)) k⟩ : GaussianInt) = _ at hx
  rw [responseSignedUnpack_pack _ _ hre, responseSignedUnpack_pack _ _ him] at hx
  exact hx

end QMA1D

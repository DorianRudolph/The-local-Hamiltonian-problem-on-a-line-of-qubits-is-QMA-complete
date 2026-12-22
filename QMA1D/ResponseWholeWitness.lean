import QMA1D.ResponsePackedPhysicalStencil
import QMA1D.ResponseBinaryWitness

/-! Read the supplied witness in full physical row order and mask out the mediator vacuum. -/

namespace QMA1D

open Lean Lean.Elab Term

set_option exponentiation.threshold 4096

private def responseJoinWitnessRows (rows : Array Nat) (imaginary : Bool) (start : ℕ) : ℕ → ℕ
  | 0 => if imaginary then rows[start]! >>> 1920 else rows[start]! &&& ((1 <<< 1920) - 1)
  | power + 1 =>
    responseJoinWitnessRows rows imaginary start power |||
      (responseJoinWitnessRows rows imaginary (start + 2^power) power <<< (1920 * 2^power))

def responseReadWholeWitness (path : String) : TermElabM (ℕ × ℕ) := do
  let bytes ← responseReadWitnessBytes path
  let rows := Array.ofFn (n := 65536) fun r =>
    match responseCertificateReducedRow r with
    | none => 0
    | some i => responsePackWitnessRow bytes i.val
  return (responseJoinWitnessRows rows false 0 16, responseJoinWitnessRows rows true 0 16)

elab "includeResponseWholeWitness " path:str : term => do
  let (re, im) ← responseReadWholeWitness path.getString
  return mkApp4 (.const ``Prod.mk [.zero, .zero]) (.const ``Nat []) (.const ``Nat [])
    (mkNatLit re) (mkNatLit im)

set_option maxHeartbeats 0 in
noncomputable def responseWholeWitnessRaw : ℕ × ℕ :=
  includeResponseWholeWitness "../data/active_inverse_witness.bin"

private def responseRepeatWitnessDigits (digit : ℕ) : ℕ :=
  responseRepeatWord 80 digit 4 ||| (responseRepeatWord 80 digit 3 <<< 1280)

private def responseWholeWitnessLaneGuard : ℕ :=
  responseRepeatWitnessDigits ((1 <<< 64) - 1)

private def responseWholeWitnessLaneBias : ℕ :=
  responseRepeatWitnessDigits (1 <<< 63)

set_option exponentiation.threshold 4096 in
private theorem responseWholeWitnessLaneGuard_lt : responseWholeWitnessLaneGuard < 2^1920 := by
  decide +kernel

set_option exponentiation.threshold 4096 in
private theorem responseWholeWitnessLaneBias_lt : responseWholeWitnessLaneBias < 2^1920 := by
  decide +kernel

private theorem responseWholeWitnessLane_sanitize (raw : ℕ) :
    (↑(raw &&& responseWholeWitnessLaneGuard) : ℤ) - ↑responseWholeWitnessLaneBias =
      responseWideWitnessSigned raw := by
  rfl

private theorem responseWordLane_xor (width x y r : ℕ) :
    responseWordLane width (x ^^^ y) r =
      responseWordLane width x r ^^^ responseWordLane width y r := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [responseWordLane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_xor]
  cases decide (i < width) <;> simp

/-- All lanes except those with a zero ten-bit mediator register. -/
def responseNonvacuumWordMask (width : ℕ) : ℕ :=
  responseLaneRunMask width 0 65536 ^^^ responseWindowLaneMask width 8 1024 0 3

theorem responseNonvacuumWordMask_lane (width row : ℕ) :
    responseWordLane width (responseNonvacuumWordMask width) row =
      if row < 65536 ∧ row / 8 % 1024 ≠ 0 then 2^width - 1 else 0 := by
  rw [responseNonvacuumWordMask, responseWordLane_xor, responseWordLane_runMask,
    responseWindowLaneMask_lane _ _ _ _ _ _ (by decide) (by decide)]
  change (if 0 ≤ row ∧ row < 65536 then (2^width - 1) else 0) ^^^
    (if row < 65536 ∧ row / 8 % 1024 = 0 then (2^width - 1) else 0) = _
  by_cases h : row < 65536 <;> by_cases he : row / 8 % 1024 = 0 <;> simp [h, he]

def responseWholeWitnessWordsFromData (raw : ℕ × ℕ) : ResponseBiasedWords :=
  let keep := responseNonvacuumWordMask 1920
  let guard := responseRepeatWord 1920 responseWholeWitnessLaneGuard 16
  let bias := responseRepeatWord 1920 responseWholeWitnessLaneBias 16 &&& keep
  ⟨raw.1 &&& guard &&& keep, raw.2 &&& guard &&& keep, bias, bias⟩

noncomputable def responseWholeWitnessWords : ResponseBiasedWords :=
  responseWholeWitnessWordsFromData responseWholeWitnessRaw

private theorem responseWholeWitnessBroadcast_lane (u r : ℕ) (hu : u < 2^1920) :
    responseWordLane 1920 (responseRepeatWord 1920 u 16) r = if r < 65536 then u else 0 := by
  rw [responseWordLane_repeat 1920 1 u 16 r (by decide) (by simpa using hu)]
  simp only [one_mul, Nat.reducePow, Nat.mod_one]
  simp only [responseWordLane, Nat.mul_zero, Nat.shiftRight_zero, Nat.mod_eq_of_lt hu]

theorem responseWholeWitnessWordsFromData_row (raw : ℕ × ℕ) (r : ℕ) :
    (responseWholeWitnessWordsFromData raw).row 1920 r =
      if r < 65536 ∧ r / 8 % 1024 ≠ 0 then
        ⟨responseWideWitnessSigned (responseWordLane 1920 raw.1 r),
          responseWideWitnessSigned (responseWordLane 1920 raw.2 r)⟩
      else 0 := by
  let keep := decide (r < 65536 ∧ r / 8 % 1024 ≠ 0)
  have hMask := responseNonvacuumWordMask_lane 1920 r
  have hKeep : responseWordLane 1920 (responseNonvacuumWordMask 1920) r =
      if keep then 2^1920 - 1 else 0 := by simpa [keep] using hMask
  simp only [responseWholeWitnessWordsFromData, ResponseBiasedWords.row,
    responseWordLane_mask 1920 _ _ r keep hKeep]
  by_cases h : r < 65536 ∧ r / 8 % 1024 ≠ 0
  · have hGuard := responseWholeWitnessBroadcast_lane _ r responseWholeWitnessLaneGuard_lt
    have hBias := responseWholeWitnessBroadcast_lane _ r responseWholeWitnessLaneBias_lt
    simp [keep, h.1, h.2, responseWordLane_and, hGuard, hBias, responseWholeWitnessLane_sanitize]
  · simp only [keep, h, decide_false, Bool.false_eq_true, ite_false, Nat.cast_zero, sub_self]
    rfl

def responseWholeWitnessNumeratorFromData (raw : ℕ × ℕ) :
    Matrix (Fin 65472) (Fin 24) GaussianInt :=
  fun i j =>
    let r := (responseCertificateFullRow i).val
    ⟨responseWideWitnessWord (responseWordLane 1920 raw.1 r) j,
      responseWideWitnessWord (responseWordLane 1920 raw.2 r) j⟩

noncomputable def responseWholeWitnessNumerator : Matrix (Fin 65472) (Fin 24) GaussianInt :=
  responseWholeWitnessNumeratorFromData responseWholeWitnessRaw

theorem responseWholeWitnessWordsFromData_lift (raw : ℕ × ℕ) (r : ℕ) (hr : r < 65536) :
    (responseWholeWitnessWordsFromData raw).row 1920 r =
      responseLiftWitness (fun i => responsePackColumns responseWitnessRadius
        (responseWholeWitnessNumeratorFromData raw) i ()) r := by
  rw [responseWholeWitnessWordsFromData_row, responseLiftWitness, dite_eq_left hr]
  by_cases h : r / 8 % 1024 = 0
  · simp [hr, h, responseCertificateReducedRow, responseNeighborValue]
  · have hs : ∃ i : Fin 65472, responseCertificateReducedRow ⟨r, hr⟩ = some i := by
      unfold responseCertificateReducedRow
      rw [dite_eq_right h]
      exact ⟨_, rfl⟩
    obtain ⟨i, hi⟩ := hs
    have hf := congrArg Fin.val (responseCertificateReducedRow_some hi)
    rw [ite_eq_left ⟨hr, h⟩, hi, responseNeighborValue]
    apply Zsqrtd.ext
    · rw [responsePackColumns_re]
      simpa only [responseWholeWitnessNumeratorFromData, hf] using
        responseWideWitnessSigned_eq (responseWordLane 1920 raw.1 r)
    · rw [responsePackColumns_im]
      simpa only [responseWholeWitnessNumeratorFromData, hf] using
        responseWideWitnessSigned_eq (responseWordLane 1920 raw.2 r)

end QMA1D

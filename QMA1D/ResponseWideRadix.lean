import QMA1D.ResponsePackedArithmetic

/-! A radix with guard bits for packing the 24 signed witness columns. -/

namespace QMA1D

set_option exponentiation.threshold 4096

/-- Each packed coefficient occupies 80 bits, including 16 input guard bits. -/
abbrev responseWitnessRadius : ℕ := 2^79

private abbrev responseWitnessRadix : ℕ := 2 * responseWitnessRadius

private def responseWitnessDigitMask : ℕ :=
  0xffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff

private def responseWitnessInputBias : ℤ :=
  724572335668862467998275316270256160723699192601485141434512606297853401890010452471071435356878326171360735008987842539772321158336816119765340453736986965069970742192145729228330468931813513983627636983512859167506827045066978174141207603065127308383379772537646510552016675177700477632630414136138675336534218646831943315845895287658638941424730559130244008308622109329809086883263960313736511063924079622942927831089616446851156762979703585991793210318231706963121120082028132022958428621111494094561161048957928825276932522914685503460608166235296429919503182611873792

private theorem responseWitnessDigitMask_lt : responseWitnessDigitMask < responseWitnessRadix^24 := by
  decide +kernel

private theorem responseWitnessDigitMask_digit (j : Fin 24) :
    responseWitnessDigitMask / responseWitnessRadix^j.val % responseWitnessRadix = 2^64 - 1 :=
  (by decide +kernel : ∀ k : Fin 24,
    responseWitnessDigitMask / responseWitnessRadix^k.val % responseWitnessRadix = 2^64 - 1) j

private theorem response_masked_digit_le (raw : ℕ) (j : Fin 24) :
    (raw &&& responseWitnessDigitMask) / responseWitnessRadix^j.val % responseWitnessRadix ≤ 2^64 - 1 := by
  have h : (raw &&& responseWitnessDigitMask) / (2^80)^j.val % 2^80 ≤
      responseWitnessDigitMask / (2^80)^j.val % 2^80 := by
    rw [← pow_mul, Nat.and_div_two_pow, ← Nat.and_two_pow_sub_one_eq_mod,
      Nat.and_assoc, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.and_le_right
  exact h.trans_eq (responseWitnessDigitMask_digit j)

/-- Read a stored input digit with its 64-bit bias removed. The guard bits are masked. -/
def responseWideWitnessWord (raw : ℕ) (j : Fin 24) : ℤ :=
  (((raw &&& responseWitnessDigitMask) / responseWitnessRadix^j.val % responseWitnessRadix : ℕ) : ℤ)
    - 2^63

theorem responseWideWitnessWord_bound (raw : ℕ) (j : Fin 24) :
    |responseWideWitnessWord raw j| ≤ (2 : ℤ)^63 := by
  have h := response_masked_digit_le raw j
  unfold responseWideWitnessWord
  exact abs_le.mpr ⟨by omega, by omega⟩

/-- Remove the 64-bit input bias from the whole packed row. -/
def responseWideWitnessSigned (raw : ℕ) : ℤ :=
  (((raw &&& responseWitnessDigitMask) : ℕ) : ℤ) - responseWitnessInputBias

theorem responseWideWitnessSigned_eq (raw : ℕ) :
    responseWideWitnessSigned raw = responseSignedPack responseWitnessRadius (responseWideWitnessWord raw) := by
  let p : Fin (responseWitnessRadix^24) :=
    ⟨raw &&& responseWitnessDigitMask, Nat.and_le_right.trans_lt responseWitnessDigitMask_lt⟩
  let d := (finFunctionFinEquiv : (Fin 24 → Fin responseWitnessRadix) ≃ _).symm p
  have hp := congrArg (fun q : Fin (responseWitnessRadix^24) => (q.val : ℤ))
    ((finFunctionFinEquiv : (Fin 24 → Fin responseWitnessRadix) ≃ _).apply_symm_apply p)
  change ((finFunctionFinEquiv d).val : ℤ) = ((raw &&& responseWitnessDigitMask : ℕ) : ℤ) at hp
  rw [finFunctionFinEquiv_apply] at hp
  push_cast at hp
  have hBias : responseWitnessInputBias =
      ∑ j : Fin 24, (2 : ℤ)^63 * (2 * (responseWitnessRadius : ℤ)) ^ j.val := by
    decide +kernel
  unfold responseWideWitnessSigned responseSignedPack
  rw [hBias, ← hp, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd : (d j).val =
      (raw &&& responseWitnessDigitMask) / responseWitnessRadix^j.val % responseWitnessRadix := rfl
  change (↑(d j).val * (↑responseWitnessRadix : ℤ)^j.val -
      2^63 * (2 * (responseWitnessRadius : ℤ)) ^ j.val) =
    responseWideWitnessWord raw j * (2 * (responseWitnessRadius : ℤ)) ^ j.val
  rw [responseWideWitnessWord, ← hd]
  push_cast
  ring

end QMA1D

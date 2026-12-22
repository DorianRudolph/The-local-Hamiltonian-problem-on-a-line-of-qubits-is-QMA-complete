import QMA1D.ResponseWideRadix
import QMA1D.ResponseWordLanes

/-! Read a packed word as the exact radix sum over the retained witness rows. -/

namespace QMA1D

theorem responseWordLane_clip (width word : ℕ) {n : ℕ} (j : Fin n) :
    responseWordLane width (word % 2^(width * n)) j.val = responseWordLane width word j.val := by
  have hm : responseWordLane width (2^(width * n) - 1) j.val = 2^width - 1 := by
    simpa [responseLaneRunMask_eq, j.isLt] using responseWordLane_runMask width 0 n j.val
  rw [← Nat.and_two_pow_sub_one_eq_mod, responseWordLane_and, hm,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_mod _ _

/-- The first `n` lanes determine the clipped value of an arbitrary natural word. -/
theorem responseClippedWord_eq_sum (width word n : ℕ) :
    word % 2^(width * n) = ∑ j : Fin n, responseWordLane width word j.val * (2^width)^j.val := by
  let p : Fin ((2^width)^n) := ⟨word % (2^width)^n, Nat.mod_lt _ (by positivity)⟩
  let d := (finFunctionFinEquiv : (Fin n → Fin (2^width)) ≃ _).symm p
  have hp := congrArg Fin.val ((finFunctionFinEquiv : (Fin n → Fin (2^width)) ≃ _).apply_symm_apply p)
  rw [finFunctionFinEquiv_apply] at hp
  have hVal : p.val = word % 2^(width * n) := by dsimp [p]; rw [pow_mul]
  rw [← hVal, ← hp]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd : (d j).val = (word % (2^width)^n) / (2^width)^j.val % 2^width := rfl
  rw [hd, ← pow_mul, ← pow_mul, ← Nat.shiftRight_eq_div_pow]
  exact congrArg (fun x => x * 2^(width * j.val)) (responseWordLane_clip width word j)

/-- Removing a bias word is equivalent to subtracting each of its lane values. -/
theorem responseClippedWord_sub_eq_sum (width x y n : ℕ) :
    ((x % 2^(width * n) : ℕ) : ℤ) - ((y % 2^(width * n) : ℕ) : ℤ) =
      ∑ j : Fin n, ((responseWordLane width x j.val : ℤ) - responseWordLane width y j.val) *
        (2^width : ℤ)^j.val := by
  rw [responseClippedWord_eq_sum width x n, responseClippedWord_eq_sum width y n]
  push_cast
  simp only [sub_mul, Finset.sum_sub_distrib]

/-- Two clipped components, each with its unsigned bias word removed. -/
def responsePackedGaussianWord (width n re im reBias imBias : ℕ) : GaussianInt :=
  let modulus : ℕ := 1 <<< (width * n)
  ⟨((re % modulus : ℕ) : ℤ) - ((reBias % modulus : ℕ) : ℤ),
    ((im % modulus : ℕ) : ℤ) - ((imBias % modulus : ℕ) : ℤ)⟩

/-- Removing the biases of the two words produces the usual signed complex radix packing. -/
theorem responsePackedGaussianWord_eq_pack (width n re im reBias imBias : ℕ) :
    responsePackedGaussianWord (width + 1) n re im reBias imBias =
      responsePackColumns (2^width) (Matrix.of (fun (_ : Unit) (r : Fin n) =>
        (⟨(responseWordLane (width + 1) re r.val : ℤ) - responseWordLane (width + 1) reBias r.val,
          (responseWordLane (width + 1) im r.val : ℤ) - responseWordLane (width + 1) imBias r.val⟩ :
          GaussianInt))) () () := by
  have hRadix : (2 : ℤ)^(width + 1) = 2 * ((2^width : ℕ) : ℤ) := by
    push_cast
    rw [pow_succ, mul_comm]
  apply Zsqrtd.ext
  · rw [responsePackColumns_re]
    simp only [responsePackedGaussianWord, Nat.shiftLeft_eq, Nat.one_mul, responseClippedWord_sub_eq_sum,
      responseSignedPack, Matrix.of_apply, hRadix]
  · rw [responsePackColumns_im]
    simp only [responsePackedGaussianWord, Nat.shiftLeft_eq, Nat.one_mul, responseClippedWord_sub_eq_sum,
      responseSignedPack, Matrix.of_apply, hRadix]

end QMA1D

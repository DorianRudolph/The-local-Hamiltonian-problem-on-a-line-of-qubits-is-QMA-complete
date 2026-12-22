import QMA1D.DyadicSamplerBits
import QMA1D.UniformCoinCircuit

/-! The exact little-endian interpretation of the coherent coin register. -/

namespace QMA1D

private theorem binaryValueLE_injective_sameLength (x y : List Bool) (hl : x.length=y.length)
    (he : binaryValueLE x=binaryValueLE y) : x=y := by
  induction x generalizing y with
  | nil => exact (List.length_eq_zero_iff.mp hl.symm).symm
  | cons a xs ih =>
    cases y with
    | nil => simp at hl
    | cons b ys =>
      simp only [binaryValueLE] at he
      have ha : a=b := by
        cases a <;> cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] at he <;> first | rfl | omega
      subst b
      exact congrArg (List.cons a) (ih ys (by simpa using hl) (by omega))

def coinRegisterNumber {p : ℕ} (x : Fin p → Bool) : Fin (2^p) :=
  ⟨binaryValueLE (List.ofFn x),by simpa only [List.length_ofFn] using binaryValueLE_lt_radix (List.ofFn x)⟩

def coinRegisterWord {p : ℕ} (x : Fin (2^p)) (j : Fin p) : Bool :=
  (binaryWordLE p x.val)[j.val]'(by simpa only [binaryWordLE_length] using j.isLt)

theorem coinRegisterWord_list {p : ℕ} (x : Fin (2^p)) :
    List.ofFn (coinRegisterWord x)=binaryWordLE p x.val := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,binaryWordLE_length]
  · intro j h _
    simp only [List.getElem_ofFn,coinRegisterWord]

def coinRegisterEquiv (p : ℕ) : (Fin p → Bool) ≃ Fin (2^p) where
  toFun := coinRegisterNumber
  invFun := coinRegisterWord
  left_inv x := by
    have hl : (List.ofFn (coinRegisterWord (coinRegisterNumber x))).length=(List.ofFn x).length := by simp
    have he : binaryValueLE (List.ofFn (coinRegisterWord (coinRegisterNumber x)))=binaryValueLE (List.ofFn x) := by
      rw [coinRegisterWord_list,binaryWordLE_value (coinRegisterNumber x).isLt]
      rfl
    exact List.ofFn_injective (binaryValueLE_injective_sameLength _ _ hl he)
  right_inv x := by
    apply Fin.ext
    change binaryValueLE (List.ofFn (coinRegisterWord x))=x.val
    rw [coinRegisterWord_list,binaryWordLE_value x.isLt]

theorem coinBlank_apply {w : ℕ} (cs : List (Fin w)) (x : Fin w → Bool) (i : Fin w) :
    coinBlank cs x i = if i∈cs then false else x i := by
  induction cs generalizing x with
  | nil => simp [coinBlank]
  | cons j cs ih =>
    rw [coinBlank,ih]
    by_cases h : i∈cs
    · simp [h]
    · by_cases hi : i=j
      · subst j
        simp [h]
      · simp [h,hi]

end QMA1D

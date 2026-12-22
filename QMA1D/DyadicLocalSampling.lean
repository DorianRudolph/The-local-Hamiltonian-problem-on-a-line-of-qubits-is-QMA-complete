import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! Exact dyadic sampling for the signed-Pauli verifier. -/

namespace QMA1D

/-- Choose an interval by subtracting its integer weight. `none` is the leftover coin test. -/
def sampleIntegerWeights : List ℕ → ℕ → Option ℕ
  | [], _ => none
  | w :: ws, x => if x < w then some 0 else (sampleIntegerWeights ws (x-w)).map Nat.succ

private theorem sampleIntegerWeights_some_iff (w : List ℕ) (x i : ℕ) :
    sampleIntegerWeights w x = some i ↔ (w.take i).sum ≤ x ∧ x < (w.take (i+1)).sum := by
  induction w generalizing x i with
  | nil => simp [sampleIntegerWeights]
  | cons a w ih =>
    cases i with
    | zero =>
      by_cases h : x < a
      · simp [sampleIntegerWeights, h]
      · have no : ∀ y : Option ℕ, y.map Nat.succ ≠ some 0 := by intro y; cases y <;> simp
        simp [sampleIntegerWeights, h, no]
    | succ i =>
      by_cases h : x < a
      · simp [sampleIntegerWeights, h, List.take_succ_cons]
        omega
      · simp only [sampleIntegerWeights, if_neg h, List.take_succ_cons, List.sum_cons, Nat.succ_eq_add_one]
        have hMap : ∀ y : Option ℕ, y.map Nat.succ = some (i+1) ↔ y = some i := by
          intro y
          cases y <;> simp
        rw [hMap, ih]
        omega

private theorem sum_take_succ_eq (w : List ℕ) (i : ℕ) (hi : i < w.length) :
    (w.take (i+1)).sum = (w.take i).sum + w[i] := by
  induction w generalizing i with
  | nil => simp at hi
  | cons a w ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ]
      rw [ih i (by simpa using hi), Nat.add_assoc]

private theorem sum_take_le (w : List ℕ) (i : ℕ) : (w.take i).sum ≤ w.sum := by
  induction w generalizing i with
  | nil => simp
  | cons a w ih => cases i <;> simp [ih]

/-- A uniform binary register of size `D` lands on each outcome in exactly as many ways
as that outcome's integer weight. -/
theorem sampleIntegerWeights_count (w : List ℕ) (D : ℕ) (hD : w.sum ≤ D) (i : Fin w.length) :
    Fintype.card {x : Fin D // sampleIntegerWeights w x.val = some i.val} = w[i.val] := by
  classical
  let o := (w.take i.val).sum
  let k := w[i.val]
  have ho : o+k ≤ D := by
    rw [← sum_take_succ_eq w i.val i.isLt]
    exact (sum_take_le w _).trans hD
  have hInt (x : ℕ) : sampleIntegerWeights w x = some i.val ↔ o ≤ x ∧ x < o+k := by
    rw [sampleIntegerWeights_some_iff, sum_take_succ_eq w i.val i.isLt]
  let e : Fin k ≃ {x : Fin D // sampleIntegerWeights w x.val = some i.val} :=
    { toFun := fun j => ⟨⟨o+j.val, by have := j.isLt; omega⟩,
        (hInt (o+j.val)).mpr ⟨by omega, by have := j.isLt; omega⟩⟩
      invFun := fun x => ⟨x.val.val-o, by have h := (hInt _).mp x.property; omega⟩
      left_inv := fun j => Fin.ext (by dsimp; omega)
      right_inv := fun x => Subtype.ext (Fin.ext (by dsimp; have h := (hInt _).mp x.property; omega)) }
  exact (Fintype.card_congr e).symm.trans (Fintype.card_fin k)

/-- If the weights and the random index use at most `b` bits, every comparison and
subtraction in the sampler stays within the same bound. -/
theorem sampleIntegerWeights_subtraction_bound (b w x : ℕ) (hx : x < 2^b) : x-w < 2^b :=
  (Nat.sub_le x w).trans_lt hx

end QMA1D

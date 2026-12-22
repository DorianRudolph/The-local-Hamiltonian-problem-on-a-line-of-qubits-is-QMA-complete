import QMA1D.BinaryAdditionMachine

/-! Shift-and-add multiplication on binary lists, with a bound on column operations. -/

namespace QMA1D

def binaryPadColumns : List Bool → List Bool → List (Bool × Bool)
  | [], ys => ys.map (fun b => (false,b))
  | xs, [] => xs.map (fun a => (a,false))
  | a::xs, b::ys => (a,b) :: binaryPadColumns xs ys

theorem binaryPadColumns_length (xs ys : List Bool) :
    (binaryPadColumns xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [binaryPadColumns]
  | cons a xs ih =>
    cases ys with
    | nil => simp [binaryPadColumns]
    | cons b ys => simp only [binaryPadColumns, List.length_cons, ih, Nat.succ_max_succ]

private theorem binaryValueLE_false_list (n : ℕ) :
    binaryValueLE (List.replicate n false) = 0 := by
  induction n <;> simp [List.replicate_succ, binaryValueLE, *]

theorem binaryPadColumns_value (xs ys : List Bool) :
    binaryValueLE ((binaryPadColumns xs ys).map Prod.fst) = binaryValueLE xs ∧
      binaryValueLE ((binaryPadColumns xs ys).map Prod.snd) = binaryValueLE ys := by
  induction xs generalizing ys with
  | nil => simp [binaryPadColumns, List.map_map, Function.comp_def, binaryValueLE_false_list, binaryValueLE]
  | cons a xs ih =>
    cases ys with
    | nil => simp [binaryPadColumns, List.map_map, Function.comp_def, binaryValueLE_false_list, binaryValueLE]
    | cons b ys => simp [binaryPadColumns, binaryValueLE, (ih ys).1, (ih ys).2]

theorem binaryAddLE_length (carry : Bool) (xs : List (Bool × Bool)) :
    (binaryAddLE carry xs).length = xs.length+1 := by
  induction xs generalizing carry <;> simp [binaryAddLE, *, Nat.add_comm]

/-- Multiply two least-significant-first bit lists. The count budgets padding and
addition by the number of columns processed, along with a fixed overhead per row. -/
def binaryMultiplyColumns (xs : List Bool) : List Bool → List Bool × ℕ
  | [] => ([],1)
  | b::ys =>
    let (z,q) := binaryMultiplyColumns xs ys
    let shifted := false :: z
    if b then
      let columns := binaryPadColumns xs shifted
      (binaryAddLE false columns, q+8*columns.length+8)
    else (shifted,q+2)

theorem binaryMultiplyColumns_value (xs ys : List Bool) :
    binaryValueLE (binaryMultiplyColumns xs ys).1 = binaryValueLE xs * binaryValueLE ys := by
  induction ys with
  | nil => simp [binaryMultiplyColumns, binaryValueLE]
  | cons b ys ih =>
    cases b
    · simp [binaryMultiplyColumns, binaryValueLE, ih]
      ring
    · simp only [binaryMultiplyColumns, ite_true, binaryAddLE_value,
        Bool.toNat_false, zero_add, (binaryPadColumns_value _ _).1, (binaryPadColumns_value _ _).2,
        binaryValueLE, Bool.toNat_true, ih]
      ring

theorem binaryMultiplyColumns_size_cost (xs ys : List Bool) :
    (binaryMultiplyColumns xs ys).1.length ≤ xs.length+2*ys.length ∧
      (binaryMultiplyColumns xs ys).2 ≤ 1+ys.length*(8*xs.length+16*ys.length+8) := by
  induction ys with
  | nil => simp [binaryMultiplyColumns]
  | cons b ys ih =>
    let r := binaryMultiplyColumns xs ys
    have hL : r.1.length ≤ xs.length+2*ys.length := ih.1
    have hQ : r.2 ≤ 1+ys.length*(8*xs.length+16*ys.length+8) := ih.2
    have hC : (binaryPadColumns xs (false::r.1)).length ≤ xs.length+2*ys.length+1 := by
      rw [binaryPadColumns_length, List.length_cons]
      exact max_le (by omega) (by omega)
    have hBudget : (1+ys.length*(8*xs.length+16*ys.length+8)) +
        8*(xs.length+2*ys.length+1)+8 ≤
        1+(ys.length+1)*(8*xs.length+16*(ys.length+1)+8) := by
      have h : 1+(ys.length+1)*(8*xs.length+16*(ys.length+1)+8) =
          ((1+ys.length*(8*xs.length+16*ys.length+8)) +
            8*(xs.length+2*ys.length+1)+8) + (16*ys.length+8) := by ring
      rw [h]
      exact Nat.le_add_right _ _
    cases b
    · change r.1.length+1 ≤ xs.length+2*(ys.length+1) ∧
        r.2+2 ≤ 1+(ys.length+1)*(8*xs.length+16*(ys.length+1)+8)
      exact ⟨by omega, (Nat.add_le_add_right hQ 2).trans (by omega)⟩
    · change (binaryAddLE false (binaryPadColumns xs (false::r.1))).length ≤ xs.length+2*(ys.length+1) ∧
        r.2+8*(binaryPadColumns xs (false::r.1)).length+8 ≤
          1+(ys.length+1)*(8*xs.length+16*(ys.length+1)+8)
      rw [binaryAddLE_length]
      exact ⟨by omega, (Nat.add_le_add_right (Nat.add_le_add hQ (Nat.mul_le_mul_left _ hC)) 8).trans hBudget⟩

end QMA1D

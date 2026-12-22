import QMA1D.BinaryDivision

/-! Remove high zero bits so numerical bounds control the lengths of stored operands. -/

namespace QMA1D

def binaryCanonicalWord : List Bool → List Bool
  | [] => []
  | a::xs =>
    let tail := binaryCanonicalWord xs
    if a || !tail.isEmpty then a::tail else []

theorem binaryCanonicalWord_value (xs : List Bool) : binaryValueLE (binaryCanonicalWord xs)=binaryValueLE xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | true => simp only [binaryCanonicalWord,Bool.true_or,ite_true,binaryValueLE,ih]
    | false =>
      simp only [binaryCanonicalWord,Bool.false_or]
      cases h : binaryCanonicalWord xs with
      | nil =>
        rw [h] at ih
        simp only [List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,ite_false,binaryValueLE,Bool.toNat_false,zero_add] at ih ⊢
        rw [← ih,mul_zero]
      | cons a rest =>
        simp only [List.isEmpty_cons,Bool.not_false,ite_true,binaryValueLE,h] at ih ⊢
        rw [ih]

theorem binaryCanonicalWord_length_le (xs : List Bool) : (binaryCanonicalWord xs).length≤xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    rw [binaryCanonicalWord]
    split
    · exact Nat.succ_le_succ ih
    · exact Nat.zero_le _

theorem binaryCanonicalWord_idempotent (xs : List Bool) : binaryCanonicalWord (binaryCanonicalWord xs)=binaryCanonicalWord xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [binaryCanonicalWord]
    split
    · rename_i h
      rw [binaryCanonicalWord,ih,if_pos h]
    · rfl

private theorem binaryCanonicalWord_length_lower (xs : List Bool) :
    let r := binaryCanonicalWord xs
    r≠[] → 2^(r.length-1)≤binaryValueLE r := by
  induction xs with
  | nil => simp [binaryCanonicalWord]
  | cons a xs ih =>
    intro r hr
    let s := binaryCanonicalWord xs
    cases hS : s with
    | nil =>
      cases a with
      | false => exact False.elim (hr (by simp [r,binaryCanonicalWord,← show s=binaryCanonicalWord xs from rfl,hS]))
      | true => simp [r,binaryCanonicalWord,← show s=binaryCanonicalWord xs from rfl,hS,binaryValueLE]
    | cons b ys =>
      have hS' : binaryCanonicalWord xs≠[] := by
        change s≠[]
        rw [hS]
        exact List.cons_ne_nil _ _
      have h := ih hS'
      change 2^(s.length-1)≤binaryValueLE s at h
      have he : r=a::s := by
        change (if a || !s.isEmpty then a::s else [])=a::s
        rw [hS]
        simp
      rw [he,List.length_cons,Nat.add_sub_cancel,binaryValueLE]
      have hPos : 0<s.length := by simp [hS]
      have hE : 2^s.length=2^((s.length-1)+1) := by rw [Nat.sub_add_cancel hPos]
      rw [hE,pow_succ]
      omega

theorem binaryCanonicalWord_fits {xs : List Bool} {w : ℕ} (h : binaryValueLE xs<2^w) :
    (binaryCanonicalWord xs).length≤w := by
  by_contra! hLen
  let r := binaryCanonicalWord xs
  have hr : r≠[] := by intro he; simp [show binaryCanonicalWord xs=[] from he] at hLen
  have hL : w≤r.length-1 := by change w<r.length at hLen; omega
  have hP := Nat.pow_le_pow_right (by decide : 0<2) hL
  have hh := hP.trans (binaryCanonicalWord_length_lower xs hr)
  rw [binaryCanonicalWord_value] at hh
  exact (not_lt_of_ge hh) h

end QMA1D

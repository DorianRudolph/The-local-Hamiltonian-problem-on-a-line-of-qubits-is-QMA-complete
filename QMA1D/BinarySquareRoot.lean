import QMA1D.BinaryDivision
import Mathlib.Data.Nat.Sqrt

/-! Digit-by-digit integer square root with a quadratic charge for bit columns. -/

namespace QMA1D

def binaryPairValue : List (Bool × Bool) → ℕ
  | [] => 0
  | (a,b)::xs => a.toNat+2*b.toNat+4*binaryPairValue xs

structure BinarySquareRootResult where
  root : List Bool
  remainder : List Bool
  cost : ℕ

def binarySquareRoot : List (Bool × Bool) → BinarySquareRootResult
  | [] => ⟨[],[],1⟩
  | (a,b)::xs =>
    let r := binarySquareRoot xs
    let shifted := a::b::r.remainder
    let trial := true::false::r.root
    let cols := binaryPadColumns shifted trial
    let s := binarySubtractColumns false cols
    let bit := !s.2
    ⟨bit::r.root,if bit then s.1 else shifted,r.cost+8*cols.length+8⟩

theorem binarySquareRoot_spec (xs : List (Bool × Bool)) :
    binaryPairValue xs=binaryValueLE (binarySquareRoot xs).root^2+binaryValueLE (binarySquareRoot xs).remainder ∧
    binaryValueLE (binarySquareRoot xs).remainder<2*binaryValueLE (binarySquareRoot xs).root+1 := by
  induction xs with
  | nil => decide
  | cons pair xs ih =>
    obtain ⟨a,b⟩ := pair
    let r := binarySquareRoot xs
    let shifted := a::b::r.remainder
    let trial := true::false::r.root
    let cols := binaryPadColumns shifted trial
    let s := binarySubtractColumns false cols
    have hRem : binaryValueLE r.remainder<2*binaryValueLE r.root+1 := ih.2
    have hCur : binaryValueLE shifted=a.toNat+2*b.toNat+4*binaryValueLE r.remainder := by
      simp only [shifted,binaryValueLE]
      ring
    have hTrial : binaryValueLE trial=4*binaryValueLE r.root+1 := by
      simp only [trial,binaryValueLE,Bool.toNat_false,Bool.toNat_true]
      ring
    have hTop : binaryPairValue ((a,b)::xs)=4*binaryValueLE r.root^2+binaryValueLE shifted := by
      rw [binaryPairValue,ih.1,hCur]
      change a.toNat+2*b.toNat+4*(binaryValueLE r.root^2+binaryValueLE r.remainder)=_
      ring
    have hCols := binaryPadColumns_value shifted trial
    have hSub := binarySubtractColumns_value false cols
    change binaryValueLE s.1+binaryValueLE (cols.map Prod.snd)+0=
      binaryValueLE (cols.map Prod.fst)+2^cols.length*s.2.toNat at hSub
    rw [hCols.1,hCols.2] at hSub
    have hUnder : s.2=true ↔ binaryValueLE shifted<binaryValueLE trial :=
      binarySubtractColumns_underflow shifted trial
    change binaryPairValue ((a,b)::xs)=binaryValueLE ((!s.2)::r.root)^2+
        binaryValueLE (if !s.2 then s.1 else shifted) ∧
      binaryValueLE (if !s.2 then s.1 else shifted)<2*binaryValueLE ((!s.2)::r.root)+1
    rw [hTop]
    cases hBit : s.2 with
    | false =>
      simp only [Bool.not_false,Bool.toNat_true,ite_true,binaryValueLE]
      simp only [hBit,Bool.toNat_false,mul_zero,add_zero] at hSub
      rw [hTrial] at hSub
      refine ⟨by nlinarith only [hSub],?_⟩
      have ha := Bool.toNat_le a
      have hb := Bool.toNat_le b
      omega
    | true =>
      simp only [Bool.not_true,Bool.toNat_false,Bool.false_eq_true,ite_false,binaryValueLE,zero_add]
      have h := hUnder.mp hBit
      rw [hTrial] at h
      exact ⟨by ring,by omega⟩

theorem binarySquareRoot_exact (xs : List (Bool × Bool)) :
    binaryValueLE (binarySquareRoot xs).root=Nat.sqrt (binaryPairValue xs) := by
  obtain ⟨he,h⟩ := binarySquareRoot_spec xs
  apply Nat.eq_sqrt'.mpr
  constructor
  · rw [he]
    exact Nat.le_add_right _ _
  · rw [he]
    nlinarith only [h]

theorem binarySquareRoot_cost (xs : List (Bool × Bool)) :
    (binarySquareRoot xs).root.length=xs.length ∧ (binarySquareRoot xs).remainder.length≤2*xs.length ∧
    (binarySquareRoot xs).cost≤1+xs.length*(16*xs.length+8) := by
  induction xs with
  | nil => decide
  | cons pair xs ih =>
    obtain ⟨a,b⟩ := pair
    let r := binarySquareRoot xs
    let c := binaryPadColumns (a::b::r.remainder) (true::false::r.root)
    have hRem : r.remainder.length≤2*xs.length := ih.2.1
    have hA : (a::b::r.remainder).length≤2*(xs.length+1) := by
      simp only [List.length_cons]; omega
    have hB : (true::false::r.root).length≤2*(xs.length+1) := by
      simp only [List.length_cons,show r.root.length=xs.length from ih.1]; omega
    have hC : c.length≤2*(xs.length+1) := (binaryPadColumns_length ..).trans_le (max_le hA hB)
    refine ⟨congrArg (·+1) ih.1,?_,?_⟩
    · change (if !(binarySubtractColumns false c).2 then (binarySubtractColumns false c).1 else a::b::r.remainder).length≤_
      split
      · rw [binarySubtractColumns_length]
        exact hC
      · exact hA
    · change r.cost+8*c.length+8≤1+(xs.length+1)*(16*(xs.length+1)+8)
      calc
        _ ≤ (1+xs.length*(16*xs.length+8))+8*(2*(xs.length+1))+8 := by gcongr; exact ih.2.2
        _ ≤ _ := by nlinarith

end QMA1D

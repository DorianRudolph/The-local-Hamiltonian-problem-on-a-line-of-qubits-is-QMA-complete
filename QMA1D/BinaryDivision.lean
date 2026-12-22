import QMA1D.BinaryMultiplication

/-! Long division on little-endian bit lists with a quadratic column budget. -/

namespace QMA1D

private def binarySubtractBit (a b borrow : Bool) : Bool × Bool :=
  ((a ^^ b) ^^ borrow,decide (a.toNat<b.toNat+borrow.toNat))

private theorem binarySubtractBit_value (a b borrow : Bool) :
    (binarySubtractBit a b borrow).1.toNat+b.toNat+borrow.toNat=
      a.toNat+2*(binarySubtractBit a b borrow).2.toNat := by
  cases a <;> cases b <;> cases borrow <;> decide

def binarySubtractColumns (borrow : Bool) : List (Bool × Bool) → List Bool × Bool
  | [] => ([],borrow)
  | (a,b)::cs =>
    let (bit,next) := binarySubtractBit a b borrow
    let (rest,underflow) := binarySubtractColumns next cs
    (bit::rest,underflow)

theorem binarySubtractColumns_length (borrow : Bool) (cs : List (Bool × Bool)) :
    (binarySubtractColumns borrow cs).1.length=cs.length := by
  induction cs generalizing borrow with
  | nil => rfl
  | cons pair cs ih =>
    obtain ⟨a,b⟩ := pair
    simp only [binarySubtractColumns,List.length_cons,ih]

theorem binarySubtractColumns_value (borrow : Bool) (cs : List (Bool × Bool)) :
    binaryValueLE (binarySubtractColumns borrow cs).1+binaryValueLE (cs.map Prod.snd)+borrow.toNat=
      binaryValueLE (cs.map Prod.fst)+2^cs.length*(binarySubtractColumns borrow cs).2.toNat := by
  induction cs generalizing borrow with
  | nil => simp [binarySubtractColumns,binaryValueLE]
  | cons pair cs ih =>
    obtain ⟨a,b⟩ := pair
    have hb := binarySubtractBit_value a b borrow
    have ht := ih (binarySubtractBit a b borrow).2
    simp only [binarySubtractColumns,List.map_cons,List.length_cons,binaryValueLE,pow_succ]
    rw [show 2^cs.length*2*(binarySubtractColumns (binarySubtractBit a b borrow).2 cs).2.toNat=
      2*(2^cs.length*(binarySubtractColumns (binarySubtractBit a b borrow).2 cs).2.toNat) by ac_rfl]
    omega

theorem binaryValueLE_lt_radix (xs : List Bool) : binaryValueLE xs<2^xs.length := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    cases b <;> simp only [binaryValueLE,List.length_cons,pow_succ,Bool.toNat_false,Bool.toNat_true] <;> omega

theorem binarySubtractColumns_underflow (xs ys : List Bool) :
    (binarySubtractColumns false (binaryPadColumns xs ys)).2=true ↔ binaryValueLE xs<binaryValueLE ys := by
  let cs := binaryPadColumns xs ys
  let z := binarySubtractColumns false cs
  have h := binarySubtractColumns_value false cs
  have hC := binaryPadColumns_value xs ys
  have hZ := binaryValueLE_lt_radix z.1
  rw [binarySubtractColumns_length] at hZ
  change z.2=true ↔ binaryValueLE xs<binaryValueLE ys
  change binaryValueLE z.1+binaryValueLE (cs.map Prod.snd)+0=
    binaryValueLE (cs.map Prod.fst)+2^cs.length*z.2.toNat at h
  rw [hC.1,hC.2] at h
  cases hBool : z.2 <;> simp only [hBool,Bool.toNat_false,Bool.toNat_true,mul_zero,mul_one] at h
  · simp only [Bool.false_eq_true,false_iff]
    omega
  · simp only [true_iff]
    omega

structure BinaryDivisionResult where
  quotient : List Bool
  remainder : List Bool
  cost : ℕ

def binaryDivideColumns (ys : List Bool) : List Bool → BinaryDivisionResult
  | [] => ⟨[],[],1⟩
  | a::xs =>
    let r := binaryDivideColumns ys xs
    let current := a::r.remainder
    let cs := binaryPadColumns current ys
    let s := binarySubtractColumns false cs
    let bit := !s.2
    ⟨bit::r.quotient,if bit then s.1 else current,r.cost+8*cs.length+8⟩

theorem binaryDivideColumns_spec (xs ys : List Bool) (hy : 0<binaryValueLE ys) :
    binaryValueLE xs=binaryValueLE (binaryDivideColumns ys xs).quotient*binaryValueLE ys+
      binaryValueLE (binaryDivideColumns ys xs).remainder ∧
    binaryValueLE (binaryDivideColumns ys xs).remainder<binaryValueLE ys := by
  induction xs with
  | nil => simpa [binaryDivideColumns,binaryValueLE] using hy
  | cons a xs ih =>
    let r := binaryDivideColumns ys xs
    change binaryValueLE xs=binaryValueLE r.quotient*binaryValueLE ys+binaryValueLE r.remainder ∧
      binaryValueLE r.remainder<binaryValueLE ys at ih
    let u := a::r.remainder
    let cs := binaryPadColumns u ys
    let s := binarySubtractColumns false cs
    have hh := binarySubtractColumns_underflow u ys
    have hCol : binaryValueLE (cs.map Prod.fst)=binaryValueLE u ∧
        binaryValueLE (cs.map Prod.snd)=binaryValueLE ys := binaryPadColumns_value u ys
    have hZ := binarySubtractColumns_value false cs
    change binaryValueLE s.1+binaryValueLE (cs.map Prod.snd)+0=
      binaryValueLE (cs.map Prod.fst)+2^cs.length*s.2.toNat at hZ
    rw [hCol.1,hCol.2] at hZ
    have hu : binaryValueLE u<2*binaryValueLE ys := by
      change a.toNat+2*binaryValueLE r.remainder<_
      have ha : a.toNat≤1 := Bool.toNat_le _
      exact by omega
    change _ = binaryValueLE ((!s.2)::r.quotient)*binaryValueLE ys+
      binaryValueLE (if !s.2 then s.1 else u) ∧
      binaryValueLE (if !s.2 then s.1 else u)<binaryValueLE ys
    cases h : s.2
    · simp only [h,Bool.not_false,Bool.toNat_true,ite_true,binaryValueLE,mul_add,add_mul,one_mul,mul_assoc]
      simp only [h,Bool.toNat_false,mul_zero,add_zero] at hZ
      refine ⟨?_ ,by omega⟩
      rw [ih.1]
      have hU : binaryValueLE u=a.toNat+2*binaryValueLE r.remainder := rfl
      rw [hU] at hZ
      nlinarith only [hZ]
    · have hlt : binaryValueLE u<binaryValueLE ys := hh.mp h
      simp only [h,Bool.not_true,Bool.toNat_false,Bool.false_eq_true,ite_false,binaryValueLE,zero_add]
      refine ⟨?_,hlt⟩
      rw [ih.1]
      change _ = _ + (a.toNat+2*binaryValueLE r.remainder)
      ring

theorem binaryDivideColumns_cost (xs ys : List Bool) :
    (binaryDivideColumns ys xs).quotient.length=xs.length ∧
    (binaryDivideColumns ys xs).remainder.length≤ys.length+xs.length ∧
    (binaryDivideColumns ys xs).cost≤1+xs.length*(8*(ys.length+xs.length)+8) := by
  induction xs with
  | nil => simp [binaryDivideColumns]
  | cons a xs ih =>
    let r := binaryDivideColumns ys xs
    let u := a::r.remainder
    let cs := binaryPadColumns u ys
    let s := binarySubtractColumns false cs
    have hU : u.length≤ys.length+xs.length+1 := Nat.succ_le_succ ih.2.1
    have hCs : cs.length≤ys.length+xs.length+1 := by
      dsimp only [cs]
      rw [binaryPadColumns_length]
      exact max_le hU (by omega)
    have hLen : s.1.length≤ys.length+xs.length+1 := by dsimp only [s]; rw [binarySubtractColumns_length]; exact hCs
    have hCost : r.cost+8*cs.length+8≤1+(xs.length+1)*(8*(ys.length+(xs.length+1))+8) := by
      calc
        _ ≤ (1+xs.length*(8*(ys.length+xs.length)+8))+8*(ys.length+xs.length+1)+8 := by
          exact Nat.add_le_add_right (Nat.add_le_add ih.2.2 (Nat.mul_le_mul_left 8 hCs)) 8
        _ ≤ _ := by
          have h : 1+(xs.length+1)*(8*(ys.length+(xs.length+1))+8)=
              ((1+xs.length*(8*(ys.length+xs.length)+8))+8*(ys.length+xs.length+1)+8)+8*xs.length := by ring
          rw [h]
          exact Nat.le_add_right _ _
    refine ⟨congrArg Nat.succ ih.1,?_,hCost⟩
    change (if !s.2 then s.1 else u).length≤ys.length+(xs.length+1)
    split <;> simpa only [Nat.add_assoc] using (show _≤ys.length+xs.length+1 from by first | exact hLen | exact hU)

end QMA1D

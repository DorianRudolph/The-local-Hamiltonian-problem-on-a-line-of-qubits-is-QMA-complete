import QMA1D.BinaryRationalArithmetic
import Mathlib.Data.Rat.Floor

/-! Floor a signed rational using one binary division and a carry correction. -/

namespace QMA1D

def BinaryRational.floor (q : BinaryRational) : BinaryInteger × ℕ :=
  let d := binaryDivideColumns q.denominator q.numerator.magnitude
  let inc := q.numerator.negative && !(binaryZero d.remainder)
  let k := if inc then binaryAddLE false (binaryPadColumns d.quotient [true]) else d.quotient
  (⟨q.numerator.negative,binaryCanonicalWord k⟩,d.cost+12*(d.quotient.length+d.remainder.length)+16)

def BinaryRational.floorRational (q : BinaryRational) : BinaryRational × ℕ :=
  let r := q.floor
  (⟨r.1,[true]⟩,r.2+1)

private theorem binaryFloor_increment (xs : List Bool) :
    binaryValueLE (binaryAddLE false (binaryPadColumns xs [true]))=binaryValueLE xs+1 := by
  rw [binaryAddLE_value,(binaryPadColumns_value xs [true]).1,(binaryPadColumns_value xs [true]).2]
  norm_num [binaryValueLE]

theorem BinaryRational.floor_exact (q : BinaryRational) (hp : 0<binaryValueLE q.denominator) :
    q.floor.1.value=⌊q.value⌋ := by
  let d := binaryDivideColumns q.denominator q.numerator.magnitude
  let k := binaryValueLE d.quotient
  let r := binaryValueLE d.remainder
  let b := binaryValueLE q.denominator
  have hb : (0 : ℚ)<b := Nat.cast_pos.mpr hp
  obtain ⟨hd,hr⟩ := binaryDivideColumns_spec q.numerator.magnitude q.denominator hp
  have hD : ((binaryValueLE q.numerator.magnitude : ℕ) : ℚ)=(k : ℚ)*(b : ℚ)+(r : ℚ) := by exact_mod_cast hd
  have hVal : (binaryValueLE q.numerator.magnitude : ℚ)/b=(k : ℚ)+(r : ℚ)/b := by
    rw [hD,add_div,mul_div_cancel_right₀ _ hb.ne']
  have hR₀ : 0≤(r : ℚ)/b := div_nonneg (Nat.cast_nonneg _) hb.le
  have hR₁ : (r : ℚ)/b<1 := (div_lt_one hb).mpr (Nat.cast_lt.mpr hr)
  have hDen : q.value=(if q.numerator.negative then -((k : ℚ)+(r : ℚ)/b) else (k : ℚ)+(r : ℚ)/b) := by
    unfold value BinaryInteger.value
    cases hSign : q.numerator.negative <;> simp only [hSign,ite_true,ite_false,Bool.false_eq_true,Int.cast_neg,Int.cast_natCast,neg_div] <;> rw [hVal]
  cases hSign : q.numerator.negative with
  | false =>
    have hF : q.floor.1.value=(k : ℤ) := by
      simp only [floor,BinaryInteger.value,hSign,Bool.false_and,Bool.false_eq_true,ite_false,binaryCanonicalWord_value,k,d]
    rw [hF,eq_comm,Int.floor_eq_iff,hDen,hSign,if_neg Bool.false_ne_true,Int.cast_natCast]
    exact ⟨by linarith only [hR₀],by linarith only [hR₁]⟩
  | true =>
    by_cases hz : binaryZero d.remainder=true
    · have hF : q.floor.1.value=-(k : ℤ) := by
        simp only [floor,BinaryInteger.value,hSign,ite_true,Bool.true_and,d,Bool.not_true,hz,Bool.false_eq_true,
          ite_false,binaryCanonicalWord_value,k]
      have hR : r=0 := (binaryZero_spec _).mp hz
      rw [hF,eq_comm,Int.floor_eq_iff,hDen,hSign,if_pos rfl,hR]
      simp only [Nat.cast_zero,zero_div,add_zero,Int.cast_neg,Int.cast_natCast]
      exact ⟨le_rfl,lt_add_one _⟩
    · have hz' : binaryZero d.remainder=false := Bool.eq_false_of_not_eq_true hz
      have hF : q.floor.1.value=-((k : ℤ)+1) := by
        simp only [floor,BinaryInteger.value,hSign,ite_true,Bool.true_and,d,hz',Bool.not_false,
          binaryCanonicalWord_value,binaryFloor_increment,k,Nat.cast_succ]
      have hRp : 0<(r : ℚ)/b := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun he => hz ((binaryZero_spec _).mpr he))) hb
      rw [hF,eq_comm,Int.floor_eq_iff,hDen,hSign,if_pos rfl,Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one]
      exact ⟨by linarith only [hR₁],by linarith only [hRp]⟩

theorem BinaryRational.floor_cost (q : BinaryRational) (w : ℕ) (hn : q.numerator.magnitude.length≤w)
    (hd : q.denominator.length≤w) : q.floor.2≤1+w*(16*w+8)+36*w+16 := by
  obtain ⟨ha,hb,hc⟩ := binaryDivideColumns_cost q.numerator.magnitude q.denominator
  have he : (binaryDivideColumns q.denominator q.numerator.magnitude).cost≤1+w*(16*w+8) :=
    hc.trans (Nat.add_le_add_left (Nat.mul_le_mul hn (by omega)) 1)
  dsimp only [floor]
  omega

theorem BinaryRational.floorRational_exact (q : BinaryRational) (hp : 0<binaryValueLE q.denominator) :
    q.floorRational.1.value=⌊q.value⌋ := by
  change ((q.floor.1.value : ℤ) : ℚ)/binaryValueLE [true]=_
  rw [q.floor_exact hp]
  norm_num [binaryValueLE]

theorem BinaryRational.floorRational_canonical (q : BinaryRational) :
    binaryCanonicalWord q.floorRational.1.numerator.magnitude=q.floorRational.1.numerator.magnitude := by
  exact binaryCanonicalWord_idempotent _

def BinaryRational.isNegative (q : BinaryRational) : Bool :=
  q.numerator.negative && !(binaryZero q.numerator.magnitude)

theorem BinaryRational.isNegative_exact (q : BinaryRational) (hp : 0<binaryValueLE q.denominator) :
    q.isNegative=true ↔ q.value<0 := by
  have hd : (0 : ℚ)<binaryValueLE q.denominator := Nat.cast_pos.mpr hp
  unfold isNegative value BinaryInteger.value
  rw [div_lt_iff₀ hd,zero_mul]
  cases h : q.numerator.negative <;> simp only [h,ite_true,ite_false,Bool.false_and,Bool.true_and,
    Bool.false_eq_true,Int.cast_neg,Int.cast_natCast,neg_lt_zero]
  · simp
  · have hZ := binaryZero_spec q.numerator.magnitude
    by_cases he : binaryZero q.numerator.magnitude=true
    · simp [he,hZ.mp he]
    · have hm : 0<binaryValueLE q.numerator.magnitude := Nat.pos_of_ne_zero fun hz => he (hZ.mpr hz)
      simp [Bool.eq_false_of_not_eq_true he,hm]

end QMA1D

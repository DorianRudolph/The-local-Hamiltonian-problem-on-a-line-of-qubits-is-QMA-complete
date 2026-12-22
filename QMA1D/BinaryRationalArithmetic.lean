import QMA1D.BinaryRationalNormalize
import QMA1D.BinarySignedArithmetic
import QMA1D.BinaryCanonicalWord

/-! Reduced rational addition and multiplication in the binary column model. -/

namespace QMA1D

structure BinaryRational where
  numerator : BinaryInteger
  denominator : List Bool

def BinaryRational.value (q : BinaryRational) : ℚ := (q.numerator.value : ℚ)/binaryValueLE q.denominator

def BinaryRational.negate (q : BinaryRational) : BinaryRational :=
  ⟨⟨!q.numerator.negative,q.numerator.magnitude⟩,q.denominator⟩

def BinaryRational.reciprocal (q : BinaryRational) : BinaryRational × ℕ :=
  (if binaryZero q.numerator.magnitude then ⟨⟨false,[]⟩,[true]⟩
    else ⟨⟨q.numerator.negative,q.denominator⟩,q.numerator.magnitude⟩,q.numerator.magnitude.length+2)

def BinaryRational.normalize (q : BinaryRational) : BinaryRational × ℕ :=
  let r := binaryRationalNormalize q.numerator.magnitude q.denominator
  (⟨⟨q.numerator.negative,binaryCanonicalWord r.numerator⟩,binaryCanonicalWord r.denominator⟩,
    r.cost+r.numerator.length+r.denominator.length+2)

def BinaryRational.add (x y : BinaryRational) : BinaryRational × ℕ :=
  let a := x.numerator.multiply ⟨false,y.denominator⟩
  let b := y.numerator.multiply ⟨false,x.denominator⟩
  let n := a.1.add b.1
  let d := binaryMultiplyColumns x.denominator y.denominator
  let R := BinaryRational.normalize ⟨n.1,d.1⟩
  (R.1,R.2+a.2+b.2+n.2+d.2)

def BinaryRational.multiply (x y : BinaryRational) : BinaryRational × ℕ :=
  let n := x.numerator.multiply y.numerator
  let d := binaryMultiplyColumns x.denominator y.denominator
  let R := BinaryRational.normalize ⟨n.1,d.1⟩
  (R.1,R.2+n.2+d.2)

theorem BinaryRational.negate_exact (q : BinaryRational) : q.negate.value=-q.value := by
  cases h : q.numerator.negative <;> simp [negate,value,BinaryInteger.value,h,neg_div]

theorem BinaryRational.reciprocal_exact (q : BinaryRational) (h : 0<binaryValueLE q.denominator) :
    q.reciprocal.1.value=q.value⁻¹ ∧ 0<binaryValueLE q.reciprocal.1.denominator := by
  unfold reciprocal
  split
  · rename_i hZ
    have hz := (binaryZero_spec _).mp hZ
    simp [value,BinaryInteger.value,hz,binaryValueLE]
  · rename_i hZ
    have hZ₀ : 0<binaryValueLE q.numerator.magnitude :=
      Nat.pos_of_ne_zero fun he => hZ ((binaryZero_spec _).mpr he)
    refine ⟨?_,hZ₀⟩
    cases hSign : q.numerator.negative <;> simp [value,BinaryInteger.value,hSign,div_eq_mul_inv,mul_comm]

theorem BinaryRational.normalize_exact (q : BinaryRational) (h : 0<binaryValueLE q.denominator) :
    (q.normalize).1.value=q.value ∧ 0<binaryValueLE (q.normalize).1.denominator ∧
      (binaryValueLE (q.normalize).1.numerator.magnitude).Coprime (binaryValueLE (q.normalize).1.denominator) := by
  obtain ⟨hpos,hcop,he⟩ := binaryRationalNormalize_exact q.numerator.magnitude q.denominator h
  refine ⟨?_,?_,?_⟩
  · simp only [normalize,value,BinaryInteger.value,binaryCanonicalWord_value]
    split <;> simp only [Int.cast_neg,Int.cast_natCast,neg_div,he]
  · simpa only [normalize,binaryCanonicalWord_value] using hpos
  · simpa only [normalize,binaryCanonicalWord_value] using hcop

theorem BinaryRational.add_positive_denominator (x y : BinaryRational)
    (hx : 0<binaryValueLE x.denominator) (hy : 0<binaryValueLE y.denominator) :
    0<binaryValueLE (x.add y).1.denominator := by
  let a := x.numerator.multiply ⟨false,y.denominator⟩
  let b := y.numerator.multiply ⟨false,x.denominator⟩
  let d := binaryMultiplyColumns x.denominator y.denominator
  have hd : 0<binaryValueLE d.1 := by
    rw [binaryMultiplyColumns_value]
    exact Nat.mul_pos hx hy
  exact (normalize_exact ⟨(a.1.add b.1).1,d.1⟩ hd).2.1

theorem BinaryRational.multiply_positive_denominator (x y : BinaryRational)
    (hx : 0<binaryValueLE x.denominator) (hy : 0<binaryValueLE y.denominator) :
    0<binaryValueLE (x.multiply y).1.denominator := by
  let n := x.numerator.multiply y.numerator
  let d := binaryMultiplyColumns x.denominator y.denominator
  have hd : 0<binaryValueLE d.1 := by
    rw [binaryMultiplyColumns_value]
    exact Nat.mul_pos hx hy
  exact (normalize_exact ⟨n.1,d.1⟩ hd).2.1

theorem BinaryRational.add_exact (x y : BinaryRational)
    (hx : 0<binaryValueLE x.denominator) (hy : 0<binaryValueLE y.denominator) :
    (x.add y).1.value=x.value+y.value := by
  let a := x.numerator.multiply ⟨false,y.denominator⟩
  let b := y.numerator.multiply ⟨false,x.denominator⟩
  let d := binaryMultiplyColumns x.denominator y.denominator
  have hd : 0<binaryValueLE d.1 := by
    rw [binaryMultiplyColumns_value]
    exact Nat.mul_pos hx hy
  unfold add
  rw [(normalize_exact ⟨(a.1.add b.1).1,d.1⟩ hd).1]
  simp only [value,a,b,d,BinaryInteger.add_exact,BinaryInteger.multiply_exact,binaryMultiplyColumns_value,
    Int.cast_add,Int.cast_mul,Nat.cast_mul]
  rw [show (BinaryInteger.mk false y.denominator).value=(binaryValueLE y.denominator : ℤ) from rfl,
    show (BinaryInteger.mk false x.denominator).value=(binaryValueLE x.denominator : ℤ) from rfl,Int.cast_natCast,Int.cast_natCast]
  have hx' : (binaryValueLE x.denominator : ℚ)≠0 := Nat.cast_ne_zero.mpr hx.ne'
  have hy' : (binaryValueLE y.denominator : ℚ)≠0 := Nat.cast_ne_zero.mpr hy.ne'
  field_simp [hx',hy'] <;> ring

theorem BinaryRational.multiply_exact (x y : BinaryRational)
    (hx : 0<binaryValueLE x.denominator) (hy : 0<binaryValueLE y.denominator) :
    (x.multiply y).1.value=x.value*y.value := by
  let n := x.numerator.multiply y.numerator
  let d := binaryMultiplyColumns x.denominator y.denominator
  have hd : 0<binaryValueLE d.1 := by
    rw [binaryMultiplyColumns_value]
    exact Nat.mul_pos hx hy
  unfold multiply
  rw [(normalize_exact ⟨n.1,d.1⟩ hd).1]
  simp only [value,n,d,BinaryInteger.multiply_exact,binaryMultiplyColumns_value,Int.cast_mul,Nat.cast_mul,div_mul_div_comm]

def binaryRationalNormalizeBudget (w : ℕ) : ℕ :=
  (w+2)*(2*(1+w*(16*w+8))+8*w+16)+2*w+2

theorem BinaryRational.normalize_cost (q : BinaryRational) (w : ℕ) (hn : q.numerator.magnitude.length≤w)
    (hd : q.denominator.length≤w) : q.normalize.2≤binaryRationalNormalizeBudget w := by
  obtain ⟨hN,hD,hC⟩ := binaryRationalNormalize_size_cost _ _ hn hd
  dsimp only [normalize,binaryRationalNormalizeBudget]
  omega

private theorem binaryUnsignedMultiply_cost {xs ys : List Bool} {w : ℕ} (hx : xs.length≤w) (hy : ys.length≤w) :
    (binaryMultiplyColumns xs ys).2≤2+w*(24*w+8) := by
  refine (binaryMultiplyColumns_size_cost xs ys).2.trans ?_
  have h := Nat.mul_le_mul hy (show 8*xs.length+16*ys.length+8≤24*w+8 by omega)
  omega

theorem BinaryRational.add_cost (x y : BinaryRational) (w : ℕ)
    (hx : x.numerator.magnitude.length≤w ∧ x.denominator.length≤w)
    (hy : y.numerator.magnitude.length≤w ∧ y.denominator.length≤w) :
    (x.add y).2≤binaryRationalNormalizeBudget (3*w+1)+3*(2+w*(24*w+8))+(72*w+8) := by
  obtain ⟨ha,hac⟩ := BinaryInteger.multiply_size_cost x.numerator ⟨false,y.denominator⟩ w hx.1 hy.2
  obtain ⟨hb,hbc⟩ := BinaryInteger.multiply_size_cost y.numerator ⟨false,x.denominator⟩ w hy.1 hx.2
  obtain ⟨hn,hnc⟩ := BinaryInteger.add_size_cost _ _ (3*w) ha hb
  have hD := binaryMultiplyColumns_size_cost x.denominator y.denominator
  have hd : (binaryMultiplyColumns x.denominator y.denominator).1.length≤3*w+1 := hD.1.trans (by omega)
  have hdc := binaryUnsignedMultiply_cost hx.2 hy.2
  let a := x.numerator.multiply ⟨false,y.denominator⟩
  let b := y.numerator.multiply ⟨false,x.denominator⟩
  let n := a.1.add b.1
  let d := binaryMultiplyColumns x.denominator y.denominator
  let R := BinaryRational.normalize ⟨n.1,d.1⟩
  have hR : R.2≤binaryRationalNormalizeBudget (3*w+1) := normalize_cost _ _ hn hd
  change R.2+a.2+b.2+n.2+d.2≤_
  calc
    _ ≤ binaryRationalNormalizeBudget (3*w+1)+(2+w*(24*w+8))+(2+w*(24*w+8))+
        (24*(3*w)+8)+(2+w*(24*w+8)) := add_le_add (add_le_add (add_le_add (add_le_add hR hac) hbc) hnc) hdc
    _ = _ := by ring

theorem BinaryRational.multiply_cost (x y : BinaryRational) (w : ℕ)
    (hx : x.numerator.magnitude.length≤w ∧ x.denominator.length≤w)
    (hy : y.numerator.magnitude.length≤w ∧ y.denominator.length≤w) :
    (x.multiply y).2≤binaryRationalNormalizeBudget (3*w)+2*(2+w*(24*w+8)) := by
  obtain ⟨hn,hnc⟩ := BinaryInteger.multiply_size_cost x.numerator y.numerator w hx.1 hy.1
  have hD := binaryMultiplyColumns_size_cost x.denominator y.denominator
  have hd : (binaryMultiplyColumns x.denominator y.denominator).1.length≤3*w := hD.1.trans (by omega)
  have hdc := binaryUnsignedMultiply_cost hx.2 hy.2
  let n := x.numerator.multiply y.numerator
  let d := binaryMultiplyColumns x.denominator y.denominator
  let R := BinaryRational.normalize ⟨n.1,d.1⟩
  have hR : R.2≤binaryRationalNormalizeBudget (3*w) := normalize_cost _ _ hn hd
  change R.2+n.2+d.2≤_
  exact (add_le_add (add_le_add hR hnc) hdc).trans_eq (by ring)

end QMA1D

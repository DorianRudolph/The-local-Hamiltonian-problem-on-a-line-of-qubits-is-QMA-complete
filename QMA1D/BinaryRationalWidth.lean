import QMA1D.BinaryRationalArithmetic
import QMA1D.RationalArithmeticBits

/-! Canonical binary words have the same size bounds as reduced Lean rational numbers. -/

namespace QMA1D

def BinaryRational.Canonical (q : BinaryRational) : Prop :=
  binaryCanonicalWord q.numerator.magnitude=q.numerator.magnitude ∧
  binaryCanonicalWord q.denominator=q.denominator ∧ 0<binaryValueLE q.denominator ∧
  (binaryValueLE q.numerator.magnitude).Coprime (binaryValueLE q.denominator)

private theorem BinaryInteger.value_natAbs (i : BinaryInteger) : i.value.natAbs=binaryValueLE i.magnitude := by
  unfold value
  split <;> simp

theorem BinaryRational.normalize_canonical (q : BinaryRational) (h : 0<binaryValueLE q.denominator) :
    q.normalize.1.Canonical := by
  exact ⟨binaryCanonicalWord_idempotent _,binaryCanonicalWord_idempotent _,(q.normalize_exact h).2⟩

theorem BinaryRational.canonical_num_den {q : BinaryRational} (h : q.Canonical) :
    q.value.num.natAbs=binaryValueLE q.numerator.magnitude ∧ q.value.den=binaryValueLE q.denominator := by
  let a := q.numerator.value
  let b := binaryValueLE q.denominator
  have hb : b≠0 := h.2.2.1.ne'
  have hc : Nat.Coprime a.natAbs b := q.numerator.value_natAbs.symm ▸ h.2.2.2
  let R : ℚ := ⟨a,b,hb,hc⟩
  have he : R=q.value := by
    change (⟨a,b,hb,hc⟩ : ℚ)=(a : ℚ)/b
    rw [Rat.mk_eq_divInt,Rat.divInt_eq_div,Int.cast_natCast]
  rw [← he]
  exact ⟨q.numerator.value_natAbs,rfl⟩

theorem BinaryRational.fits_of_canonical {q : BinaryRational} (h : q.Canonical) {w : ℕ}
    (hw : RatFitsBits w q.value) : q.numerator.magnitude.length≤w ∧ q.denominator.length≤w := by
  obtain ⟨hn,hd⟩ := canonical_num_den h
  rw [RatFitsBits,hn,hd] at hw
  exact ⟨h.1 ▸ binaryCanonicalWord_fits hw.1,h.2.1 ▸ binaryCanonicalWord_fits hw.2⟩

theorem BinaryRational.numerator_value_of_intCast {q : BinaryRational} (h : q.Canonical)
    (z : ℤ) (hz : q.value=(z : ℚ)) : q.numerator.value=z := by
  have hd := (canonical_num_den h).2
  rw [hz,Rat.den_intCast] at hd
  have hVal : q.value=(q.numerator.value : ℚ)/binaryValueLE q.denominator := rfl
  rw [← hd,Nat.cast_one,div_one,hz] at hVal
  exact_mod_cast hVal.symm

theorem BinaryRational.negate_canonical {q : BinaryRational} (h : q.Canonical) : q.negate.Canonical := h

theorem BinaryRational.reciprocal_canonical {q : BinaryRational} (h : q.Canonical) : q.reciprocal.1.Canonical := by
  unfold reciprocal
  split
  · change (⟨⟨false,[]⟩,[true]⟩ : BinaryRational).Canonical
    unfold Canonical binaryCanonicalWord binaryValueLE
    decide
  · rename_i hz
    have hpos : 0<binaryValueLE q.numerator.magnitude :=
      Nat.pos_of_ne_zero fun he => hz ((binaryZero_spec _).mpr he)
    exact ⟨h.2.1,h.1,hpos,h.2.2.2.symm⟩

theorem BinaryRational.add_canonical {x y : BinaryRational} (hx : x.Canonical) (hy : y.Canonical) :
    (x.add y).1.Canonical := by
  let a := x.numerator.multiply ⟨false,y.denominator⟩
  let b := y.numerator.multiply ⟨false,x.denominator⟩
  let d := binaryMultiplyColumns x.denominator y.denominator
  have hd : 0<binaryValueLE d.1 := by
    rw [binaryMultiplyColumns_value]
    exact Nat.mul_pos hx.2.2.1 hy.2.2.1
  exact normalize_canonical ⟨(a.1.add b.1).1,d.1⟩ hd

theorem BinaryRational.multiply_canonical {x y : BinaryRational} (hx : x.Canonical) (hy : y.Canonical) :
    (x.multiply y).1.Canonical := by
  let n := x.numerator.multiply y.numerator
  let d := binaryMultiplyColumns x.denominator y.denominator
  have hd : 0<binaryValueLE d.1 := by
    rw [binaryMultiplyColumns_value]
    exact Nat.mul_pos hx.2.2.1 hy.2.2.1
  exact normalize_canonical ⟨n.1,d.1⟩ hd

end QMA1D

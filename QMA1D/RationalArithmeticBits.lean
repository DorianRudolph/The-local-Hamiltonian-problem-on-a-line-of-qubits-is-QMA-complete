import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Log

/-! Bounds on the operands of exact rational arithmetic used in the reductions. -/

namespace QMA1D

/-- Both parts of a reduced rational fit in the stated number of magnitude bits. -/
def RatFitsBits (bits : ℕ) (q : ℚ) : Prop :=
  q.num.natAbs < 2^bits ∧ q.den < 2^bits

theorem ratFitsBits_mono {a : ℚ} {p q : ℕ} (h : p ≤ q) (ha : RatFitsBits p a) : RatFitsBits q a :=
  ⟨ha.1.trans_le (Nat.pow_le_pow_right (by decide) h), ha.2.trans_le (Nat.pow_le_pow_right (by decide) h)⟩

theorem ratFitsBits_neg {a : ℚ} {p : ℕ} (ha : RatFitsBits p a) : RatFitsBits p (-a) := by
  simpa only [RatFitsBits, Rat.neg_num, Rat.neg_den, Int.natAbs_neg] using ha

private theorem product_lt_pow (x y p q : ℕ) (hx : x < 2^p) (hy : y < 2^q) :
    x*y < 2^(p+q) := by
  rw [pow_add]
  calc
    _ ≤ x * 2^q := Nat.mul_le_mul_left x hy.le
    _ < _ := Nat.mul_lt_mul_of_pos_right hx (Nat.pow_pos (by decide))

private theorem divInt_fits_bits (p : ℕ) {n d : ℤ} (hd : d ≠ 0)
    (hn₁ : n.natAbs < 2^p) (hd₁ : d.natAbs < 2^p) : RatFitsBits p (Rat.divInt n d) := by
  constructor
  · by_cases hn : n = 0
    · subst n
      simpa using hn₁
    · exact (Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd n hd) hn).trans_lt hn₁
  · have h := (Int.natAbs_le_of_dvd_ne_zero (Rat.den_dvd n d) hd).trans_lt hd₁
    simpa only [Int.natAbs_natCast] using h

theorem ratFitsBits_add {a b : ℚ} {p q : ℕ} (ha : RatFitsBits p a) (hb : RatFitsBits q b) :
    RatFitsBits (p+q+1) (a+b) := by
  rw [Rat.add_num_den]
  have hd : (a.den : ℤ) * (b.den : ℤ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast a.den_ne_zero) (by exact_mod_cast b.den_ne_zero)
  refine divInt_fits_bits _ hd ?_ ?_
  · have hA := product_lt_pow a.num.natAbs b.den p q ha.1 hb.2
    have hB := product_lt_pow a.den b.num.natAbs p q ha.2 hb.1
    calc
      _ ≤ (a.num * ↑b.den).natAbs + (↑a.den * b.num).natAbs := Int.natAbs_add_le _ _
      _ = a.num.natAbs * b.den + a.den * b.num.natAbs := by simp only [Int.natAbs_mul, Int.natAbs_natCast]
      _ < _ := by rw [pow_succ]; omega
  · rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, pow_succ]
    have h := product_lt_pow a.den b.den p q ha.2 hb.2
    omega

theorem ratFitsBits_mul {a b : ℚ} {p q : ℕ} (ha : RatFitsBits p a) (hb : RatFitsBits q b) :
    RatFitsBits (p+q) (a*b) := by
  have hd : (a.den : ℤ) * (b.den : ℤ) ≠ 0 := mul_ne_zero
    (by exact_mod_cast a.den_ne_zero) (by exact_mod_cast b.den_ne_zero)
  have h : a*b = Rat.divInt (a.num * b.num) ((a.den : ℤ) * (b.den : ℤ)) := by
    conv_lhs => rw [← Rat.num_divInt_den a, ← Rat.num_divInt_den b]
    rw [Rat.divInt_mul_divInt]
  rw [h]
  refine divInt_fits_bits _ hd ?_ ?_
  · rw [Int.natAbs_mul]
    exact product_lt_pow _ _ _ _ ha.1 hb.1
  · rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    exact product_lt_pow _ _ _ _ ha.2 hb.2

theorem ratFitsBits_sub {a b : ℚ} {p q : ℕ} (ha : RatFitsBits p a) (hb : RatFitsBits q b) :
    RatFitsBits (p+q+1) (a-b) := by
  rw [sub_eq_add_neg]
  exact ratFitsBits_add ha (ratFitsBits_neg hb)

theorem ratFitsBits_inv {a : ℚ} {b : ℕ} (ha : RatFitsBits b a) (h : a ≠ 0) :
    RatFitsBits b a⁻¹ := by
  rw [Rat.inv_def]
  have hn : a.num ≠ 0 := by
    intro he
    apply h
    rw [← Rat.num_divInt_den a, he]
    simp
  exact divInt_fits_bits b hn (by simpa only [Int.natAbs_natCast] using ha.2) ha.1

theorem ratFitsBits_div {a b : ℚ} {p q : ℕ} (ha : RatFitsBits p a) (hb : RatFitsBits q b) (h : b ≠ 0) :
    RatFitsBits (p+q) (a/b) := by
  rw [div_eq_mul_inv]
  exact ratFitsBits_mul ha (ratFitsBits_inv hb h)

end QMA1D

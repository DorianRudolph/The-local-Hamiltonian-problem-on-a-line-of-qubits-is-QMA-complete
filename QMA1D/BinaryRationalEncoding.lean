import QMA1D.DyadicSamplerBits
import QMA1D.BinaryRationalWidth

/-! Canonical little-endian encodings of reduced rationals. -/

namespace QMA1D

def binaryEncodeNatural (n : ℕ) : List Bool := binaryCanonicalWord (binaryWordLE (n.log2+1) n)

@[simp] theorem binaryEncodeNatural_value (n : ℕ) : binaryValueLE (binaryEncodeNatural n)=n := by
  rw [binaryEncodeNatural,binaryCanonicalWord_value,binaryWordLE_value Nat.lt_log2_self]

@[simp] theorem binaryEncodeNatural_canonical (n : ℕ) : binaryCanonicalWord (binaryEncodeNatural n)=binaryEncodeNatural n :=
  binaryCanonicalWord_idempotent _

def binaryEncodeRational (q : ℚ) : BinaryRational :=
  ⟨⟨decide (q.num<0),binaryEncodeNatural q.num.natAbs⟩,binaryEncodeNatural q.den⟩

theorem binaryEncodeRational_canonical (q : ℚ) : (binaryEncodeRational q).Canonical := by
  refine ⟨binaryEncodeNatural_canonical _,binaryEncodeNatural_canonical _,?_,?_⟩
  · simpa only [binaryEncodeRational,binaryEncodeNatural_value] using q.den_pos
  · simpa only [binaryEncodeRational,binaryEncodeNatural_value] using q.reduced

@[simp] theorem binaryEncodeRational_exact (q : ℚ) : (binaryEncodeRational q).value=q := by
  have hN : (binaryEncodeRational q).numerator.value=q.num := by
    simp only [binaryEncodeRational,BinaryInteger.value,binaryEncodeNatural_value,decide_eq_true_eq]
    split_ifs with h
    · exact Int.ofNat_natAbs_of_nonpos h.le |>.symm ▸ (neg_neg q.num)
    · exact Int.natAbs_of_nonneg (le_of_not_gt h)
  rw [BinaryRational.value,hN]
  simp only [binaryEncodeRational,binaryEncodeNatural_value]
  have h := Rat.num_divInt_den q
  rw [Rat.divInt_eq_div,Int.cast_natCast] at h
  exact h

theorem binaryEncodeRational_bits (q : ℚ) (w : ℕ) (h : RatFitsBits w q) :
    (binaryEncodeRational q).numerator.magnitude.length≤w ∧ (binaryEncodeRational q).denominator.length≤w :=
  BinaryRational.fits_of_canonical (binaryEncodeRational_canonical q) (by rwa [binaryEncodeRational_exact])

end QMA1D

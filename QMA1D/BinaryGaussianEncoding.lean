import QMA1D.BinaryRationalEncoding
import QMA1D.BinaryGaussianMatrixEntries
import QMA1D.GaussianNeumannBits

/-! Canonical conversions between signed integer matrices and their binary operands. -/

namespace QMA1D

def binaryEncodeInteger (n : ℤ) : BinaryInteger := ⟨decide (n<0),binaryEncodeNatural n.natAbs⟩

@[simp] theorem binaryEncodeInteger_value (n : ℤ) : (binaryEncodeInteger n).value=n := by
  simp only [binaryEncodeInteger,BinaryInteger.value,binaryEncodeNatural_value,decide_eq_true_eq]
  split_ifs with h
  · exact Int.ofNat_natAbs_of_nonpos h.le |>.symm ▸ (neg_neg n)
  · exact Int.natAbs_of_nonneg (le_of_not_gt h)

theorem binaryEncodeNatural_fits (n w : ℕ) (h : n<2^w) : (binaryEncodeNatural n).length≤w := by
  unfold binaryEncodeNatural
  apply binaryCanonicalWord_fits
  rwa [binaryWordLE_value Nat.lt_log2_self]

def binaryEncodeGaussianInteger (z : GaussianInt) : BinaryGaussianInteger :=
  ⟨binaryEncodeInteger z.re,binaryEncodeInteger z.im⟩

@[simp] theorem binaryEncodeGaussianInteger_value (z : GaussianInt) : (binaryEncodeGaussianInteger z).value=z := by
  apply Zsqrtd.ext <;> simp [binaryEncodeGaussianInteger,BinaryGaussianInteger.value]

theorem binaryEncodeGaussianInteger_fits (z : GaussianInt) (w : ℕ) (h : gaussianIntegerMagnitude z<2^w) :
    (binaryEncodeGaussianInteger z).fits w := by
  unfold gaussianIntegerMagnitude at h
  exact ⟨binaryEncodeNatural_fits _ _ (by omega),binaryEncodeNatural_fits _ _ (by omega)⟩

theorem binaryEncodeGaussianMatrix_value {n m : ℕ} (X : Matrix (Fin n) (Fin m) GaussianInt) :
    (X.map binaryEncodeGaussianInteger).map BinaryGaussianInteger.value=X := by
  ext i j : 1
  simp

theorem BinaryGaussianInteger.magnitude_le_of_fits (z : BinaryGaussianInteger) (w : ℕ) (h : z.fits w) :
    gaussianIntegerMagnitude z.value≤2^(w+1) := by
  have hAbs (a : BinaryInteger) : a.value.natAbs=binaryValueLE a.magnitude := by unfold BinaryInteger.value; split <;> simp
  simp only [gaussianIntegerMagnitude,BinaryGaussianInteger.value,hAbs,pow_succ]
  have hR := (binaryValueLE_lt_radix z.re.magnitude).trans_le (Nat.pow_le_pow_right (by decide) h.1)
  have hI := (binaryValueLE_lt_radix z.im.magnitude).trans_le (Nat.pow_le_pow_right (by decide) h.2)
  omega

end QMA1D

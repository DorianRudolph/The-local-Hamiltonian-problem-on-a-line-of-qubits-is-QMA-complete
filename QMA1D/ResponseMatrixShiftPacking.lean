import QMA1D.ResponseMatrixConvolution
import QMA1D.ResponseMatrixWordMask
import QMA1D.ResponseChunkedResidual

/-! Shift-based arithmetic for the kernel checks of the physical witness. -/

namespace QMA1D

open Matrix

set_option exponentiation.threshold 4096

private def responseShiftGaussian (z : GaussianInt) (s : ℕ) : GaussianInt :=
  ⟨z.re <<< s, z.im <<< s⟩

private theorem responseShiftGaussian_eq (z : GaussianInt) (s : ℕ) :
    responseShiftGaussian z s = z * (↑((2 : ℕ)^s) : GaussianInt) := by
  apply Zsqrtd.ext <;>
    simp only [responseShiftGaussian, Int.shiftLeft_eq', Zsqrtd.re_mul, Zsqrtd.im_mul,
      Zsqrtd.re_natCast, Zsqrtd.im_natCast, mul_zero, add_zero, zero_add]

/-- Compute the packed convolution with shifts in place of multiplications by radix powers. -/
def responseMatrixConvolutionShiftProduct {m n p : ℕ} (width : ℕ)
    (X : Matrix (Fin m) (Fin n) GaussianInt) (Y : Matrix (Fin n) (Fin p) GaussianInt) : GaussianInt :=
  let stride := width * (n + n)
  (∑ i : Fin m, responseShiftGaussian
    (∑ s : Fin n, responseShiftGaussian (X i s) (width * s.val)) (stride * (p * i.val))) *
  (∑ j : Fin p, responseShiftGaussian
    (∑ s : Fin n, responseShiftGaussian (Y s.rev j) (width * s.val)) (stride * j.val))

theorem responseMatrixConvolutionShiftProduct_eq {m n p : ℕ} (width r sep : ℕ)
    (hr : 2 * r = 2^width) (hs : 2 * sep = 2^(width * (n + n)))
    (X : Matrix (Fin m) (Fin n) GaussianInt) (Y : Matrix (Fin n) (Fin p) GaussianInt) :
    responseMatrixConvolutionShiftProduct width X Y = responseMatrixConvolutionProduct r sep X Y := by
  simp only [responseMatrixConvolutionShiftProduct, responseMatrixConvolutionProduct,
    responsePackedOuter, responseShiftGaussian_eq, hr, hs, pow_mul]

private def responseUnpackActionComponent (z : ℤ) (j : Fin 24) : ℤ :=
  ((z + (responseFastPackingBias 79 24 : ℤ)) >>> (80 * j.val)) % (2^80 : ℤ) - 2^79

private theorem responseUnpackActionComponent_eq (z : ℤ) (j : Fin 24) :
    responseUnpackActionComponent z j = responseSignedUnpack responseWitnessRadius z j := by
  have hBase : (2 : ℤ)^80 = 2 * (responseWitnessRadius : ℤ) := by decide +kernel
  have hRadix : (2 : ℤ)^79 = (responseWitnessRadius : ℤ) := by decide +kernel
  rw [responseUnpackActionComponent, Int.shiftRight_eq_div_pow, responseFastPackingBias_eq,
    pow_mul, hBase, hRadix]
  rfl

/-- Extract one coefficient by shifting its uniformly biased packed row. -/
def responsePackedActionDigitShift (z : GaussianInt) (j : Fin 24) : GaussianInt :=
  ⟨responseUnpackActionComponent z.re j, responseUnpackActionComponent z.im j⟩

theorem responsePackedActionDigitShift_eq (z : GaussianInt) (j : Fin 24) :
    responsePackedActionDigitShift z j = responsePackedActionDigit z j :=
  Zsqrtd.ext (responseUnpackActionComponent_eq z.re j) (responseUnpackActionComponent_eq z.im j)

noncomputable section

/-- Read the same witness entry with the shift-based decoder. -/
def responseChunkedWitnessEntryShift (i : Fin 65472) (j : Fin 24) : GaussianInt :=
  responsePackedActionDigitShift
    (responseBiasedChunkRow 1920 6 responseChunkedWitnessWord (responseCertificateFullRow i).val) j

theorem responseChunkedWitnessEntryShift_eq (i : Fin 65472) (j : Fin 24) :
    responseChunkedWitnessEntryShift i j = responseChunkedWitnessEntry i j :=
  responsePackedActionDigitShift_eq _ _

/-- Evaluate an exact residual entry with the same shift-based decoder. -/
def responseResidualOfChunkDataShift (data : Fin 1024 → ℕ × ℕ) (i : Fin 65472) (j : Fin 24) : GaussianInt :=
  let a := (responseActionChunkCandidate (data (responseActionChunkIndex i))).row 1920
    (responseActionChunkLane i).val
  (2 : GaussianInt)^62 * responseNumericalSourceNumerator i j -
    ((2 : GaussianInt)^256 * responsePackedActionDigitShift a j +
      (responseCertificateShiftNum : GaussianInt) * responseChunkedWitnessEntryShift i j)

theorem responseResidualOfChunkDataShift_eq (data : Fin 1024 → ℕ × ℕ) :
    responseResidualOfChunkDataShift data = responseResidualOfChunkData data := by
  funext i j
  simp only [responseResidualOfChunkDataShift, responsePackedActionDigitShift_eq,
    responseChunkedWitnessEntryShift_eq, responseResidualOfChunkData]

end

end QMA1D

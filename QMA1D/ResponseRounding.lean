import QMA1D.ResponseCalibration

/-! Exact rounding of the 512-bit source products to a 256-bit denominator. -/

namespace QMA1D

open Complex

set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

/-- Round a real or imaginary source numerator by adding a half unit before floor division. -/
def responseRoundSourceComponent (z : ℤ) : ℤ :=
  (z + 2 ^ 255) / 2 ^ 256

theorem responseRoundSourceComponent_error (z : ℤ) :
    |(responseRoundSourceComponent z : ℝ) / 2 ^ 256 - (z : ℝ) / 2 ^ 512| ≤ 1 / 2 ^ 257 := by
  let d : ℤ := 2 ^ 256
  let h : ℤ := 2 ^ 255
  have hd : 0 < d := by positivity
  have hm := Int.ediv_mul_add_emod (z + h) d
  change responseRoundSourceComponent z * d + (z + h) % d = z + h at hm
  have hModLo := Int.emod_nonneg (z + h) hd.ne'
  have hModHi := Int.emod_lt_of_pos (z + h) hd
  have hDouble : d = 2 * h := by norm_num [d, h]
  have hInteger : |responseRoundSourceComponent z * d - z| ≤ h := by
    apply abs_le.mpr
    constructor <;> linarith
  have hReal : |(responseRoundSourceComponent z : ℝ) * (2 : ℝ)^256 - (z : ℝ)| ≤ (2 : ℝ)^255 := by
    dsimp only [d, h] at hInteger
    exact_mod_cast hInteger
  have hEq : (responseRoundSourceComponent z : ℝ) / 2 ^ 256 - (z : ℝ) / 2 ^ 512 =
      ((responseRoundSourceComponent z : ℝ) * 2 ^ 256 - (z : ℝ)) / 2 ^ 512 := by
    ring
  rw [hEq, abs_div, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^512)]
  exact (div_le_div_of_nonneg_right hReal (by positivity)).trans_eq (by norm_num)

/-- Round both components of the Gaussian integer source numerator. -/
def responseRoundSourceNumerator (z : GaussianInt) : GaussianInt :=
  ⟨responseRoundSourceComponent z.re, responseRoundSourceComponent z.im⟩

theorem responseRoundSourceNumerator_error (z : GaussianInt) :
    ‖(responseRoundSourceNumerator z : ℂ) / 2 ^ 256 - (z : ℂ) / 2 ^ 512‖ ≤ 1 / (2 : ℝ)^256 := by
  let v : ℂ := (responseRoundSourceNumerator z : ℂ) / 2 ^ 256 - (z : ℂ) / 2 ^ 512
  have hPow (k : ℕ) : (2 : ℂ)^k = (((2 : ℝ)^k : ℝ) : ℂ) := by norm_cast
  have hRe : |v.re| ≤ 1 / (2 : ℝ)^257 := by
    simp only [v, hPow, Complex.sub_re, Complex.div_ofReal_re, ← GaussianInt.intCast_re,
      responseRoundSourceNumerator]
    exact responseRoundSourceComponent_error z.re
  have hIm : |v.im| ≤ 1 / (2 : ℝ)^257 := by
    simp only [v, hPow, Complex.sub_im, Complex.div_ofReal_im, ← GaussianInt.intCast_im,
      responseRoundSourceNumerator]
    exact responseRoundSourceComponent_error z.im
  have hNorm : ‖v‖ ≤ |v.re| + |v.im| := by
    conv_lhs => rw [← Complex.re_add_im v]
    exact (norm_add_le _ _).trans_eq (by simp)
  have hDen : (1 / (2 : ℝ)^257) + (1 / (2 : ℝ)^257) = 1 / (2 : ℝ)^256 := by norm_num
  exact hNorm.trans ((add_le_add hRe hIm).trans_eq hDen)

end QMA1D

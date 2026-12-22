import QMA1D.GaussianNeumannAction
import QMA1D.ResponseDyadicOperator
import QMA1D.ContractiveMatrixPower

/-! Executable Neumann evaluation of the rational stencil for the mediator inverse. -/

namespace QMA1D

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def responseNeumannNumerator (bits b : ℕ) : Matrix (Fin 65472) (Fin 65472) GaussianInt :=
  let d := (2 : ℕ)^bits
  let a : ℤ := (b : ℤ)*(d : ℤ) - (15*(d : ℤ) - 2*coreBisectionIndex bits)
  (a : GaussianInt) • 1 - (d : GaussianInt) • responseIntegerStencil

noncomputable section

private theorem responseDyadicStencil_scaled (bits : ℕ) :
    ((2 : ℂ)^bits) • responseDyadicStencil bits =
      ((2 : ℂ)^bits) • responseIntegerStencil.map GaussianInt.toComplex +
        ((15 * ((2 : ℂ)^bits) - 2*(coreBisectionIndex bits : ℂ)) • 1) := by
  apply Matrix.ext
  intro i j
  have hCast := GaussianInt.toComplex_def₂ (responseIntegerStencil i j)
  have hPow : (2 : ℂ)^bits = (((2 : ℝ)^bits : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, Complex.ofReal_ofNat]
  have hPowRe : ((2 : ℂ)^bits).re = (2 : ℝ)^bits := by rw [hPow, Complex.ofReal_re]
  have hPowIm : ((2 : ℂ)^bits).im = 0 := by rw [hPow, Complex.ofReal_im]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.one_apply]
  change _ = (2 : ℂ)^bits*(responseIntegerStencil i j : ℂ) +
    (15*(2 : ℂ)^bits-2*(coreBisectionIndex bits : ℂ))*(if i = j then 1 else 0)
  rw [hCast]
  by_cases h : i = j <;> apply Complex.ext <;>
    simp only [responseDyadicStencil, responseDyadicStencilEntry, h, ite_true, ite_false, mul_one, mul_zero,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero, Rat.cast_add,
      Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_zero, Complex.zero_re, Complex.zero_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_pow, Complex.ofReal_ofNat, ← Complex.ofReal_pow,
      Complex.sub_re, Complex.sub_im, Complex.intCast_re, Complex.intCast_im, coreGroundDyadic,
      Rat.cast_div, hPowRe, hPowIm] <;> field_simp <;> norm_num <;> ring

theorem responseNeumannNumerator_exact (bits b : ℕ) (hb : 0 < b) :
    (((b * 2^bits : ℕ) : ℂ)⁻¹) • (responseNeumannNumerator bits b).map GaussianInt.toComplex =
      1 - ((b : ℂ)⁻¹) • responseDyadicStencil bits := by
  have hB : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hTwo : ((2 : ℂ)^bits) ≠ 0 := by positivity
  rw [responseNeumannNumerator, Matrix.map_sub _ (map_sub _),
    Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_smul' _ _ _ (map_mul _),
    Matrix.map_one _ (map_zero _) (map_one _)]
  simp only [map_sub, map_mul, map_pow, map_intCast, map_natCast, map_ofNat, Int.cast_sub, Int.cast_mul,
    Int.cast_natCast, Int.cast_ofNat, Int.cast_pow,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, smul_sub, smul_smul]
  have hL : (((b : ℂ)*(2 : ℂ)^bits)⁻¹) * ((b : ℂ)*(2 : ℂ)^bits - (15*(2 : ℂ)^bits -
      2*(coreBisectionIndex bits : ℂ))) =
      1 - (b : ℂ)⁻¹ * ((2 : ℂ)^bits)⁻¹ * (15*(2 : ℂ)^bits - 2*(coreBisectionIndex bits : ℂ)) := by
    rw [mul_sub, inv_mul_cancel₀ (mul_ne_zero hB hTwo), _root_.mul_inv_rev, mul_comm ((2 : ℂ)^bits)⁻¹]
  have hR : (((b : ℂ)*(2 : ℂ)^bits)⁻¹) * (2 : ℂ)^bits = (b : ℂ)⁻¹ := by
    rw [_root_.mul_inv_rev, mul_comm ((2 : ℂ)^bits)⁻¹, mul_assoc, inv_mul_cancel₀ hTwo, mul_one]
  rw [hL, hR]
  have hS : ((b : ℂ)⁻¹) • responseDyadicStencil bits =
      ((b : ℂ)⁻¹) • (responseIntegerStencil.map GaussianInt.toComplex) +
        (((b : ℂ)⁻¹ * ((2 : ℂ)^bits)⁻¹ * (15*(2 : ℂ)^bits - 2*(coreBisectionIndex bits : ℂ))) • 1) := by
    calc
      _ = ((b : ℂ)⁻¹ * ((2 : ℂ)^bits)⁻¹) • ((2 : ℂ)^bits • responseDyadicStencil bits) := by
        rw [smul_smul, mul_assoc, inv_mul_cancel₀ hTwo, mul_one]
      _ = _ := by
        rw [responseDyadicStencil_scaled, smul_add, smul_smul, smul_smul,
          mul_assoc ((b : ℂ)⁻¹), inv_mul_cancel₀ hTwo, mul_one]
  rw [hS, sub_smul, one_smul]
  abel

end

def responseRationalInverse (bits b steps : ℕ) : Matrix (Fin 65472) (Fin 65472) GaussianRat :=
  gaussianNeumannRational (responseNeumannNumerator bits b) 1 (b*2^bits) steps (1/(b : ℚ))

theorem responseRationalInverse_exact (bits b steps : ℕ) (hb : 0 < b) :
    (responseRationalInverse bits b steps).map gaussianRatComplex =
      ((b : ℂ)⁻¹) • ∑ j ∈ Finset.range steps,
        (1 - ((b : ℂ)⁻¹) • responseDyadicStencil bits)^j := by
  rw [responseRationalInverse, gaussianNeumannRational_exact _ _ _ _ (by positivity),
    responseNeumannNumerator_exact bits b hb, Matrix.map_one _ (map_zero _) (map_one _)]
  simp only [Matrix.mul_one, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, one_div, Rat.cast_inv]

end QMA1D

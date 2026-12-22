import QMA1D.ResponseRationalCoreFilter
import QMA1D.GaussianMatrixPacking
import QMA1D.GaussianPowerActionBits

/-! An integer implementation of the dyadic filter used before the polar normalization. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def responseCoreDyadicFilterDenominator (bits : ℕ) : ℕ := 2^(bits+9)

def responseCoreDyadicFilterNumerator (bits : ℕ) : Matrix (Fin 8) (Fin 8) GaussianInt :=
  ((responseCoreDyadicFilterDenominator bits : ℕ) : GaussianInt) • 1-
    ((2^bits : ℕ) : GaussianInt) • responseCoreMatrixNum+(coreBisectionIndex bits : GaussianInt) • 1

def gaussianRationalOfPacked {n m : ℕ} (X : Matrix (Fin n) (Fin m) GaussianInt) (d : ℕ) :
    Matrix (Fin n) (Fin m) GaussianRat := X.map (gaussianRatScale (1/(d : ℚ)) ∘ gaussianIntRat)

def responseProjectedCalibrationDyadicPacked (bits k : ℕ) : Matrix (Fin 8) (Fin 2) GaussianRat :=
  gaussianRationalOfPacked (eagerMatrixPowerAction (responseCoreDyadicFilterNumerator bits)
    responseCalibrationBasisNum k) ((responseCoreDyadicFilterDenominator bits)^k*2^256)

noncomputable section

theorem gaussianRationalOfPacked_exact {n m : ℕ} (X : Matrix (Fin n) (Fin m) GaussianInt) (d : ℕ) :
    (gaussianRationalOfPacked X d).map gaussianRatComplex=(d : ℂ)⁻¹ • X.map GaussianInt.toComplex := by
  ext i j : 1
  simp only [gaussianRationalOfPacked,Matrix.map_apply,Function.comp_apply,Matrix.smul_apply,smul_eq_mul,
    gaussianRatComplex_scale,gaussianRatComplex_of_gaussianInt,one_div]
  rw [Rat.cast_inv,Rat.cast_natCast]

private theorem responseCoreDyadicFilterPacked_exact (bits : ℕ) :
    ((responseCoreDyadicFilterDenominator bits : ℕ) : ℂ)⁻¹ •
      (responseCoreDyadicFilterNumerator bits).map GaussianInt.toComplex=responseCoreFilter (coreGroundDyadic bits : ℝ) := by
  let d : ℂ := (responseCoreDyadicFilterDenominator bits : ℕ)
  let c : ℂ := (2 : ℂ)^bits
  let u : ℂ := (coreBisectionIndex bits : ℤ)
  let A := responseCoreMatrixNum.map GaussianInt.toComplex
  have hd : d=512*c := by
    simp only [d,c,responseCoreDyadicFilterDenominator,Nat.cast_pow,Nat.cast_ofNat,pow_add]
    norm_num
    ring
  have hc : c≠0 := pow_ne_zero _ (by norm_num)
  have hD : d≠0 := by rw [hd]; exact mul_ne_zero (by norm_num) hc
  have hMap : (responseCoreDyadicFilterNumerator bits).map GaussianInt.toComplex=d • 1-c • A+u • 1 := by
    simp only [responseCoreDyadicFilterNumerator,Matrix.map_add _ (map_add _),Matrix.map_sub _ (map_sub _),
      Matrix.map_smul' GaussianInt.toComplex _ _ (map_mul _),Matrix.map_one _ (map_zero _) (map_one _),
      map_natCast,map_intCast,Nat.cast_pow,Nat.cast_ofNat,map_pow,map_ofNat,d,c,u,A]
  have he : ((coreGroundDyadic bits : ℝ) : ℂ)=u/c := by
    simp only [coreGroundDyadic,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat,
      Complex.ofReal_div,Complex.ofReal_intCast,Complex.ofReal_pow,Complex.ofReal_ofNat,u,c]
  rw [hMap,responseCoreFilter,he,responseCoreMatrix_eq_numerator]
  rw [smul_add,smul_sub,smul_smul,smul_smul,smul_smul,inv_mul_cancel₀ hD,one_smul,smul_sub,smul_smul]
  have h₁ : d⁻¹*c=(1/512 : ℂ) := by rw [hd]; field_simp [hc]
  have h₂ : d⁻¹*u=(1/512 : ℂ)*(u/c) := by rw [hd]; field_simp [hc]
  rw [h₁,h₂]
  simp only [A,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  abel

theorem responseProjectedCalibrationDyadicPacked_eq (bits k : ℕ) :
    responseProjectedCalibrationDyadicPacked bits k=responseProjectedCalibrationDyadic bits k := by
  have h : (responseProjectedCalibrationDyadicPacked bits k).map gaussianRatComplex=
      (responseProjectedCalibrationDyadic bits k).map gaussianRatComplex := by
    rw [responseProjectedCalibrationDyadicPacked,gaussianRationalOfPacked_exact,eagerMatrixPowerAction_exact,
      Matrix.map_mul,Matrix.map_pow,responseProjectedCalibrationDyadic_exact,← responseCoreDyadicFilterPacked_exact,
      ← responseRationalSeed_exact]
    simp only [responseRationalSeed,Matrix.map_map]
    let B := responseCalibrationBasisNum.map GaussianInt.toComplex
    have hB : responseCalibrationBasisNum.map (gaussianRatComplex ∘ gaussianRatScale (1/(2 : ℚ)^256) ∘ gaussianIntRat)=
        (1/(2 : ℂ)^256) • B := by
      ext i j : 1
      simp only [B,Matrix.map_apply,Function.comp_apply,Matrix.smul_apply,smul_eq_mul,
        gaussianRatComplex_scale,gaussianRatComplex_of_gaussianInt]
      simp only [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat]
    rw [hB,smul_pow,Matrix.mul_smul,Matrix.smul_mul,smul_smul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
    congr 1
    simp only [_root_.mul_inv_rev,inv_pow,one_div,mul_comm]
  ext i j : 1
  exact gaussianRatComplex_injective (congrArg (fun A : Matrix (Fin 8) (Fin 2) ℂ => A i j) h)

end
end QMA1D

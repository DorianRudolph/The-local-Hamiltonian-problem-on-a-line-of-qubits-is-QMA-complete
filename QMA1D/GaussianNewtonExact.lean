import QMA1D.GaussianNewtonBits

/-! The integer common-denominator Newton iteration evaluates the spectral proof's recurrence. -/

namespace QMA1D

open Matrix

noncomputable def gaussianPackedComplex {n : ℕ} (C : Matrix (Fin n) (Fin n) GaussianInt) (d : ℕ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ((d : ℂ)⁻¹) • C.map GaussianInt.toComplex

private theorem gaussianNewtonStep_exact {n : ℕ} (C Y : Matrix (Fin n) (Fin n) GaussianInt)
    {d D : ℕ} (hd : 0<d) (hD : 0<D) :
    let S := gaussianNewtonStep C d (Y,D)
    gaussianPackedComplex S.1 S.2 =
      (2 : ℂ)⁻¹ • (gaussianPackedComplex Y D*((3 : ℂ) • 1-gaussianPackedComplex C d*(gaussianPackedComplex Y D)^2)) := by
  have hdC : (d : ℂ)≠0 := Nat.cast_ne_zero.mpr hd.ne'
  have hDC : (D : ℂ)≠0 := Nat.cast_ne_zero.mpr hD.ne'
  have hR : ((2 : ℂ)*(d : ℂ)*(D : ℂ)^3)⁻¹=
      (2 : ℂ)⁻¹*((D : ℂ)⁻¹*((d : ℂ)⁻¹*((D : ℂ)⁻¹*(D : ℂ)⁻¹))) := by field_simp [hdC,hDC]
  simp only [gaussianNewtonStep,eagerFiniteMatrix_eq,gaussianPackedComplex,
    Matrix.map_smul' GaussianInt.toComplex _ _ (map_mul _),Matrix.map_sub GaussianInt.toComplex (map_sub _),
    Matrix.map_mul (f := GaussianInt.toComplex),Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,smul_sub,smul_smul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,
    pow_two,← Matrix.mul_assoc,hR]
  congr 1 <;> congr 1 <;> (try simp only [map_mul,map_ofNat,map_natCast]) <;> field_simp [hdC,hDC]

theorem gaussianNewtonPacked_exact {n : ℕ} (C : Matrix (Fin n) (Fin n) GaussianInt)
    {d : ℕ} (hd : 0<d) (k : ℕ) :
    let Y := gaussianNewtonPacked C d k
    gaussianPackedComplex Y.1 Y.2 = gramInverseSqrtNewton (gaussianPackedComplex C d) k := by
  induction k with
  | zero =>
    simp [gaussianNewtonPacked,gaussianPackedComplex,gramInverseSqrtNewton,Matrix.map_one]
  | succ k ih =>
    let Y := gaussianNewtonPacked C d k
    change gaussianPackedComplex (gaussianNewtonStep C d Y).1 (gaussianNewtonStep C d Y).2=_
    have h := gaussianNewtonStep_exact C Y.1 hd (gaussianNewtonPacked_den_pos C d k hd)
    exact h.trans (by rw [ih,gramInverseSqrtNewton])

theorem gaussianNewtonRational_exact {n : ℕ} (C : Matrix (Fin n) (Fin n) GaussianInt)
    {d : ℕ} (hd : 0<d) (k : ℕ) :
    (gaussianNewtonRational C d k).map gaussianRatComplex =
      gramInverseSqrtNewton (gaussianPackedComplex C d) k := by
  rw [← gaussianNewtonPacked_exact C hd k]
  ext i j : 1
  simp only [gaussianNewtonRational,gaussianPackedComplex,Matrix.map_apply,Matrix.smul_apply,Function.comp_apply,
    gaussianRatComplex_scale,gaussianRatComplex_of_gaussianInt,Rat.cast_inv,Rat.cast_natCast,smul_eq_mul]

end QMA1D

import QMA1D.EagerFiniteTable
import QMA1D.GaussianRational
import QMA1D.InverseSeriesPrecision

/-! A determinant-free iteration for fixed-size rational interpolation systems. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator Ring

def finiteLeastSquaresIterate {n : ℕ} (T B : Matrix (Fin n) (Fin n) GaussianRat) :
    ℕ → Matrix (Fin n) (Fin n) GaussianRat
  | 0 => 0
  | k+1 => eagerFiniteMatrix (B+T*finiteLeastSquaresIterate T B k)

def finiteLeastSquaresInverse {n : ℕ} (A : Matrix (Fin n) (Fin n) GaussianRat) (μ : ℚ) (k : ℕ) :
    Matrix (Fin n) (Fin n) GaussianRat :=
  let B := gaussianRatScale μ 1 • Aᴴ
  finiteLeastSquaresIterate (1-B*A) B k

noncomputable section

theorem finiteLeastSquaresInverse_remainder {n : ℕ} (A : Matrix (Fin n) (Fin n) GaussianRat)
    (μ : ℚ) (k : ℕ) (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : (A.map gaussianRatComplex)*X=1) :
    let M := A.map gaussianRatComplex
    X - (finiteLeastSquaresInverse A μ k).map gaussianRatComplex =
      (1-((μ : ℝ) : ℂ) • (Mᴴ*M))^k * X := by
  let M := A.map gaussianRatComplex
  let B := gaussianRatScale μ 1 • Aᴴ
  let T := 1-B*A
  let Y := B.map gaussianRatComplex
  let S := T.map gaussianRatComplex
  have hB : Y=((μ : ℝ) : ℂ) • Mᴴ := by
    unfold Y B M
    rw [Matrix.map_smul' _ _ _ (map_mul _),Matrix.conjTranspose_map _ gaussianRatComplex_star,
      gaussianRatComplex_scale,map_one,mul_one,Complex.ofReal_ratCast]
  have hS : S=1-((μ : ℝ) : ℂ) • (Mᴴ*M) := by
    unfold S T
    rw [Matrix.map_sub _ (map_sub _),Matrix.map_one _ (map_zero _) (map_one _),Matrix.map_mul]
    change 1-Y*M=_
    rw [hB,Matrix.smul_mul]
  have hFix : X=Y+S*X := by
    rw [hS,hB,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_assoc,hX,Matrix.mul_one]
    abel
  change X-(finiteLeastSquaresIterate T B k).map gaussianRatComplex=_
  rw [← hS]
  induction k with
  | zero => simp [finiteLeastSquaresIterate]
  | succ k ih =>
    rw [finiteLeastSquaresIterate,eagerFiniteMatrix_eq,Matrix.map_add _ (map_add _),Matrix.map_mul,
      pow_succ',Matrix.mul_assoc,← ih,Matrix.mul_sub]
    change X-(Y+S*(finiteLeastSquaresIterate T B k).map gaussianRatComplex)=_
    nth_rw 1 [hFix]
    abel

theorem finiteLeastSquaresInverse_error {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) GaussianRat)
    (μ : ℚ) (k : ℕ) (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : (A.map gaussianRatComplex)*X=1) {q : ℝ}
    (hQ : ‖1-((μ : ℝ) : ℂ) • ((A.map gaussianRatComplex)ᴴ*(A.map gaussianRatComplex))‖≤q) :
    ‖X-(finiteLeastSquaresInverse A μ k).map gaussianRatComplex‖≤q^k*‖X‖ := by
  rw [finiteLeastSquaresInverse_remainder A μ k X hX]
  refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ((norm_pow_le _ _).trans ?_) (norm_nonneg _))
  exact pow_le_pow_left₀ (norm_nonneg _) hQ _

end
end QMA1D

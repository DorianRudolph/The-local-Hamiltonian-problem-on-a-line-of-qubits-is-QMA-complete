import QMA1D.GaussianRational
import QMA1D.InverseSeriesPrecision

/-! A common-denominator evaluation of the mediator inverse acting on its source columns. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Track a Gaussian integer numerator and the next power of the shared denominator. -/
def gaussianNeumannAction (Q : Matrix ι ι GaussianInt) (B : Matrix ι κ GaussianInt)
    (d : ℕ) : ℕ → Matrix ι κ GaussianInt × ℕ
  | 0 => (0,1)
  | k+1 =>
    let (S,D) := gaussianNeumannAction Q B d k
    ((D : GaussianInt) • B + Q*S, d*D)

theorem gaussianNeumannAction_den (Q : Matrix ι ι GaussianInt) (B : Matrix ι κ GaussianInt)
    (d k : ℕ) : (gaussianNeumannAction Q B d k).2 = d^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change d*(gaussianNeumannAction Q B d k).2 = _
    rw [ih, pow_succ']

private theorem gaussianNeumann_sum_step (T : Matrix ι ι ℂ) (V : Matrix ι κ ℂ) (k : ℕ) :
    (∑ j ∈ Finset.range (k+1), T^j*V) = V+T*(∑ j ∈ Finset.range k, T^j*V) := by
  rw [Finset.sum_range_succ', Matrix.mul_sum, pow_zero, Matrix.one_mul, add_comm]
  exact congrArg (V + ·) (Finset.sum_congr rfl fun j _ => by rw [pow_succ', Matrix.mul_assoc])

/-- The integer recurrence evaluates the first powers of the complex matrix `Q/d` exactly. -/
theorem gaussianNeumannAction_exact (Q : Matrix ι ι GaussianInt) (B : Matrix ι κ GaussianInt)
    (d k : ℕ) (hd : 0 < d) :
    (d : ℂ) • ((gaussianNeumannAction Q B d k).1.map GaussianInt.toComplex) =
      (d : ℂ)^k • ∑ j ∈ Finset.range k,
        (((d : ℂ)⁻¹) • (Q.map GaussianInt.toComplex))^j * (B.map GaussianInt.toComplex) := by
  let T := ((d : ℂ)⁻¹) • (Q.map GaussianInt.toComplex)
  let V := B.map GaussianInt.toComplex
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hQ : Q.map GaussianInt.toComplex = (d : ℂ) • T := by
    dsimp only [T]
    rw [smul_smul, mul_inv_cancel₀ hdC, one_smul]
  change _ = (d : ℂ)^k • ∑ j ∈ Finset.range k, T^j*V
  induction k with
  | zero => simp [gaussianNeumannAction]
  | succ k ih =>
    let S := (gaussianNeumannAction Q B d k).1
    change (d : ℂ) • (((((gaussianNeumannAction Q B d k).2 : ℕ) : GaussianInt) • B + Q*S).map
      GaussianInt.toComplex) = _
    rw [gaussianNeumannAction_den, Matrix.map_add _ (map_add _),
      Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_mul]
    simp only [map_natCast]
    change (d : ℂ) • ((↑(d^k : ℕ) : ℂ) • V + (Q.map GaussianInt.toComplex)*(S.map GaussianInt.toComplex)) = _
    rw [Nat.cast_pow, smul_add, smul_smul, ← pow_succ', ← Matrix.mul_smul, ih, hQ, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, pow_succ, gaussianNeumann_sum_step, smul_add]

def gaussianNeumannRational (Q : Matrix ι ι GaussianInt) (B : Matrix ι κ GaussianInt)
    (d k : ℕ) (scale : ℚ) : Matrix ι κ GaussianRat :=
  let (S,D) := gaussianNeumannAction Q B d k
  S.map (gaussianRatScale (scale*(d : ℚ)/(D : ℚ)) ∘ gaussianIntRat)

theorem gaussianNeumannRational_exact (Q : Matrix ι ι GaussianInt) (B : Matrix ι κ GaussianInt)
    (d k : ℕ) (hd : 0 < d) (scale : ℚ) :
    (gaussianNeumannRational Q B d k scale).map gaussianRatComplex =
      (scale : ℂ) • ∑ j ∈ Finset.range k,
        (((d : ℂ)⁻¹) • (Q.map GaussianInt.toComplex))^j * (B.map GaussianInt.toComplex) := by
  let S := (gaussianNeumannAction Q B d k).1
  let D := (gaussianNeumannAction Q B d k).2
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hD : ((D : ℕ) : ℂ) ≠ 0 := by
    dsimp only [D]
    rw [gaussianNeumannAction_den, Nat.cast_pow]
    exact pow_ne_zero _ hdC
  have hExpr : (gaussianNeumannRational Q B d k scale).map gaussianRatComplex =
      (((scale : ℂ)*(d : ℂ))/(D : ℂ)) • (S.map GaussianInt.toComplex) := by
    ext i j : 1
    simp only [gaussianNeumannRational, Matrix.map_apply, Function.comp_apply,
      gaussianRatComplex_scale, gaussianRatComplex_of_gaussianInt, Matrix.smul_apply,
      smul_eq_mul, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, S, D]
  rw [hExpr, div_eq_mul_inv, mul_right_comm, ← smul_smul, ← smul_smul, gaussianNeumannAction_exact Q B d k hd]
  rw [show (D : ℂ) = (d : ℂ)^k by dsimp only [D]; rw [gaussianNeumannAction_den, Nat.cast_pow]]
  let Z : Matrix ι κ ℂ := ∑ j ∈ Finset.range k,
    (((d : ℂ)⁻¹) • (Q.map GaussianInt.toComplex))^j * B.map GaussianInt.toComplex
  change (scale : ℂ) • (((d : ℂ)^k)⁻¹ • ((d : ℂ)^k • Z)) = (scale : ℂ) • Z
  rw [smul_smul (((d : ℂ)^k)⁻¹), inv_mul_cancel₀ (pow_ne_zero _ hdC), one_smul]

end
end QMA1D

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! Exact complex arithmetic for the rational core and mediator evaluations. -/

namespace QMA1D

abbrev GaussianRat := QuadraticAlgebra ℚ (-1) 0

instance : Fact (∀ r : ℚ, r^2 ≠ (-1 : ℚ) + 0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩

def gaussianIntRat (z : GaussianInt) : GaussianRat := ⟨z.re, z.im⟩

noncomputable def gaussianRatComplex : GaussianRat →+* ℂ where
  toFun z := ⟨z.re,z.im⟩
  map_zero' := by apply Complex.ext <;> simp
  map_one' := by apply Complex.ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' z w := by
    apply Complex.ext <;> simp [Complex.add_re, Complex.add_im]
  map_mul' z w := by
    apply Complex.ext <;> push_cast <;>
      simp [Complex.mul_re, Complex.mul_im, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring

@[simp] theorem gaussianRatComplex_re (z : GaussianRat) : (gaussianRatComplex z).re = z.re := rfl

@[simp] theorem gaussianRatComplex_im (z : GaussianRat) : (gaussianRatComplex z).im = z.im := rfl

@[simp] theorem gaussianRatComplex_star (z : GaussianRat) :
    gaussianRatComplex (star z) = star (gaussianRatComplex z) := by
  apply Complex.ext <;> simp [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]

@[simp] theorem gaussianRatComplex_of_gaussianInt (z : GaussianInt) :
    gaussianRatComplex (gaussianIntRat z) = (z : ℂ) := by
  rw [GaussianInt.toComplex_def₂]
  apply Complex.ext <;> simp [gaussianIntRat]

def gaussianRatScale (r : ℚ) (z : GaussianRat) : GaussianRat := ⟨r*z.re,r*z.im⟩

@[simp] theorem gaussianRatComplex_scale (r : ℚ) (z : GaussianRat) :
    gaussianRatComplex (gaussianRatScale r z) = (r : ℂ)*gaussianRatComplex z := by
  apply Complex.ext <;> simp [gaussianRatScale, Complex.mul_re, Complex.mul_im]

end QMA1D

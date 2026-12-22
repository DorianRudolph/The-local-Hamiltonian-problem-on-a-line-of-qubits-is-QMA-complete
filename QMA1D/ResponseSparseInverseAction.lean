import QMA1D.ResponseRationalInverseBound
import QMA1D.ResponseFastStencil
import QMA1D.EagerFiniteTable

/-! Store only the requested source columns and apply the integer stencil row by row. -/

namespace QMA1D

open Matrix

def responseSparseNeumannStep (bits b : ℕ) {n : ℕ} (X : Matrix (Fin 65472) (Fin n) GaussianInt) :
    Matrix (Fin 65472) (Fin n) GaussianInt :=
  let d := (2 : ℕ)^bits
  let a : ℤ := (b : ℤ)*(d : ℤ) - (15*(d : ℤ) - 2*coreBisectionIndex bits)
  (a : GaussianInt) • X - (d : GaussianInt) • responseFastStencilMultiply X

theorem responseSparseNeumannStep_exact (bits b : ℕ) {n : ℕ} (X : Matrix (Fin 65472) (Fin n) GaussianInt) :
    responseSparseNeumannStep bits b X = responseNeumannNumerator bits b * X := by
  rw [responseSparseNeumannStep,responseNeumannNumerator,responseFastStencilMultiply_eq,
    Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul]

def responseSparseNeumannAction (bits b : ℕ) {n : ℕ} (B : Matrix (Fin 65472) (Fin n) GaussianInt) :
    ℕ → Matrix (Fin 65472) (Fin n) GaussianInt × ℕ
  | 0 => (0,1)
  | k+1 =>
    let (S,D) := responseSparseNeumannAction bits b B k
    (eagerFiniteMatrix ((D : GaussianInt) • B + responseSparseNeumannStep bits b S), b*2^bits*D)

theorem responseSparseNeumannAction_exact (bits b : ℕ) {n : ℕ}
    (B : Matrix (Fin 65472) (Fin n) GaussianInt) (k : ℕ) :
    responseSparseNeumannAction bits b B k =
      gaussianNeumannAction (responseNeumannNumerator bits b) B (b*2^bits) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [responseSparseNeumannAction,ih,gaussianNeumannAction,eagerFiniteMatrix_eq,
      responseSparseNeumannStep_exact]

def responseSparseRationalInverseAction (bits b : ℕ) {n : ℕ}
    (B : Matrix (Fin 65472) (Fin n) GaussianInt) (k : ℕ) (scale : ℚ) : Matrix (Fin 65472) (Fin n) GaussianRat :=
  let d := b*2^bits
  let (S,D) := responseSparseNeumannAction bits b B k
  let r := scale*(d : ℚ)/(D : ℚ)
  eagerFiniteMatrix (S.map (gaussianRatScale r ∘ gaussianIntRat))

theorem responseSparseRationalInverseAction_exact (bits b : ℕ) {n : ℕ}
    (B : Matrix (Fin 65472) (Fin n) GaussianInt) (k : ℕ) (scale : ℚ) :
    responseSparseRationalInverseAction bits b B k scale =
      gaussianNeumannRational (responseNeumannNumerator bits b) B (b*2^bits) k scale := by
  simp only [responseSparseRationalInverseAction,responseSparseNeumannAction_exact,eagerFiniteMatrix_eq,
    gaussianNeumannRational]

end QMA1D

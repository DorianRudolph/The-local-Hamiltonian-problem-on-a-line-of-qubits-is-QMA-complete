import Mathlib.Data.Matrix.Basic
import Init.Data.Vector.OfFn

/-! Materialize finite vectors and matrices to share the intermediate arithmetic results. -/

namespace QMA1D

def eagerFiniteVector {n : ℕ} {R : Type*} (x : Fin n → R) : Fin n → R :=
  let table := Vector.ofFn x
  fun i => table[i.val]

@[simp] theorem eagerFiniteVector_eq {n : ℕ} {R : Type*} (x : Fin n → R) : eagerFiniteVector x = x := by
  funext i
  simp [eagerFiniteVector]

def eagerFiniteMatrix {m n : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin n) R) : Matrix (Fin m) (Fin n) R :=
  let table : Vector (Vector R n) m := Vector.ofFn fun i => Vector.ofFn (M i)
  fun i j => table[i.val][j.val]

@[simp] theorem eagerFiniteMatrix_eq {m n : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin n) R) :
    eagerFiniteMatrix M = M := by
  ext i j : 1
  simp [eagerFiniteMatrix]

@[simp] theorem eagerFiniteMatrix_apply {m n : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin n) R)
    (i : Fin m) (j : Fin n) : eagerFiniteMatrix M i j = M i j :=
  congrArg (fun A : Matrix (Fin m) (Fin n) R => A i j) (eagerFiniteMatrix_eq M)

def eagerMatrixPowerAction {m n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin m) (Fin n) R) : ℕ → Matrix (Fin m) (Fin n) R
  | 0 => B
  | k+1 => eagerFiniteMatrix (A*eagerMatrixPowerAction A B k)

theorem eagerMatrixPowerAction_exact {m n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin m) (Fin n) R) (k : ℕ) :
    eagerMatrixPowerAction A B k = A^k*B := by
  induction k with
  | zero => simp [eagerMatrixPowerAction]
  | succ k ih => simp only [eagerMatrixPowerAction,eagerFiniteMatrix_eq,ih,pow_succ',Matrix.mul_assoc]

end QMA1D

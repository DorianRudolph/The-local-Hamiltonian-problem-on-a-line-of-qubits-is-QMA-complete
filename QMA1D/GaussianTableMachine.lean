import QMA1D.RationalTableMachine
import QMA1D.BinaryGaussianRationalMatrix

/-! Exact Gaussian matrix operations whose operands are read from tapes. -/

namespace QMA1D

open Turing Matrix RationalTapeArithmetic

structure GaussianTapeArithmetic {X A : Type} (word : X → List A) where
  re : RationalTapeArithmetic word
  im : RationalTapeArithmetic word

namespace GaussianTapeArithmetic

variable {X A : Type} {word : X → List A}

def value (g : GaussianTapeArithmetic word) (x : X) : GaussianRat :=
  ⟨(g.re.value x).value, (g.im.value x).value⟩

noncomputable def constant [Fintype A] (q : GaussianRat) : GaussianTapeArithmetic word :=
  ⟨RationalTapeArithmetic.constant q.re, RationalTapeArithmetic.constant q.im⟩

noncomputable def add [Fintype A] (blank : A) (u v : GaussianTapeArithmetic word) : GaussianTapeArithmetic word :=
  ⟨u.re.add blank v.re, u.im.add blank v.im⟩

noncomputable def sub [Fintype A] (blank : A) (u v : GaussianTapeArithmetic word) : GaussianTapeArithmetic word :=
  ⟨u.re.sub blank v.re, u.im.sub blank v.im⟩

noncomputable def scale [Fintype A] (blank : A) (q : RationalTapeArithmetic word)
    (u : GaussianTapeArithmetic word) : GaussianTapeArithmetic word :=
  ⟨q.mul blank u.re, q.mul blank u.im⟩

noncomputable def conj (u : GaussianTapeArithmetic word) : GaussianTapeArithmetic word :=
  ⟨u.re, u.im.neg⟩

noncomputable def mul [Fintype A] (blank : A) (u v : GaussianTapeArithmetic word) : GaussianTapeArithmetic word :=
  ⟨(u.re.mul blank v.re).sub blank (u.im.mul blank v.im),
    (u.re.mul blank v.im).add blank (u.im.mul blank v.re)⟩

noncomputable def sum [Fintype A] {n : ℕ} (blank : A) (u : Fin n → GaussianTapeArithmetic word) :
    GaussianTapeArithmetic word :=
  ⟨sumFin blank (fun i => (u i).re), sumFin blank (fun i => (u i).im)⟩

@[simp] theorem constant_at [Fintype A] (q : GaussianRat) (x : X) :
    (constant (word := word) q).value x = q := by
  apply QuadraticAlgebra.ext <;> simp only [constant, value, constant_rat]

@[simp] theorem add_at [Fintype A] (blank : A) (u v : GaussianTapeArithmetic word) (x : X) :
    (u.add blank v).value x = u.value x + v.value x := by
  apply QuadraticAlgebra.ext <;> simp only [add, value, add_rat, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]

@[simp] theorem sub_at [Fintype A] (blank : A) (u v : GaussianTapeArithmetic word) (x : X) :
    (u.sub blank v).value x = u.value x - v.value x := by
  apply QuadraticAlgebra.ext <;> simp only [sub, value, sub_rat, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub]

@[simp] theorem scale_at [Fintype A] (blank : A) (q : RationalTapeArithmetic word)
    (u : GaussianTapeArithmetic word) (x : X) :
    (u.scale blank q).value x = gaussianRatScale (q.value x).value (u.value x) := by
  apply QuadraticAlgebra.ext <;> simp only [scale, value, mul_rat, gaussianRatScale]

@[simp] theorem conj_at (u : GaussianTapeArithmetic word) (x : X) :
    u.conj.value x = star (u.value x) := by
  apply QuadraticAlgebra.ext <;> simp only [conj, value, neg_rat, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, zero_mul, add_zero]

@[simp] theorem mul_at [Fintype A] (blank : A) (u v : GaussianTapeArithmetic word) (x : X) :
    (u.mul blank v).value x = u.value x * v.value x := by
  apply QuadraticAlgebra.ext <;>
    simp only [mul, value, add_rat, sub_rat, mul_rat, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero]
  ring

private theorem sumParts {n : ℕ} (s : Finset (Fin n)) (f : Fin n → GaussianRat) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => simp only [Finset.sum_insert h, QuadraticAlgebra.re_add, ih]

private theorem sumPartsImag {n : ℕ} (s : Finset (Fin n)) (f : Fin n → GaussianRat) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => simp only [Finset.sum_insert h, QuadraticAlgebra.im_add, ih]

@[simp] theorem sum_at [Fintype A] {n : ℕ} (blank : A) (u : Fin n → GaussianTapeArithmetic word) (x : X) :
    (sum blank u).value x = ∑ i, (u i).value x := by
  apply QuadraticAlgebra.ext
  · rw [sumParts]
    simp only [sum, value, sumFin_value]
  · rw [sumPartsImag]
    simp only [sum, value, sumFin_value]

end GaussianTapeArithmetic

abbrev GaussianMatrixProgram {X A : Type} (word : X → List A) (n m : ℕ) :=
  Fin n → Fin m → GaussianTapeArithmetic word

namespace GaussianMatrixProgram

variable {X A : Type} {word : X → List A} {n m k : ℕ}

def value (M : GaussianMatrixProgram word n m) (x : X) : Matrix (Fin n) (Fin m) GaussianRat :=
  Matrix.of (fun i j => (M i j).value x)

noncomputable def constant [Fintype A] (M : Matrix (Fin n) (Fin m) GaussianRat) :
    GaussianMatrixProgram word n m :=
  fun i j => GaussianTapeArithmetic.constant (M i j)

noncomputable def mul [Fintype A] (blank : A) (M : GaussianMatrixProgram word n m)
    (N : GaussianMatrixProgram word m k) : GaussianMatrixProgram word n k :=
  fun i j => GaussianTapeArithmetic.sum blank (fun u => (M i u).mul blank (N u j))

noncomputable def adjoint (M : GaussianMatrixProgram word n m) : GaussianMatrixProgram word m n :=
  fun i j => (M j i).conj

noncomputable def add [Fintype A] (blank : A) (M N : GaussianMatrixProgram word n m) :
    GaussianMatrixProgram word n m :=
  fun i j => (M i j).add blank (N i j)

noncomputable def sub [Fintype A] (blank : A) (M N : GaussianMatrixProgram word n m) :
    GaussianMatrixProgram word n m :=
  fun i j => (M i j).sub blank (N i j)

noncomputable def scale [Fintype A] (blank : A) (q : RationalTapeArithmetic word)
    (M : GaussianMatrixProgram word n m) : GaussianMatrixProgram word n m :=
  fun i j => (M i j).scale blank q

noncomputable def weightedSum [Fintype A] {d : ℕ} (blank : A) (q : Fin d → RationalTapeArithmetic word)
    (M : Fin d → GaussianMatrixProgram word n m) : GaussianMatrixProgram word n m :=
  fun i j => GaussianTapeArithmetic.sum blank (fun u => (M u i j).scale blank (q u))

@[simp] theorem constant_at [Fintype A] (M : Matrix (Fin n) (Fin m) GaussianRat) (x : X) :
    (constant (word := word) M).value x = M := by
  ext i j : 1
  simp only [value, constant, Matrix.of_apply, GaussianTapeArithmetic.constant_at]

@[simp] theorem mul_at [Fintype A] (blank : A) (M : GaussianMatrixProgram word n m)
    (N : GaussianMatrixProgram word m k) (x : X) :
    (M.mul blank N).value x = M.value x * N.value x := by
  ext i j : 1
  simp only [value, mul, Matrix.of_apply, Matrix.mul_apply, GaussianTapeArithmetic.sum_at, GaussianTapeArithmetic.mul_at]

@[simp] theorem adjoint_at (M : GaussianMatrixProgram word n m) (x : X) :
    M.adjoint.value x = (M.value x)ᴴ := by
  ext i j : 1
  simp only [adjoint, value, Matrix.of_apply, Matrix.conjTranspose_apply, GaussianTapeArithmetic.conj_at]

@[simp] theorem add_at [Fintype A] (blank : A) (M N : GaussianMatrixProgram word n m) (x : X) :
    (M.add blank N).value x = M.value x + N.value x := by
  ext i j : 1
  simp only [add, value, Matrix.of_apply, Matrix.add_apply, GaussianTapeArithmetic.add_at]

@[simp] theorem sub_at [Fintype A] (blank : A) (M N : GaussianMatrixProgram word n m) (x : X) :
    (M.sub blank N).value x = M.value x - N.value x := by
  ext i j : 1
  simp only [sub, value, Matrix.of_apply, Matrix.sub_apply, GaussianTapeArithmetic.sub_at]

private theorem scale_mul (r : ℚ) (u : GaussianRat) : gaussianRatScale r u = gaussianRatScale r 1 * u := by
  have h : gaussianRatScale r (1 : GaussianRat) = ⟨r,0⟩ := by
    change (⟨r*1,r*0⟩ : GaussianRat) = _
    rw [mul_one, mul_zero]
  rw [h]
  apply QuadraticAlgebra.ext <;> simp [gaussianRatScale, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

@[simp] theorem scale_at [Fintype A] (blank : A) (q : RationalTapeArithmetic word)
    (M : GaussianMatrixProgram word n m) (x : X) :
    (M.scale blank q).value x = gaussianRatScale (q.value x).value 1 • M.value x := by
  ext i j : 1
  simp only [scale, value, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, GaussianTapeArithmetic.scale_at]
  exact scale_mul _ _

@[simp] theorem weightedSum_at [Fintype A] {d : ℕ} (blank : A) (q : Fin d → RationalTapeArithmetic word)
    (M : Fin d → GaussianMatrixProgram word n m) (x : X) :
    (weightedSum blank q M).value x = ∑ i, gaussianRatScale ((q i).value x).value 1 • (M i).value x := by
  ext i j : 1
  simp only [weightedSum, value, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    GaussianTapeArithmetic.sum_at, GaussianTapeArithmetic.scale_at]
  exact Finset.sum_congr rfl fun u _ => scale_mul _ _

end GaussianMatrixProgram

end QMA1D

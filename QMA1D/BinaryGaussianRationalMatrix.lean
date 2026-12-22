import QMA1D.BinaryExpressionSums
import QMA1D.GaussianRationalBits
import QMA1D.EagerFiniteTable

/-! Charged reduced rational matrix operations over Gaussian rationals. -/

namespace QMA1D

open Matrix BinaryRationalExpression

set_option maxHeartbeats 1500000

structure BinaryGaussianRat where
  re : BinaryRational
  im : BinaryRational

def BinaryGaussianRat.value (z : BinaryGaussianRat) : GaussianRat := ⟨z.re.value,z.im.value⟩

def BinaryGaussianRat.fits (w : ℕ) (z : BinaryGaussianRat) : Prop :=
  (z.re.Canonical ∧ RatFitsBits w z.re.value) ∧ (z.im.Canonical ∧ RatFitsBits w z.im.value)

def binaryGaussianReMul (x y : BinaryGaussianRat) : BinaryRationalExpression :=
  ((word x.re).mul (word y.re)).sub ((word x.im).mul (word y.im))

def binaryGaussianImMul (x y : BinaryGaussianRat) : BinaryRationalExpression :=
  ((word x.re).mul (word y.im)).add ((word x.im).mul (word y.re))

private theorem binaryGaussianReMul_value (x y : BinaryGaussianRat) : (binaryGaussianReMul x y).value=(x.value*y.value).re := by
  simp [binaryGaussianReMul,BinaryGaussianRat.value,QuadraticAlgebra.re_mul,sub_eq_add_neg]

private theorem binaryGaussianImMul_value (x y : BinaryGaussianRat) : (binaryGaussianImMul x y).value=(x.value*y.value).im := by
  simp [binaryGaussianImMul,BinaryGaussianRat.value,QuadraticAlgebra.im_mul]

private theorem gaussianRe_sum {ι : Type*} (s : Finset ι) (f : ι → GaussianRat) :
    (∑ i∈s, f i).re=∑ i∈s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => simp only [Finset.sum_insert h,QuadraticAlgebra.re_add,ih]

private theorem gaussianIm_sum {ι : Type*} (s : Finset ι) (f : ι → GaussianRat) :
    (∑ i∈s, f i).im=∑ i∈s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => simp only [Finset.sum_insert h,QuadraticAlgebra.im_add,ih]

def binaryGaussianRatMatrixEntry {n m k : ℕ} (X : Matrix (Fin n) (Fin m) BinaryGaussianRat)
    (Y : Matrix (Fin m) (Fin k) BinaryGaussianRat) (i : Fin n) (j : Fin k) : BinaryGaussianRat × ℕ :=
  let r := (sumFin fun u => binaryGaussianReMul (X i u) (Y u j)).run
  let s := (sumFin fun u => binaryGaussianImMul (X i u) (Y u j)).run
  (⟨r.1,s.1⟩,r.2+s.2+2)

def binaryGaussianRatMatrixEntryBudget (m w : ℕ) : ℕ :=
  let M := 1+9*m
  2*M*stepBudget (M*(w+1))+2

theorem binaryGaussianRatMatrixEntry_spec {n m k : ℕ} (X : Matrix (Fin n) (Fin m) BinaryGaussianRat)
    (Y : Matrix (Fin m) (Fin k) BinaryGaussianRat) (i : Fin n) (j : Fin k) (w : ℕ) (hw : 0<w)
    (hX : ∀ i j, (X i j).fits w) (hY : ∀ i j, (Y i j).fits w) :
    let R := binaryGaussianRatMatrixEntry X Y i j
    R.1.fits ((1+9*m)*(w+1)) ∧ R.1.value=(X.map BinaryGaussianRat.value*Y.map BinaryGaussianRat.value) i j ∧
      R.2≤binaryGaussianRatMatrixEntryBudget m w := by
  let r (a : Fin m) := binaryGaussianReMul (X i a) (Y a j)
  let s (a : Fin m) := binaryGaussianImMul (X i a) (Y a j)
  let M := 1+9*m
  let W := M*(w+1)
  have hr : (sumFin r).literalsBounded w := sumFin_bounded r w hw fun a =>
    ⟨⟨(hX i a).1,(hY a j).1⟩,(hX i a).2,(hY a j).2⟩
  have hs : (sumFin s).literalsBounded w := sumFin_bounded s w hw fun a =>
    ⟨⟨(hX i a).1,(hY a j).2⟩,(hX i a).2,(hY a j).1⟩
  have hrLen : (sumFin r).size≤M := (sumFin_size_le r 8 (fun _ => le_rfl)).trans (by dsimp only [M]; omega)
  have hsLen : (sumFin s).size≤M := (sumFin_size_le s 8 (fun _ => by exact (by decide : 7≤8))).trans (by dsimp only [M]; omega)
  obtain ⟨hrCan,hrExact⟩ := run_exact (sumFin r) w hr
  obtain ⟨hsCan,hsExact⟩ := run_exact (sumFin s) w hs
  have hrWidth := ratFitsBits_mono (Nat.mul_le_mul_right (w+1) hrLen) (value_bits _ w hr)
  have hsWidth := ratFitsBits_mono (Nat.mul_le_mul_right (w+1) hsLen) (value_bits _ w hs)
  have hrB : RatFitsBits W (sumFin r).run.1.value := by rwa [hrExact]
  have hsB : RatFitsBits W (sumFin s).run.1.value := by rwa [hsExact]
  refine ⟨⟨⟨hrCan,hrB⟩,⟨hsCan,hsB⟩⟩,?_,?_⟩
  · apply QuadraticAlgebra.ext
    · change (sumFin r).run.1.value=_
      rw [hrExact,sumFin_value,Matrix.mul_apply,gaussianRe_sum]
      exact Finset.sum_congr rfl fun a _ => binaryGaussianReMul_value (X i a) (Y a j)
    · change (sumFin s).run.1.value=_
      rw [hsExact,sumFin_value,Matrix.mul_apply,gaussianIm_sum]
      exact Finset.sum_congr rfl fun a _ => binaryGaussianImMul_value (X i a) (Y a j)
  · have hrCost := (run_cost (sumFin r) w W hr (Nat.mul_le_mul_right _ hrLen)).trans (Nat.mul_le_mul_right _ hrLen)
    have hsCost := (run_cost (sumFin s) w W hs (Nat.mul_le_mul_right _ hsLen)).trans (Nat.mul_le_mul_right _ hsLen)
    change (sumFin r).run.2+(sumFin s).run.2+2≤2*M*stepBudget W+2
    rw [two_mul,Nat.add_mul]
    omega

def binaryGaussianRatMatrixMultiply {n m k : ℕ} (X : Matrix (Fin n) (Fin m) BinaryGaussianRat)
    (Y : Matrix (Fin m) (Fin k) BinaryGaussianRat) : Matrix (Fin n) (Fin k) BinaryGaussianRat × ℕ :=
  let R := eagerFiniteMatrix (Matrix.of (binaryGaussianRatMatrixEntry X Y))
  (Matrix.of (fun i j => (R i j).1),(∑ i, ∑ j, (R i j).2)+n*k+1)

theorem binaryGaussianRatMatrixMultiply_spec {n m k : ℕ} (X : Matrix (Fin n) (Fin m) BinaryGaussianRat)
    (Y : Matrix (Fin m) (Fin k) BinaryGaussianRat) (w : ℕ) (hw : 0<w)
    (hX : ∀ i j, (X i j).fits w) (hY : ∀ i j, (Y i j).fits w) :
    let R := binaryGaussianRatMatrixMultiply X Y
    (∀ i j, (R.1 i j).fits ((1+9*m)*(w+1))) ∧ R.1.map BinaryGaussianRat.value=X.map BinaryGaussianRat.value*Y.map BinaryGaussianRat.value ∧
      R.2≤n*k*(binaryGaussianRatMatrixEntryBudget m w+1)+1 := by
  intro R
  let E := binaryGaussianRatMatrixEntry X Y
  have h (i : Fin n) (j : Fin k) := binaryGaussianRatMatrixEntry_spec X Y i j w hw hX hY
  refine ⟨fun i j => by simpa only [R,binaryGaussianRatMatrixMultiply,eagerFiniteMatrix_apply,Matrix.of_apply] using (h i j).1,?_,?_⟩
  · ext i j : 1
    simp only [R,binaryGaussianRatMatrixMultiply,eagerFiniteMatrix_apply,Matrix.of_apply,Matrix.map_apply]
    exact (h i j).2.1
  · have hSum : (∑ i : Fin n, ∑ j : Fin k, (E i j).2)≤n*(k*binaryGaussianRatMatrixEntryBudget m w) := by
      calc
        _ ≤ ∑ _ : Fin n, ∑ _ : Fin k, binaryGaussianRatMatrixEntryBudget m w :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => (h i j).2.2))
        _ = _ := by simp
    change R.2≤_
    simp only [R,binaryGaussianRatMatrixMultiply,eagerFiniteMatrix_apply,Matrix.of_apply]
    rw [Nat.mul_add,Nat.mul_assoc,mul_one]
    exact Nat.add_le_add_right (Nat.add_le_add_right hSum _) _

end QMA1D

import QMA1D.GaussianNeumannBits
import QMA1D.GramInverseSquareRoot

/-! Common-denominator matrix Newton iteration with polynomial-size integer operands. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def gaussianNewtonStep {n : ℕ} (C : Matrix (Fin n) (Fin n) GaussianInt) (d : ℕ)
    (X : Matrix (Fin n) (Fin n) GaussianInt × ℕ) :
    Matrix (Fin n) (Fin n) GaussianInt × ℕ :=
  let (Y,D) := X
  (eagerFiniteMatrix (((3*d*D^2 : ℕ) : GaussianInt) • Y-Y*(C*(Y^2))),2*d*D^3)

def gaussianNewtonPacked {n : ℕ} (C : Matrix (Fin n) (Fin n) GaussianInt) (d : ℕ) :
    ℕ → Matrix (Fin n) (Fin n) GaussianInt × ℕ
  | 0 => (1,1)
  | k+1 => gaussianNewtonStep C d (gaussianNewtonPacked C d k)

def gaussianNewtonRational {n : ℕ} (C : Matrix (Fin n) (Fin n) GaussianInt) (d k : ℕ) :
    Matrix (Fin n) (Fin n) GaussianRat :=
  let (Y,D) := gaussianNewtonPacked C d k
  Y.map (gaussianRatScale ((D : ℚ)⁻¹) ∘ gaussianIntRat)

theorem gaussianNewtonPacked_den_pos {n : ℕ} (C : Matrix (Fin n) (Fin n) GaussianInt) (d k : ℕ)
    (hd : 0<d) : 0<(gaussianNewtonPacked C d k).2 := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    change 0<2*d*(gaussianNewtonPacked C d k).2^3
    positivity

private theorem gaussianIntegerMagnitude_sub_le (x y : GaussianInt) :
    gaussianIntegerMagnitude (x-y)≤gaussianIntegerMagnitude x+gaussianIntegerMagnitude y := by
  rw [sub_eq_add_neg]
  exact (gaussianIntegerMagnitude_add_le _ _).trans_eq (by simp [gaussianIntegerMagnitude])

private theorem gaussianIntegerMatrix_mul_bound {n : ℕ} (A B : Matrix (Fin n) (Fin n) GaussianInt)
    {a b : ℕ} (ha : ∀ i j, gaussianIntegerMagnitude (A i j)≤a)
    (hb : ∀ i j, gaussianIntegerMagnitude (B i j)≤b) (i j : Fin n) :
    gaussianIntegerMagnitude ((A*B) i j)≤n*(a*b) := by
  rw [Matrix.mul_apply]
  refine (gaussianIntegerMagnitude_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, a*b := Finset.sum_le_sum (fun k _ =>
      (gaussianIntegerMagnitude_mul_le _ _).trans (Nat.mul_le_mul (ha i k) (hb k j)))
    _ = _ := by simp

theorem gaussianNewtonStep_operand_bits {n : ℕ} (C Y : Matrix (Fin n) (Fin n) GaussianInt)
    (d D p b : ℕ) (hn : n≤2^p) (hd : d≤2^p) (hD : D≤2^b)
    (hC : ∀ i j, gaussianIntegerMagnitude (C i j)≤2^p)
    (hY : ∀ i j, gaussianIntegerMagnitude (Y i j)≤2^b) :
    let S := gaussianNewtonStep C d (Y,D)
    S.2≤2^(3*b+4*p+4) ∧ ∀ i j, gaussianIntegerMagnitude (S.1 i j)≤2^(3*b+4*p+4) := by
  constructor
  · change 2*d*D^3≤_
    calc
      _ ≤ 2*(2^p)*(2^b)^3 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hd) (Nat.pow_le_pow_left hD _)
      _ = 2^(1+p+3*b) := by
        rw [show 3*b=b*3 by omega,pow_add,pow_add,pow_one,pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  · intro i j
    simp only [gaussianNewtonStep,eagerFiniteMatrix_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    have hFirst : gaussianIntegerMagnitude (((3*d*D^2 : ℕ) : GaussianInt)*Y i j)≤2^(3*b+4*p+2) := by
      refine (gaussianIntegerMagnitude_mul_le _ _).trans ?_
      rw [gaussianIntegerMagnitude_natCast]
      calc
        _ ≤ 4*(2^p)*(2^b)^2*(2^b) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by decide : 3≤4) hd) (Nat.pow_le_pow_left hD _)) (hY i j)
        _ = 2^2*2^p*2^(b*2)*2^b := by rw [pow_mul]; rfl
        _ = 2^(p+3*b+2) := by
          rw [← pow_add,← pow_add,← pow_add]
          congr 1
          omega
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    have h₀ (i j : Fin n) : gaussianIntegerMagnitude ((Y^2) i j)≤n*(2^b*2^b) := by
      rw [pow_two]
      exact gaussianIntegerMatrix_mul_bound Y Y hY hY i j
    have h₁ := gaussianIntegerMatrix_mul_bound C (Y^2) hC h₀
    have h₂ := gaussianIntegerMatrix_mul_bound Y (C*(Y^2)) hY h₁ i j
    have hSecond : gaussianIntegerMagnitude ((Y*(C*(Y^2))) i j)≤2^(3*b+4*p+2) := by
      refine h₂.trans ?_
      calc
        _ = n^3*(2^p)^1*(2^b)^3 := by ring
        _ ≤ (2^p)^3*(2^p)^1*(2^b)^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn _))
        _ = 2^(3*b+4*p) := by
          rw [← pow_add,← pow_mul,← pow_mul,← pow_add]
          congr 1
          omega
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    refine (gaussianIntegerMagnitude_sub_le _ _).trans ((Nat.add_le_add hFirst hSecond).trans ?_)
    rw [← two_mul,show 3*b+4*p+4=(3*b+4*p+2)+2 by omega]
    calc
      _ = 2^(3*b+4*p+2)*2 := mul_comm _ _
      _ ≤ 2^(3*b+4*p+2)*2^2 := Nat.mul_le_mul_left _ (by decide)
      _ = _ := (pow_add _ _ _).symm

theorem gaussianNewtonPacked_operand_bits {n : ℕ} (C : Matrix (Fin n) (Fin n) GaussianInt)
    (d p k : ℕ) (hn : n≤2^p) (hd : d≤2^p)
    (hC : ∀ i j, gaussianIntegerMagnitude (C i j)≤2^p) :
    let S := gaussianNewtonPacked C d k
    let B := (4*p+4)*4^k
    S.2≤2^B ∧ ∀ i j, gaussianIntegerMagnitude (S.1 i j)≤2^B := by
  induction k with
  | zero =>
    have hOne : 1≤(2:ℕ)^((4*p+4)*4^0) := one_le_pow₀ (by decide)
    refine ⟨hOne,fun i j => ?_⟩
    change gaussianIntegerMagnitude ((1 : Matrix (Fin n) (Fin n) GaussianInt) i j)≤_
    by_cases h : i=j <;>
      simp only [Matrix.one_apply,h,ite_true,ite_false,gaussianIntegerMagnitude_zero,zero_le]
    exact (show gaussianIntegerMagnitude (1 : GaussianInt)=1 by rfl).trans_le hOne
  | succ k ih =>
    let S := gaussianNewtonPacked C d k
    let B := (4*p+4)*4^k
    have h := gaussianNewtonStep_operand_bits C S.1 d S.2 p B hn hd ih.1 hC ih.2
    have hB : 4*p+4≤B := by
      simpa only [mul_one] using Nat.mul_le_mul_left (4*p+4)
        (one_le_pow₀ (by decide : (1 : ℕ)≤4) (n := k))
    have hExponent : 3*B+4*p+4≤(4*p+4)*4^(k+1) := by
      calc
        _ ≤ B*4 := by omega
        _ = _ := by rw [pow_succ]; exact Nat.mul_assoc ..
    exact ⟨h.1.trans (Nat.pow_le_pow_right (by decide) hExponent),
      fun i j => (h.2 i j).trans (Nat.pow_le_pow_right (by decide) hExponent)⟩

theorem gaussianNewtonPacked_polynomial_bits (p h offset : ℕ) :
    (4*p+4)*4^(h.log2+offset)≤(4*p+4)*4^offset*h^2+((4*p+4)*4^offset) := by
  by_cases hh : h=0
  · subst h
    simp
  · have hLog : 2^h.log2≤h := Nat.log2_self_le hh
    have hPow : 4^h.log2≤h^2 := by
      rw [show (4:ℕ)=2^2 by decide,← pow_mul,Nat.mul_comm 2 _,pow_mul]
      exact Nat.pow_le_pow_left hLog 2
    rw [pow_add]
    calc
      _ ≤ (4*p+4)*(h^2*4^offset) := by gcongr
      _ = (4*p+4)*4^offset*h^2 := by ring
      _ ≤ _ := Nat.le_add_right _ _

end QMA1D

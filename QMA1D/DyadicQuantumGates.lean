import QMA1D.RationalSquareRoot
import QMA1D.GaussianRational
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! A finite circuit alphabet and effective dyadic approximations of its entries. -/

namespace QMA1D

open Matrix
open scoped Kronecker

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

inductive CircuitSingleGate
  | hadamard | phase | phaseInv
  deriving DecidableEq

inductive CircuitAdjacentGate
  | left (a : CircuitSingleGate) | right (a : CircuitSingleGate)
  | cnot | swap
  deriving DecidableEq

def rationalHadamardFactor (p : ℕ) : ℚ := rationalSqrtDyadic (1/2) p

def dyadicCircuitSingleGate (p : ℕ) (g : CircuitSingleGate) : Matrix (Fin 2) (Fin 2) GaussianRat :=
  let r := rationalHadamardFactor p
  match g with
  | .hadamard => !![⟨r,0⟩,⟨r,0⟩;⟨r,0⟩,⟨-r,0⟩]
  | .phase => !![1,0;0,⟨r,r⟩]
  | .phaseInv => !![1,0;0,⟨r,-r⟩]

private def cnotMatrix {R : Type*} [Zero R] [One R] : Matrix (Fin 4) (Fin 4) R :=
  !![1,0,0,0;0,1,0,0;0,0,0,1;0,0,1,0]

private def swapMatrix {R : Type*} [Zero R] [One R] : Matrix (Fin 4) (Fin 4) R :=
  !![1,0,0,0;0,0,1,0;0,1,0,0;0,0,0,1]

def dyadicCircuitAdjacentGate (p : ℕ) (g : CircuitAdjacentGate) : Matrix (Fin 4) (Fin 4) GaussianRat :=
  match g with
  | .left a => Matrix.reindex finProdFinEquiv finProdFinEquiv (dyadicCircuitSingleGate p a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) GaussianRat))
  | .right a => Matrix.reindex finProdFinEquiv finProdFinEquiv ((1 : Matrix (Fin 2) (Fin 2) GaussianRat) ⊗ₖ dyadicCircuitSingleGate p a)
  | .cnot => cnotMatrix
  | .swap => swapMatrix

noncomputable section

private def circuitSingleGateAt (r : ℂ) (g : CircuitSingleGate) : Matrix (Fin 2) (Fin 2) ℂ :=
  match g with
  | .hadamard => !![r,r;r,-r]
  | .phase => !![1,0;0,r+r*Complex.I]
  | .phaseInv => !![1,0;0,r-r*Complex.I]

def circuitSingleGate (g : CircuitSingleGate) : Matrix (Fin 2) (Fin 2) ℂ :=
  circuitSingleGateAt (Real.sqrt (1/2) : ℂ) g

def circuitAdjacentGate (g : CircuitAdjacentGate) : Matrix (Fin 4) (Fin 4) ℂ :=
  match g with
  | .left a => Matrix.reindex finProdFinEquiv finProdFinEquiv (circuitSingleGate a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
  | .right a => Matrix.reindex finProdFinEquiv finProdFinEquiv ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ circuitSingleGate a)
  | .cnot => cnotMatrix
  | .swap => swapMatrix

private theorem circuitSingleGateAt_isometry (a : CircuitSingleGate) (r : ℂ)
    (hR : r^2=(1/2 : ℂ)) (hc : (starRingEnd ℂ) r=r) :
    (circuitSingleGateAt r a)ᴴ*circuitSingleGateAt r a=1 := by
  cases a <;> ext i j : 1 <;> fin_cases i <;> fin_cases j <;>
    simp [circuitSingleGateAt,Matrix.conjTranspose_apply,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.one_apply,hc] <;> ring_nf <;> norm_num [hR,Complex.I_sq] <;> ring

theorem circuitSingleGate_isometry (a : CircuitSingleGate) :
    (circuitSingleGate a)ᴴ*circuitSingleGate a=1 := by
  apply circuitSingleGateAt_isometry
  · have h := Real.sq_sqrt (by norm_num : (0 : ℝ)≤1/2)
    rw [← Complex.ofReal_pow,h,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  · exact Complex.conj_ofReal _

theorem circuitAdjacentGate_isometry (g : CircuitAdjacentGate) :
    (circuitAdjacentGate g)ᴴ*circuitAdjacentGate g=1 := by
  cases g with
  | left a =>
    simp only [circuitAdjacentGate,Matrix.reindex_apply,Matrix.conjTranspose_submatrix]
    rw [Matrix.submatrix_mul_equiv,
      Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,circuitSingleGate_isometry,
      Matrix.conjTranspose_one,Matrix.one_mul,Matrix.one_kronecker_one,Matrix.submatrix_one_equiv]
  | right a =>
    simp only [circuitAdjacentGate,Matrix.reindex_apply,Matrix.conjTranspose_submatrix]
    rw [Matrix.submatrix_mul_equiv,
      Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,circuitSingleGate_isometry,
      Matrix.conjTranspose_one,Matrix.one_mul,Matrix.one_kronecker_one,Matrix.submatrix_one_equiv]
  | cnot =>
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      norm_num [circuitAdjacentGate,cnotMatrix,Matrix.conjTranspose_apply,Matrix.mul_apply,
        Fin.sum_univ_four,Matrix.one_apply]
  | swap =>
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      norm_num [circuitAdjacentGate,swapMatrix,Matrix.conjTranspose_apply,Matrix.mul_apply,
        Fin.sum_univ_four,Matrix.one_apply]

theorem dyadicCircuitSingleGate_entry_error (p : ℕ) (a : CircuitSingleGate) (i j : Fin 2) :
    ‖gaussianRatComplex (dyadicCircuitSingleGate p a i j)-circuitSingleGate a i j‖≤2/(2 : ℝ)^p := by
  let r := rationalHadamardFactor p
  let s := Real.sqrt (1/2)
  have hR : |(r : ℝ)-s|≤1/(2 : ℝ)^p := by
    simpa only [r,s,rationalHadamardFactor,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      (rationalSqrtDyadic_error (x := (1/2 : ℚ)) (by norm_num) p).le
  have hRp : ‖gaussianRatComplex (⟨r,r⟩ : GaussianRat) - ((s : ℂ)+(s : ℂ)*Complex.I)‖≤2/(2 : ℝ)^p := by
    have h := Complex.norm_le_abs_re_add_abs_im
      (gaussianRatComplex (⟨r,r⟩ : GaussianRat)-((s : ℂ)+(s : ℂ)*Complex.I))
    simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,one_mul,
      sub_zero,zero_add,add_zero,gaussianRatComplex_im,gaussianRatComplex_re] at h
    exact h.trans ((add_le_add hR hR).trans_eq (by ring))
  have hRm : ‖gaussianRatComplex (⟨r,-r⟩ : GaussianRat) - ((s : ℂ)-(s : ℂ)*Complex.I)‖≤2/(2 : ℝ)^p := by
    have h := Complex.norm_le_abs_re_add_abs_im
      (gaussianRatComplex (⟨r,-r⟩ : GaussianRat)-((s : ℂ)-(s : ℂ)*Complex.I))
    simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,zero_add,add_zero,
      gaussianRatComplex_im,gaussianRatComplex_re,Rat.cast_neg,neg_sub_neg] at h
    rw [abs_sub_comm s (r : ℝ)] at h
    exact h.trans ((add_le_add hR hR).trans_eq (by ring))
  have hR₀ : ‖gaussianRatComplex (⟨r,0⟩ : GaussianRat)-(s : ℂ)‖≤2/(2 : ℝ)^p := by
    rw [show gaussianRatComplex (⟨r,0⟩ : GaussianRat)=((r : ℝ) : ℂ) by
      apply Complex.ext <;> simp [gaussianRatComplex_re,gaussianRatComplex_im],
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hR.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  cases a <;> fin_cases i <;> fin_cases j <;>
    simp only [circuitSingleGate,circuitSingleGateAt,dyadicCircuitSingleGate,show Real.sqrt (1/2)=s from rfl,
      show rationalHadamardFactor p=r from rfl,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,
      Matrix.cons_val_succ,map_zero,map_one,sub_self,norm_zero] <;>
    (try first | exact hRp | exact hRm | exact hR₀ | positivity)
  all_goals try
    change ‖gaussianRatComplex (⟨-r,0⟩ : GaussianRat)- -(s : ℂ)‖≤_
    rw [show (⟨-r,0⟩ : GaussianRat)= -(⟨r,0⟩ : GaussianRat) by ext <;> simp,map_neg,neg_sub_neg,norm_sub_rev]
    exact hR₀
  all_goals
    first | exact hRp | exact hRm | exact hR₀ |
      change ‖gaussianRatComplex (0 : GaussianRat)-(0 : ℂ)‖≤_
      simp only [map_zero,sub_self,norm_zero]
      positivity |
      change ‖gaussianRatComplex (1 : GaussianRat)-(1 : ℂ)‖≤_
      simp only [map_one,sub_self,norm_zero]
      positivity

end
end QMA1D

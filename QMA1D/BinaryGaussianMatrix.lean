import QMA1D.BinaryGaussianArithmetic
import QMA1D.EagerFiniteTable
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Charged finite Gaussian-integer dot products and matrix multiplication. -/

namespace QMA1D

open Matrix

private def binaryGaussianZero : BinaryGaussianInteger := ⟨⟨false,[]⟩,⟨false,[]⟩⟩

private theorem binaryGaussianZero_value : binaryGaussianZero.value=0 := rfl

private def binaryGaussianDot : List (BinaryGaussianInteger × BinaryGaussianInteger) → BinaryGaussianInteger × ℕ
  | [] => (binaryGaussianZero,1)
  | (x,y)::L =>
    let p := x.multiply y
    let q := binaryGaussianDot L
    let r := p.1.add q.1
    (r.1,p.2+q.2+r.2+1)

private theorem binaryGaussianDot_exact (L : List (BinaryGaussianInteger × BinaryGaussianInteger)) :
    (binaryGaussianDot L).1.value=(L.map (fun p => p.1.value*p.2.value)).sum := by
  induction L with
  | nil => exact binaryGaussianZero_value
  | cons p L ih =>
    rcases p with ⟨x,y⟩
    simp only [binaryGaussianDot,List.map_cons,List.sum_cons,BinaryGaussianInteger.add_exact,
      BinaryGaussianInteger.multiply_exact,ih]

def binaryGaussianDotWork (w k : ℕ) : ℕ := 4*(2+w*(24*w+8))+144*w+20+48*(3*w+1+k)+19

private theorem binaryGaussianDot_size_cost (L : List (BinaryGaussianInteger × BinaryGaussianInteger))
    (w : ℕ) (h : ∀ p∈L, p.1.fits w ∧ p.2.fits w) :
    (binaryGaussianDot L).1.fits (3*w+1+L.length) ∧
      (binaryGaussianDot L).2≤1+L.length*binaryGaussianDotWork w L.length := by
  induction L with
  | nil => exact ⟨⟨by change 0≤_; omega, by change 0≤_; omega⟩,by simp [binaryGaussianDot]⟩
  | cons p L ih =>
    rcases p with ⟨x,y⟩
    obtain ⟨hx,hy⟩ := h (x,y) (List.mem_cons_self ..)
    obtain ⟨hP,hPc⟩ := x.multiply_size_cost y w hx hy
    obtain ⟨hQ,hQc⟩ := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    have hP' : (x.multiply y).1.fits (3*w+1+L.length) := ⟨hP.1.trans (Nat.le_add_right _ _),hP.2.trans (Nat.le_add_right _ _)⟩
    obtain ⟨hR,hRc⟩ := (x.multiply y).1.add_size_cost (binaryGaussianDot L).1 (3*w+1+L.length) hP' hQ
    refine ⟨hR,?_⟩
    have hStep : (x.multiply y).2+((x.multiply y).1.add (binaryGaussianDot L).1).2+1≤binaryGaussianDotWork w L.length := by
      unfold binaryGaussianDotWork
      omega
    have hMono : binaryGaussianDotWork w L.length≤binaryGaussianDotWork w (L.length+1) := by
      unfold binaryGaussianDotWork
      omega
    have hTail := hQc.trans (Nat.add_le_add_left (Nat.mul_le_mul_left L.length hMono) 1)
    dsimp only [binaryGaussianDot,List.length_cons]
    rw [Nat.add_mul,one_mul]
    omega

def binaryGaussianMatrixMultiply {n m k : ℕ}
    (A : Matrix (Fin n) (Fin k) BinaryGaussianInteger) (B : Matrix (Fin k) (Fin m) BinaryGaussianInteger) :
    Matrix (Fin n) (Fin m) BinaryGaussianInteger × ℕ :=
  let C := eagerFiniteMatrix (Matrix.of fun (i : Fin n) (j : Fin m) =>
    binaryGaussianDot (List.ofFn fun l : Fin k => (A i l,B l j)))
  (Matrix.of fun i j => (C i j).1,(∑ i : Fin n, ∑ j : Fin m, (C i j).2)+n*m)

theorem binaryGaussianMatrixMultiply_exact {n m k : ℕ}
    (A : Matrix (Fin n) (Fin k) BinaryGaussianInteger) (B : Matrix (Fin k) (Fin m) BinaryGaussianInteger) :
    (binaryGaussianMatrixMultiply A B).1.map BinaryGaussianInteger.value=
      (A.map BinaryGaussianInteger.value)*(B.map BinaryGaussianInteger.value) := by
  ext i j : 1
  simp only [binaryGaussianMatrixMultiply,eagerFiniteMatrix_apply,Matrix.of_apply,Matrix.map_apply,Matrix.mul_apply,
    binaryGaussianDot_exact,List.map_ofFn,List.sum_ofFn,Function.comp_apply]

theorem binaryGaussianMatrixMultiply_size_cost {n m k : ℕ}
    (A : Matrix (Fin n) (Fin k) BinaryGaussianInteger) (B : Matrix (Fin k) (Fin m) BinaryGaussianInteger)
    (w : ℕ) (hA : ∀ i j, (A i j).fits w) (hB : ∀ i j, (B i j).fits w) :
    (∀ i j, ((binaryGaussianMatrixMultiply A B).1 i j).fits (3*w+1+k)) ∧
      (binaryGaussianMatrixMultiply A B).2≤n*m*(2+k*binaryGaussianDotWork w k) := by
  have h (i : Fin n) (j : Fin m) :
      let C := binaryGaussianDot (List.ofFn fun l : Fin k => (A i l,B l j))
      C.1.fits (3*w+1+k) ∧ C.2≤1+k*binaryGaussianDotWork w k := by
    let L := List.ofFn (fun l : Fin k => (A i l,B l j))
    have hL : ∀ p∈L, p.1.fits w ∧ p.2.fits w := by
      intro p hp
      obtain ⟨l,rfl⟩ := List.mem_ofFn.mp hp
      exact ⟨hA i l,hB l j⟩
    simpa only [L,List.length_ofFn] using binaryGaussianDot_size_cost L w hL
  refine ⟨fun i j => ?_,?_⟩
  · simpa only [binaryGaussianMatrixMultiply,eagerFiniteMatrix_apply,Matrix.of_apply] using (h i j).1
  simp only [binaryGaussianMatrixMultiply,eagerFiniteMatrix_apply,Matrix.of_apply]
  calc
    _ ≤ (∑ _ : Fin n, ∑ _ : Fin m, (1+k*binaryGaussianDotWork w k))+n*m :=
      Nat.add_le_add_right (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
        Finset.sum_le_sum (s := Finset.univ) fun j _ => (h i j).2)) _
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
      change n*(m*(1+k*binaryGaussianDotWork w k))+n*m=n*m*(2+k*binaryGaussianDotWork w k)
      ring

end QMA1D

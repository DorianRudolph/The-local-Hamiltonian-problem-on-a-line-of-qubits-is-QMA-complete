import QMA1D.CoherentXYZTrialEffect

/-! The acceptance effect of the Hadamard test for a selected signed Pauli. -/

namespace QMA1D

open Matrix Finset

noncomputable section

def hadamardReadoutBlock {ι : Type*} [DecidableEq ι]
    (P : Matrix ι ι ℂ) (b : Bool) : Matrix ι ι ℂ :=
  if b then (1/2 : ℂ) • (1-P) else (1/2 : ℂ) • (1+P)

def pauliHadamardReadout {ι : Type*} [DecidableEq ι] (P : Matrix ι ι ℂ) :
    Matrix (ι × Bool) ι ℂ :=
  of fun r j => hadamardReadoutBlock P r.2 r.1 j

private theorem hadamardReadoutBlock_hermitian {ι : Type*} [DecidableEq ι]
    (P : Matrix ι ι ℂ) (hP : P.IsHermitian) (b : Bool) :
    (hadamardReadoutBlock P b)ᴴ=hadamardReadoutBlock P b := by
  cases b <;> simp [hadamardReadoutBlock,Matrix.conjTranspose_smul,hP.eq]

private theorem hadamardReadoutBlock_idempotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (hP : P*P=1) :
    hadamardReadoutBlock P true * hadamardReadoutBlock P true = hadamardReadoutBlock P true := by
  simp only [hadamardReadoutBlock,ite_true,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,hP]
  module

theorem pauliHadamardReadout_effect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (hP : P.IsHermitian) (hU : P*P=1) :
    matrixPullback (pauliHadamardReadout P) (basisReadout Prod.snd) = signedPauliTest 1 P := by
  have hBlock :
      matrixPullback (pauliHadamardReadout P) (basisReadout Prod.snd) =
        (hadamardReadoutBlock P true)ᴴ * hadamardReadoutBlock P true := by
    change (pauliHadamardReadout P)ᴴ * basisReadout Prod.snd * pauliHadamardReadout P = _
    rw [Matrix.mul_assoc]
    ext i j : 1
    simp only [basisReadout,Matrix.mul_apply,Matrix.diagonal_apply,
      Matrix.conjTranspose_apply,pauliHadamardReadout,Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro r _
    rw [Fintype.sum_bool]
    simp [Finset.sum_ite_eq']
  rw [hBlock,hadamardReadoutBlock_hermitian _ hP,hadamardReadoutBlock_idempotent _ hU]
  simp [hadamardReadoutBlock,signedPauliTest,smul_sub]

theorem signedPauliHadamardReadout_effect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (hP : P.IsHermitian) (hU : P*P=1) (negative : Bool) :
    matrixPullback (pauliHadamardReadout (if negative then -P else P)) (basisReadout Prod.snd) =
      signedPauliTest (if negative then -1 else 1) P := by
  cases negative
  · exact pauliHadamardReadout_effect P hP hU
  · rw [ite_eq_left rfl,ite_eq_left rfl,pauliHadamardReadout_effect (-P) hP.neg (by simp [hU])]
    simp [signedPauliTest,neg_div,neg_smul,smul_neg]

end
end QMA1D

import QMA1D.BinaryLeastSquaresInverse

/-! Charged finite powers on Gaussian-rational matrices. -/

namespace QMA1D

open Matrix

def binaryGaussianRatPower {n : ℕ} (A : Matrix (Fin n) (Fin n) BinaryGaussianRat) :
    ℕ → Matrix (Fin n) (Fin n) BinaryGaussianRat × ℕ
  | 0 => (eagerFiniteMatrix (Matrix.of binaryGaussianIdentityEntry),n*n+1)
  | k+1 =>
    let S := binaryGaussianRatPower A k
    let P := binaryGaussianRatMatrixMultiply A S.1
    (P.1,S.2+P.2+1)

def binaryGaussianRatPowerWidth (n w k : ℕ) : ℕ := (2*(1+9*n))^k*(w+1)

private theorem binaryGaussianRatPowerWidth_mono (n w : ℕ) : Monotone (binaryGaussianRatPowerWidth n w) := by
  intro a b hab
  unfold binaryGaussianRatPowerWidth
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hab)

def binaryGaussianRatPowerBudget (n k W : ℕ) : ℕ :=
  n*n+1+k*(n*n*(binaryGaussianRatMatrixEntryBudget n W+1)+2)

theorem binaryGaussianRatPower_spec {n : ℕ} (A : Matrix (Fin n) (Fin n) BinaryGaussianRat)
    (w k W : ℕ) (hA : ∀ i j, (A i j).fits w) (hW : binaryGaussianRatPowerWidth n w k≤W) :
    let R := binaryGaussianRatPower A k
    R.1.map BinaryGaussianRat.value=(A.map BinaryGaussianRat.value)^k ∧
      (∀ i j, (R.1 i j).fits (binaryGaussianRatPowerWidth n w k)) ∧ R.2≤binaryGaussianRatPowerBudget n k W := by
  induction k with
  | zero =>
    refine ⟨?_,fun i j => ?_,?_⟩
    · ext i j : 1
      simpa only [binaryGaussianRatPower,eagerFiniteMatrix_apply,Matrix.of_apply,Matrix.map_apply,pow_zero] using
        (binaryGaussianIdentityEntry_spec i j).1
    · simpa only [binaryGaussianRatPower,eagerFiniteMatrix_apply,Matrix.of_apply] using
        BinaryGaussianRat.fits_mono (binaryGaussianIdentityEntry_spec i j).2 (by simp [binaryGaussianRatPowerWidth])
    · simp [binaryGaussianRatPower,binaryGaussianRatPowerBudget]
  | succ k ih =>
    let S := binaryGaussianRatPower A k
    let V := binaryGaussianRatPowerWidth n w k
    let P := binaryGaussianRatMatrixMultiply A S.1
    have hV : V≤W := (binaryGaussianRatPowerWidth_mono n w (Nat.le_succ k)).trans hW
    have hv : w+1≤V := by
      have hh : binaryGaussianRatPowerWidth n w 0≤V := binaryGaussianRatPowerWidth_mono n w (Nat.zero_le k)
      rwa [show binaryGaussianRatPowerWidth n w 0=w+1 by simp [binaryGaussianRatPowerWidth]] at hh
    obtain ⟨hS,hFit,hCost⟩ := ih hV
    have hAV (i j : Fin n) := BinaryGaussianRat.fits_mono (hA i j) (by omega : w≤V)
    obtain ⟨hP,hPV,_⟩ := binaryGaussianRatMatrixMultiply_spec A S.1 V (by omega) hAV hFit
    obtain ⟨_,_,hPC⟩ := binaryGaussianRatMatrixMultiply_spec A S.1 W (by omega)
      (fun i j => BinaryGaussianRat.fits_mono (hAV i j) hV) (fun i j => BinaryGaussianRat.fits_mono (hFit i j) hV)
    change S.1.map BinaryGaussianRat.value=_ at hS
    change P.1.map BinaryGaussianRat.value=_ at hPV
    refine ⟨?_,fun i j => ?_,?_⟩
    · change P.1.map BinaryGaussianRat.value=_
      rw [hPV,hS,pow_succ']
    · change (P.1 i j).fits _
      apply BinaryGaussianRat.fits_mono (hP i j)
      calc
        (1+9*n)*(V+1)≤(1+9*n)*(2*V) := Nat.mul_le_mul_left _ (by omega)
        _=binaryGaussianRatPowerWidth n w (k+1) := by simp only [V,binaryGaussianRatPowerWidth,pow_succ]; ring
    · change S.2≤_ at hCost
      change P.2≤_ at hPC
      change S.2+P.2+1≤_
      unfold binaryGaussianRatPowerBudget at *
      rw [Nat.add_mul,one_mul]
      omega

end QMA1D

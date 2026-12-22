import QMA1D.BinaryGaussianMatrixEntries
import QMA1D.GaussianPowerActionBits

/-! Charged products for the projected core basis filter. -/

namespace QMA1D

open Matrix

def binaryGaussianPowerAction {n m : ℕ} (A : Matrix (Fin n) (Fin n) BinaryGaussianInteger)
    (B : Matrix (Fin n) (Fin m) BinaryGaussianInteger) : ℕ → Matrix (Fin n) (Fin m) BinaryGaussianInteger × ℕ
  | 0 => (B,1)
  | k+1 =>
    let S := binaryGaussianPowerAction A B k
    let P := binaryGaussianMatrixMultiply A S.1
    let C := eagerFiniteMatrix (P.1.map BinaryGaussianInteger.canonical)
    (C,S.2+P.2+(∑ i, ∑ j, ((P.1 i j).re.magnitude.length+(P.1 i j).im.magnitude.length+2))+1)

theorem binaryGaussianPowerAction_exact {n m : ℕ} (A : Matrix (Fin n) (Fin n) BinaryGaussianInteger)
    (B : Matrix (Fin n) (Fin m) BinaryGaussianInteger) (k : ℕ) :
    (binaryGaussianPowerAction A B k).1.map BinaryGaussianInteger.value=
      eagerMatrixPowerAction (A.map BinaryGaussianInteger.value) (B.map BinaryGaussianInteger.value) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := binaryGaussianMatrixMultiply_exact A (binaryGaussianPowerAction A B k).1
    rw [ih] at h
    have he (i : Fin n) (j : Fin m) := congrArg (fun M : Matrix (Fin n) (Fin m) GaussianInt => M i j) h
    ext i j : 1
    simpa only [binaryGaussianPowerAction,eagerMatrixPowerAction,eagerFiniteMatrix_apply,Matrix.map_apply,
      BinaryGaussianInteger.canonical_value] using he i j

private theorem canonical_fits_from_magnitude (z : BinaryGaussianInteger) (w : ℕ) (h : gaussianIntegerMagnitude z.value<2^w) :
    z.canonical.fits w := by
  have hAbs (a : BinaryInteger) : a.value.natAbs=binaryValueLE a.magnitude := by unfold BinaryInteger.value; split <;> simp
  simp only [gaussianIntegerMagnitude,BinaryGaussianInteger.value,hAbs] at h
  exact ⟨binaryCanonicalWord_fits (by omega),binaryCanonicalWord_fits (by omega)⟩

def binaryPowerActionWidth (p k : ℕ) : ℕ := p+2*p*k+1

theorem binaryGaussianPowerAction_bits {n m : ℕ} (A : Matrix (Fin n) (Fin n) BinaryGaussianInteger)
    (B : Matrix (Fin n) (Fin m) BinaryGaussianInteger) (p k : ℕ) (hn : n≤2^p)
    (hA : ∀ i j, gaussianIntegerMagnitude (A i j).value≤2^p)
    (hB : ∀ i j, (B i j).fits p ∧ gaussianIntegerMagnitude (B i j).value≤2^p) :
    ∀ i j, ((binaryGaussianPowerAction A B k).1 i j).fits (binaryPowerActionWidth p k) := by
  intro i j
  cases k with
  | zero => exact ⟨(hB i j).1.1.trans (by unfold binaryPowerActionWidth; omega),
      (hB i j).1.2.trans (by unfold binaryPowerActionWidth; omega)⟩
  | succ k =>
    let P := (binaryGaussianMatrixMultiply A (binaryGaussianPowerAction A B k).1).1 i j
    simp only [binaryGaussianPowerAction,eagerFiniteMatrix_apply,Matrix.map_apply]
    change P.canonical.fits _
    have he := congrArg (fun M : Matrix (Fin n) (Fin m) GaussianInt => M i j) (binaryGaussianPowerAction_exact A B (k+1))
    simp only [binaryGaussianPowerAction,eagerFiniteMatrix_apply,Matrix.map_apply,BinaryGaussianInteger.canonical_value] at he
    change P.value=_ at he
    apply canonical_fits_from_magnitude
    rw [he]
    exact (gaussianPowerAction_operand_bits (A.map BinaryGaussianInteger.value) (B.map BinaryGaussianInteger.value) p p hn
      hA (fun i j => (hB i j).2) (k+1) i j).trans_lt (by unfold binaryPowerActionWidth; exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

def binaryGaussianPowerActionStepBudget (n m w : ℕ) : ℕ :=
  n*m*(2+n*binaryGaussianDotWork w n)+n*m*(2*(3*w+1+n)+2)+1

theorem binaryGaussianPowerAction_cost {n m : ℕ} (A : Matrix (Fin n) (Fin n) BinaryGaussianInteger)
    (B : Matrix (Fin n) (Fin m) BinaryGaussianInteger) (p k W : ℕ) (hn : n≤2^p)
    (hA : ∀ i j, (A i j).fits p ∧ gaussianIntegerMagnitude (A i j).value≤2^p)
    (hB : ∀ i j, (B i j).fits p ∧ gaussianIntegerMagnitude (B i j).value≤2^p) (hW : binaryPowerActionWidth p k≤W) :
    (binaryGaussianPowerAction A B k).2≤1+k*binaryGaussianPowerActionStepBudget n m W := by
  induction k with
  | zero => simp [binaryGaussianPowerAction]
  | succ k ih =>
    let S := binaryGaussianPowerAction A B k
    let P := binaryGaussianMatrixMultiply A S.1
    have hK : binaryPowerActionWidth p k≤W := by
      unfold binaryPowerActionWidth at hW ⊢
      rw [Nat.mul_add,mul_one] at hW
      omega
    have hp : p≤W := by unfold binaryPowerActionWidth at hK; omega
    have hFit (i j : Fin n) : (A i j).fits W := ⟨(hA i j).1.1.trans hp,(hA i j).1.2.trans hp⟩
    have hS (i : Fin n) (j : Fin m) : (S.1 i j).fits W := by
      obtain ⟨ha,hb⟩ := binaryGaussianPowerAction_bits A B p k hn (fun i j => (hA i j).2) hB i j
      exact ⟨ha.trans hK,hb.trans hK⟩
    obtain ⟨hP,hPC⟩ := binaryGaussianMatrixMultiply_size_cost A S.1 W hFit hS
    have hTerm (i : Fin n) (j : Fin m) : (P.1 i j).re.magnitude.length+(P.1 i j).im.magnitude.length+2≤2*(3*W+1+n)+2 := by
      obtain ⟨ha,hb⟩ := hP i j
      change (P.1 i j).re.magnitude.length≤_ at ha
      change (P.1 i j).im.magnitude.length≤_ at hb
      omega
    have hTotal : (∑ i : Fin n, ∑ j : Fin m, ((P.1 i j).re.magnitude.length+(P.1 i j).im.magnitude.length+2))≤
        n*m*(2*(3*W+1+n)+2) :=
      (Finset.sum_le_sum (g := fun _ => ∑ _ : Fin m, (2*(3*W+1+n)+2)) (fun i _ => Finset.sum_le_sum (fun j _ => hTerm i j))).trans_eq
        (by simp [Nat.mul_assoc])
    have hOld := ih hK
    change S.2≤_ at hOld
    change P.2≤_ at hPC
    change S.2+P.2+(∑ i : Fin n, ∑ j : Fin m, ((P.1 i j).re.magnitude.length+(P.1 i j).im.magnitude.length+2))+1≤
      1+(k+1)*binaryGaussianPowerActionStepBudget n m W
    rw [Nat.add_mul,one_mul]
    unfold binaryGaussianPowerActionStepBudget at *
    omega

end QMA1D

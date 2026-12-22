import QMA1D.BinaryGaussianMatrix
import QMA1D.BinaryCanonicalWord

/-! Charged entrywise operations for materialized Gaussian integer matrices. -/

namespace QMA1D

open Matrix

private def binaryMatrixEntries {n m : ℕ} (f : Fin n → Fin m → BinaryGaussianInteger × ℕ) :
    Matrix (Fin n) (Fin m) BinaryGaussianInteger × ℕ :=
  let C := eagerFiniteMatrix (Matrix.of f)
  (Matrix.of fun i j => (C i j).1,(∑ i : Fin n, ∑ j : Fin m, (C i j).2)+n*m)

private theorem binaryMatrixEntries_apply {n m : ℕ} (f : Fin n → Fin m → BinaryGaussianInteger × ℕ) (i j) :
    (binaryMatrixEntries f).1 i j=(f i j).1 := by
  simp only [binaryMatrixEntries,Matrix.of_apply,eagerFiniteMatrix_apply]

private theorem binaryMatrixEntries_cost {n m : ℕ} (f : Fin n → Fin m → BinaryGaussianInteger × ℕ)
    (k : ℕ) (h : ∀ i j, (f i j).2≤k) : (binaryMatrixEntries f).2≤n*m*(k+1) := by
  simp only [binaryMatrixEntries,eagerFiniteMatrix_apply,Matrix.of_apply]
  calc
    _ ≤ (∑ _ : Fin n, ∑ _ : Fin m, k)+n*m :=
      Nat.add_le_add_right (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
        Finset.sum_le_sum (s := Finset.univ) (fun j _ => h i j))) _
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
      change n*(m*k)+n*m=n*m*(k+1)
      ring

def BinaryGaussianInteger.canonical (x : BinaryGaussianInteger) : BinaryGaussianInteger :=
  ⟨{x.re with magnitude := binaryCanonicalWord x.re.magnitude},
   {x.im with magnitude := binaryCanonicalWord x.im.magnitude}⟩

@[simp] theorem BinaryGaussianInteger.canonical_value (x : BinaryGaussianInteger) :
    x.canonical.value=x.value := by
  apply Zsqrtd.ext <;> simp only [canonical,value,BinaryInteger.value,binaryCanonicalWord_value]

def BinaryGaussianInteger.fromWord (d : List Bool) : BinaryGaussianInteger := ⟨⟨false,d⟩,⟨false,[]⟩⟩

@[simp] theorem BinaryGaussianInteger.fromWord_value (d : List Bool) :
    (BinaryGaussianInteger.fromWord d).value=(binaryValueLE d : GaussianInt) := rfl

def binaryGaussianMatrixScale {n m : ℕ} (d : List Bool) (A : Matrix (Fin n) (Fin m) BinaryGaussianInteger) :
    Matrix (Fin n) (Fin m) BinaryGaussianInteger × ℕ :=
  binaryMatrixEntries fun i j => (BinaryGaussianInteger.fromWord d).multiply (A i j)

def binaryGaussianMatrixSub {n m : ℕ} (A B : Matrix (Fin n) (Fin m) BinaryGaussianInteger) :
    Matrix (Fin n) (Fin m) BinaryGaussianInteger × ℕ :=
  binaryMatrixEntries fun i j =>
    let r := (A i j).add (B i j).negate
    (r.1.canonical,r.2+r.1.re.magnitude.length+r.1.im.magnitude.length+4)

theorem binaryGaussianMatrixSub_entry {n m : ℕ} (A B : Matrix (Fin n) (Fin m) BinaryGaussianInteger) (i j) :
    (binaryGaussianMatrixSub A B).1 i j=((A i j).add (B i j).negate).1.canonical := by
  simp only [binaryGaussianMatrixSub,binaryMatrixEntries_apply]

theorem binaryGaussianMatrixScale_exact {n m : ℕ} (d : List Bool) (A : Matrix (Fin n) (Fin m) BinaryGaussianInteger) :
    (binaryGaussianMatrixScale d A).1.map BinaryGaussianInteger.value=
      (binaryValueLE d : GaussianInt) • A.map BinaryGaussianInteger.value := by
  ext i j : 1
  simp only [binaryGaussianMatrixScale,Matrix.map_apply,binaryMatrixEntries_apply,BinaryGaussianInteger.multiply_exact,
    BinaryGaussianInteger.fromWord_value,Matrix.smul_apply,smul_eq_mul]

theorem binaryGaussianMatrixSub_exact {n m : ℕ} (A B : Matrix (Fin n) (Fin m) BinaryGaussianInteger) :
    (binaryGaussianMatrixSub A B).1.map BinaryGaussianInteger.value=
      A.map BinaryGaussianInteger.value-B.map BinaryGaussianInteger.value := by
  ext i j : 1
  simp only [binaryGaussianMatrixSub,Matrix.map_apply,binaryMatrixEntries_apply,Matrix.sub_apply,
    BinaryGaussianInteger.canonical_value,BinaryGaussianInteger.add_exact,BinaryGaussianInteger.negate_exact,
    sub_eq_add_neg]

theorem binaryGaussianMatrixScale_size_cost {n m : ℕ} (d : List Bool) (A : Matrix (Fin n) (Fin m) BinaryGaussianInteger)
    (w : ℕ) (hd : d.length≤w) (hA : ∀ i j, (A i j).fits w) :
    (∀ i j, ((binaryGaussianMatrixScale d A).1 i j).fits (3*w+1)) ∧
      (binaryGaussianMatrixScale d A).2≤n*m*(4*(2+w*(24*w+8))+144*w+21) := by
  have hD : (BinaryGaussianInteger.fromWord d).fits w := ⟨hd,Nat.zero_le _⟩
  have he (i j) := (BinaryGaussianInteger.fromWord d).multiply_size_cost (A i j) w hD (hA i j)
  refine ⟨(fun i j => by simpa only [binaryGaussianMatrixScale,binaryMatrixEntries_apply] using (he i j).1),?_⟩
  exact binaryMatrixEntries_cost _ _ fun i j => (he i j).2

theorem binaryGaussianMatrixSub_size_cost {n m : ℕ} (A B : Matrix (Fin n) (Fin m) BinaryGaussianInteger)
    (w : ℕ) (hA : ∀ i j, (A i j).fits w) (hB : ∀ i j, (B i j).fits w) :
    (∀ i j, ((binaryGaussianMatrixSub A B).1 i j).fits (w+1)) ∧
      (binaryGaussianMatrixSub A B).2≤n*m*(50*w+25) := by
  have he (i j) := (A i j).add_size_cost (B i j).negate w (hA i j) (hB i j)
  refine ⟨?_,?_⟩
  · intro i j
    simp only [binaryGaussianMatrixSub,binaryMatrixEntries_apply]
    exact ⟨(binaryCanonicalWord_length_le _).trans (he i j).1.1,
      (binaryCanonicalWord_length_le _).trans (he i j).1.2⟩
  · have hEq : 50*w+25=50*w+24+1 := by omega
    rw [hEq]
    refine binaryMatrixEntries_cost _ _ fun i j => ?_
    have h := (he i j).2
    obtain ⟨h₁,h₂⟩ := (he i j).1
    change ((A i j).add (B i j).negate).2 + ((A i j).add (B i j).negate).1.re.magnitude.length +
      ((A i j).add (B i j).negate).1.im.magnitude.length + 4 ≤ _
    omega

end QMA1D

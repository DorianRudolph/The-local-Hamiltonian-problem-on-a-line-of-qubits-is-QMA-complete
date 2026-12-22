import QMA1D.BinaryGaussianRatEntries

/-! Charged finite sums and scalings of Gaussian-rational matrices. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000

def binaryGaussianRatMatrixStar {n m : ℕ} (X : Matrix (Fin n) (Fin m) BinaryGaussianRat) :
    Matrix (Fin m) (Fin n) BinaryGaussianRat := Matrix.of fun i j => (X j i).star

theorem binaryGaussianRatMatrixStar_exact {n m : ℕ} (X : Matrix (Fin n) (Fin m) BinaryGaussianRat) :
    (binaryGaussianRatMatrixStar X).map BinaryGaussianRat.value=(X.map BinaryGaussianRat.value)ᴴ := by
  ext i j : 1
  simp [binaryGaussianRatMatrixStar,Matrix.conjTranspose_apply]

theorem binaryGaussianRatMatrixStar_bits {n m w : ℕ} (X : Matrix (Fin n) (Fin m) BinaryGaussianRat)
    (h : ∀ i j, (X i j).fits w) (i : Fin m) (j : Fin n) : ((binaryGaussianRatMatrixStar X) i j).fits w :=
  BinaryGaussianRat.star_fits (h j i)

def binaryGaussianRatMatrixScale {n m : ℕ} (q : BinaryRational) (X : Matrix (Fin n) (Fin m) BinaryGaussianRat) :
    Matrix (Fin n) (Fin m) BinaryGaussianRat × ℕ :=
  let R := eagerFiniteMatrix (Matrix.of fun i j => (X i j).scale q)
  (Matrix.of fun i j => (R i j).1,(∑ i, ∑ j, (R i j).2)+n*m+1)

theorem binaryGaussianRatMatrixScale_spec {n m : ℕ} (q : BinaryRational) (X : Matrix (Fin n) (Fin m) BinaryGaussianRat)
    (w : ℕ) (hq : q.Canonical ∧ RatFitsBits w q.value) (hX : ∀ i j, (X i j).fits w) :
    let R := binaryGaussianRatMatrixScale q X
    R.1.map BinaryGaussianRat.value=(X.map BinaryGaussianRat.value).map (gaussianRatScale q.value) ∧
      (∀ i j, (R.1 i j).fits (2*w)) ∧ R.2≤n*m*(2*rationalInstructionBudget 0 w+3)+1 := by
  intro R
  have h (i : Fin n) (j : Fin m) := (X i j).scale_spec q w w hq (hX i j)
  refine ⟨?_,fun i j => ?_,?_⟩
  · ext i j : 1
    simpa only [R,binaryGaussianRatMatrixScale,eagerFiniteMatrix_apply,Matrix.of_apply,Matrix.map_apply] using (h i j).1
  · simpa only [R,binaryGaussianRatMatrixScale,eagerFiniteMatrix_apply,Matrix.of_apply,two_mul] using (h i j).2
  · have hSum : (∑ i : Fin n, ∑ j : Fin m, ((X i j).scale q).2)≤n*(m*(2*rationalInstructionBudget 0 w+2)) := by
      calc
        _ ≤ ∑ _ : Fin n, ∑ _ : Fin m, (2*rationalInstructionBudget 0 w+2) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => (X i j).scale_cost q w hq (hX i j)))
        _ = _ := by simp
    simp only [R,binaryGaussianRatMatrixScale,eagerFiniteMatrix_apply,Matrix.of_apply]
    rw [show 2*rationalInstructionBudget 0 w+3=(2*rationalInstructionBudget 0 w+2)+1 by omega,Nat.mul_add,Nat.mul_assoc,mul_one]
    exact Nat.add_le_add_right (Nat.add_le_add_right hSum _) _

def binaryGaussianRatSum {r : ℕ} (X : Fin r → BinaryGaussianRat) : BinaryGaussianRat × ℕ :=
  let re := binaryRationalFold .sum (List.ofFn fun i => (X i).re)
  let im := binaryRationalFold .sum (List.ofFn fun i => (X i).im)
  (⟨re.1,im.1⟩,re.2+im.2+2)

theorem binaryGaussianRatSum_spec {r w : ℕ} (X : Fin r → BinaryGaussianRat) (h : ∀ i, (X i).fits w) :
    let R := binaryGaussianRatSum X
    let W := 1+r*(w+1)
    R.1.value=∑ i, (X i).value ∧ R.1.fits W ∧ R.2≤2*(1+r*(rationalInstructionBudget 0 W+2))+2 := by
  intro R W
  let re := List.ofFn fun i => (X i).re
  let im := List.ofFn fun i => (X i).im
  have hRe (z : BinaryRational) (hz : z∈re) : z.Canonical ∧ RatFitsBits w z.value := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact (h i).1
  have hIm (z : BinaryRational) (hz : z∈im) : z.Canonical ∧ RatFitsBits w z.value := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact (h i).2
  obtain ⟨hr,hrE⟩ := binaryRationalFold_exact .sum re (fun _ hz => (hRe _ hz).1)
  obtain ⟨hi,hiE⟩ := binaryRationalFold_exact .sum im (fun _ hz => (hIm _ hz).1)
  have hcRe : (binaryRationalFold .sum re).1.value=∑ i, (X i).re.value := by
    rw [hrE]
    change (re.map BinaryRational.value).sum=_
    simp [re,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  have hcIm : (binaryRationalFold .sum im).1.value=∑ i, (X i).im.value := by
    rw [hiE]
    change (im.map BinaryRational.value).sum=_
    simp [im,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  have hrSize : re.length=r := List.length_ofFn
  have hiSize : im.length=r := List.length_ofFn
  have hrW := binaryRationalFold_bits .sum re w hRe
  have hiW := binaryRationalFold_bits .sum im w hIm
  rw [hrSize] at hrW
  rw [hiSize] at hiW
  refine ⟨?_,⟨⟨hr,hrW⟩,⟨hi,hiW⟩⟩,?_⟩
  · have hRe_sum (s : Finset (Fin r)) : (∑ i∈s, (X i).value).re=∑ i∈s, (X i).re.value := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s h ih => simp only [Finset.sum_insert h,QuadraticAlgebra.re_add,ih]; rfl
    have hIm_sum (s : Finset (Fin r)) : (∑ i∈s, (X i).value).im=∑ i∈s, (X i).im.value := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s h ih => simp only [Finset.sum_insert h,QuadraticAlgebra.im_add,ih]; rfl
    exact QuadraticAlgebra.ext (hcRe.trans (hRe_sum _).symm) (hcIm.trans (hIm_sum _).symm)
  · have hRC := binaryRationalFold_cost .sum re w W hRe (by rw [hrSize])
    have hIC := binaryRationalFold_cost .sum im w W hIm (by rw [hiSize])
    rw [hrSize] at hRC
    rw [hiSize] at hIC
    change (binaryRationalFold .sum re).2+(binaryRationalFold .sum im).2+2≤_
    omega

def binaryGaussianRatMatrixSum {r n m : ℕ} (X : Fin r → Matrix (Fin n) (Fin m) BinaryGaussianRat) :
    Matrix (Fin n) (Fin m) BinaryGaussianRat × ℕ :=
  let R := eagerFiniteMatrix (Matrix.of fun i j => binaryGaussianRatSum (fun k => X k i j))
  (Matrix.of fun i j => (R i j).1,(∑ i, ∑ j, (R i j).2)+1)

def binaryGaussianRatMatrixSumBudget (r n m w : ℕ) : ℕ :=
  let W := 1+r*(w+1)
  n*m*(2*(1+r*(rationalInstructionBudget 0 W+2))+2)+1

theorem binaryGaussianRatMatrixSum_spec {r n m w : ℕ} (X : Fin r → Matrix (Fin n) (Fin m) BinaryGaussianRat)
    (hX : ∀ k i j, (X k i j).fits w) :
    let R := binaryGaussianRatMatrixSum X
    R.1.map BinaryGaussianRat.value=∑ k, (X k).map BinaryGaussianRat.value ∧
      (∀ i j, (R.1 i j).fits (1+r*(w+1))) ∧ R.2≤binaryGaussianRatMatrixSumBudget r n m w := by
  intro R
  have h (i : Fin n) (j : Fin m) := binaryGaussianRatSum_spec (fun k => X k i j) (fun k => hX k i j)
  refine ⟨?_,fun i j => ?_,?_⟩
  · ext i j : 1
    simpa only [R,binaryGaussianRatMatrixSum,eagerFiniteMatrix_apply,Matrix.of_apply,Matrix.map_apply,Matrix.sum_apply] using (h i j).1
  · simpa only [R,binaryGaussianRatMatrixSum,eagerFiniteMatrix_apply,Matrix.of_apply] using (h i j).2.1
  · simp only [R,binaryGaussianRatMatrixSum,binaryGaussianRatMatrixSumBudget,eagerFiniteMatrix_apply,Matrix.of_apply]
    apply Nat.add_le_add_right
    calc
      _ ≤ ∑ _ : Fin n, ∑ _ : Fin m, (2*(1+r*(rationalInstructionBudget 0 (1+r*(w+1))+2))+2) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => (h i j).2.2))
      _ = _ := by simp [Nat.mul_assoc]

def binaryGaussianRatPullback {n m : ℕ} (X : Matrix (Fin n) (Fin m) BinaryGaussianRat)
    (A : Matrix (Fin n) (Fin n) BinaryGaussianRat) : Matrix (Fin m) (Fin m) BinaryGaussianRat × ℕ :=
  let S := binaryGaussianRatMatrixMultiply (binaryGaussianRatMatrixStar X) A
  let R := binaryGaussianRatMatrixMultiply S.1 X
  (R.1,S.2+R.2+n*m+1)

def binaryGaussianRatPullbackWidth (n w : ℕ) : ℕ := (1+9*n)*((1+9*n)*(w+1)+1)

def binaryGaussianRatPullbackBudget (n m w : ℕ) : ℕ :=
  let W := (1+9*n)*(w+1)
  m*n*(binaryGaussianRatMatrixEntryBudget n w+1)+1+m*m*(binaryGaussianRatMatrixEntryBudget n W+1)+1+n*m+1

theorem binaryGaussianRatPullback_spec {n m : ℕ} (X : Matrix (Fin n) (Fin m) BinaryGaussianRat)
    (A : Matrix (Fin n) (Fin n) BinaryGaussianRat) (w : ℕ) (hw : 0<w)
    (hX : ∀ i j, (X i j).fits w) (hA : ∀ i j, (A i j).fits w) :
    let R := binaryGaussianRatPullback X A
    R.1.map BinaryGaussianRat.value=(X.map BinaryGaussianRat.value)ᴴ*(A.map BinaryGaussianRat.value)*(X.map BinaryGaussianRat.value) ∧
      (∀ i j, (R.1 i j).fits (binaryGaussianRatPullbackWidth n w)) ∧ R.2≤binaryGaussianRatPullbackBudget n m w := by
  intro R
  let S := binaryGaussianRatMatrixMultiply (binaryGaussianRatMatrixStar X) A
  let T := binaryGaussianRatMatrixMultiply S.1 X
  let W := (1+9*n)*(w+1)
  obtain ⟨hS,hE,hC⟩ := binaryGaussianRatMatrixMultiply_spec (binaryGaussianRatMatrixStar X) A w hw
    (binaryGaussianRatMatrixStar_bits X hX) hA
  have hW : w+1≤W := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨hF,hR,hRC⟩ := binaryGaussianRatMatrixMultiply_spec S.1 X W (by omega) hS
    (fun i j => BinaryGaussianRat.fits_mono (hX i j) (by omega))
  refine ⟨?_,hF,?_⟩
  · change (binaryGaussianRatMatrixMultiply S.1 X).1.map BinaryGaussianRat.value=_
    rw [hR,show S.1.map BinaryGaussianRat.value=_ from hE,binaryGaussianRatMatrixStar_exact]
  · change S.2≤m*n*(binaryGaussianRatMatrixEntryBudget n w+1)+1 at hC
    change T.2≤m*m*(binaryGaussianRatMatrixEntryBudget n W+1)+1 at hRC
    change S.2+T.2+n*m+1≤_
    change _≤m*n*(binaryGaussianRatMatrixEntryBudget n w+1)+1+m*m*(binaryGaussianRatMatrixEntryBudget n W+1)+1+n*m+1
    omega

end QMA1D

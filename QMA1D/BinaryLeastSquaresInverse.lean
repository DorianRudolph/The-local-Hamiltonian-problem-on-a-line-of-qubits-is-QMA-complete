import QMA1D.BinaryGaussianRatEntries
import QMA1D.BinaryLeastSquares

/-! Charged construction and evaluation of the Part I least-squares inverse. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000

def binaryGaussianIdentityEntry {n : ℕ} (i j : Fin n) : BinaryGaussianRat :=
  ⟨binaryEncodeRational (if i=j then 1 else 0),binaryEncodeRational 0⟩

theorem binaryGaussianIdentityEntry_spec {n : ℕ} (i j : Fin n) :
    (binaryGaussianIdentityEntry i j).value=(1 : Matrix (Fin n) (Fin n) GaussianRat) i j ∧
      (binaryGaussianIdentityEntry i j).fits 1 := by
  by_cases h : i=j
  · subst j
    refine ⟨?_,?_⟩
    · apply QuadraticAlgebra.ext <;> simp [binaryGaussianIdentityEntry,BinaryGaussianRat.value]
    · simp only [binaryGaussianIdentityEntry,BinaryGaussianRat.fits,binaryEncodeRational_exact]
      exact ⟨⟨binaryEncodeRational_canonical _,by unfold RatFitsBits; decide⟩,
        ⟨binaryEncodeRational_canonical _,by unfold RatFitsBits; decide⟩⟩
  · refine ⟨?_,?_⟩
    · apply QuadraticAlgebra.ext <;> simp [binaryGaussianIdentityEntry,BinaryGaussianRat.value,h]
    · simp only [binaryGaussianIdentityEntry,ite_eq_right h,BinaryGaussianRat.fits,binaryEncodeRational_exact]
      exact ⟨⟨binaryEncodeRational_canonical _,by unfold RatFitsBits; decide⟩,
        ⟨binaryEncodeRational_canonical _,by unfold RatFitsBits; decide⟩⟩

def binaryLeastSquaresInverse {n : ℕ} (A : Matrix (Fin n) (Fin n) BinaryGaussianRat) (μ : BinaryRational) (k : ℕ) :
    Matrix (Fin n) (Fin n) BinaryGaussianRat × ℕ :=
  let B := eagerFiniteMatrix (Matrix.of fun i j => ((A j i).star).scale μ)
  let P := binaryGaussianRatMatrixMultiply (Matrix.of fun i j => (B i j).1) A
  let T := eagerFiniteMatrix (Matrix.of fun i j => (binaryGaussianIdentityEntry i j).add (P.1 i j).neg)
  let R := binaryLeastSquaresIterate (Matrix.of fun i j => (T i j).1) (Matrix.of fun i j => (B i j).1) k
  (R.1,R.2+P.2+∑ i, ∑ j, ((B i j).2+(T i j).2+5))

private theorem gaussianScale_one_mul (μ : ℚ) (z : GaussianRat) : gaussianRatScale μ 1*z=gaussianRatScale μ z := by
  apply QuadraticAlgebra.ext <;> simp [gaussianRatScale,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]

def binaryLeastSquaresInverseBudget (n w k : ℕ) : ℕ :=
  let V := (1+9*n)*(2*w+1)
  binaryLeastSquaresIterateBudget n (V+2) k+n*n*(binaryGaussianRatMatrixEntryBudget n (2*w)+1)+1+
    n*n*(2*rationalInstructionBudget 0 w+2+(2*rationalInstructionBudget 0 V+2)+5)

theorem binaryLeastSquaresInverse_spec {n : ℕ} (A : Matrix (Fin n) (Fin n) BinaryGaussianRat) (μ : BinaryRational)
    (k w : ℕ) (hw : 0<w) (hA : ∀ i j, (A i j).fits w) (hμ : μ.Canonical ∧ RatFitsBits w μ.value) :
    let R := (binaryLeastSquaresInverse A μ k).1
    (∀ i j, (R i j).re.Canonical ∧ (R i j).im.Canonical) ∧
      R.map BinaryGaussianRat.value=finiteLeastSquaresInverse (A.map BinaryGaussianRat.value) μ.value k ∧
      (binaryLeastSquaresInverse A μ k).2≤binaryLeastSquaresInverseBudget n w k := by
  intro R
  let B := eagerFiniteMatrix (Matrix.of fun i j => ((A j i).star).scale μ)
  let B' := Matrix.of fun i j => (B i j).1
  let P := binaryGaussianRatMatrixMultiply B' A
  let T := eagerFiniteMatrix (Matrix.of fun i j => (binaryGaussianIdentityEntry i j).add (P.1 i j).neg)
  let T' := Matrix.of fun i j => (T i j).1
  let A' := A.map BinaryGaussianRat.value
  let V := (1+9*n)*(2*w+1)
  have hB (i j : Fin n) : (B' i j).value=gaussianRatScale μ.value 1*(A'ᴴ i j) ∧ (B' i j).fits (2*w) := by
    have h := BinaryGaussianRat.scale_spec μ (A j i).star w w hμ (BinaryGaussianRat.star_fits (hA j i))
    simp only [B',B,eagerFiniteMatrix_apply,Matrix.of_apply]
    rw [gaussianScale_one_mul,Matrix.conjTranspose_apply]
    change (BinaryGaussianRat.scale μ (A j i).star).1.value = gaussianRatScale μ.value (star (A j i).value) ∧ _
    simpa only [BinaryGaussianRat.star_value,two_mul] using h
  have hBV : B'.map BinaryGaussianRat.value=gaussianRatScale μ.value 1 • A'ᴴ := by
    ext i j : 1
    simpa only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul] using (hB i j).1
  have hA' (i j : Fin n) := BinaryGaussianRat.fits_mono (hA i j) (by omega : w≤2*w)
  obtain ⟨hP,hPV,hPC⟩ := binaryGaussianRatMatrixMultiply_spec B' A (2*w) (by omega) (fun i j => (hB i j).2) hA'
  change P.1.map BinaryGaussianRat.value=_ at hPV
  have hT (i j : Fin n) : (T' i j).value=(1 : Matrix (Fin n) (Fin n) GaussianRat) i j-(P.1 i j).value ∧
      (T' i j).fits (V+2) := by
    have h := BinaryGaussianRat.add_spec (binaryGaussianIdentityEntry i j) (P.1 i j).neg 1 V
      (binaryGaussianIdentityEntry_spec i j).2 (BinaryGaussianRat.neg_fits (hP i j))
    simp only [T',T,eagerFiniteMatrix_apply,Matrix.of_apply]
    simpa only [BinaryGaussianRat.neg_value,binaryGaussianIdentityEntry_spec,sub_eq_add_neg,add_comm 1 V,add_assoc] using h
  have hTV : T'.map BinaryGaussianRat.value=1-(gaussianRatScale μ.value 1 • A'ᴴ)*A' := by
    rw [← hBV,← hPV]
    ext i j : 1
    simpa only [Matrix.map_apply,Matrix.sub_apply] using (hT i j).1
  obtain ⟨hCan,hExact⟩ := binaryLeastSquaresIterate_exact T' B' k
    (fun i j => ⟨(hT i j).2.1.1,(hT i j).2.2.1⟩) (fun i j => ⟨(hB i j).2.1.1,(hB i j).2.2.1⟩)
  refine ⟨hCan,?_,?_⟩
  · change (binaryLeastSquaresIterate T' B' k).1.map BinaryGaussianRat.value=_
    rw [hExact,hTV,hBV,finiteLeastSquaresInverse]
  · have hVW : 2*w+1≤V := Nat.le_mul_of_pos_left _ (by omega)
    have hRC := binaryLeastSquaresIterate_cost T' B' k (V+2) (fun i j => (hT i j).2)
      (fun i j => BinaryGaussianRat.fits_mono (hB i j).2 (by omega))
    have hSum : (∑ i : Fin n, ∑ j : Fin n, ((B i j).2+(T i j).2+5))≤
        n*n*(2*rationalInstructionBudget 0 w+2+(2*rationalInstructionBudget 0 V+2)+5) := by
      have hTerm (i j : Fin n) : (B i j).2+(T i j).2+5≤
          2*rationalInstructionBudget 0 w+2+(2*rationalInstructionBudget 0 V+2)+5 := by
        have hBC := BinaryGaussianRat.scale_cost μ (A j i).star w hμ (BinaryGaussianRat.star_fits (hA j i))
        have hTC := BinaryGaussianRat.add_cost (binaryGaussianIdentityEntry i j) (P.1 i j).neg V
          (BinaryGaussianRat.fits_mono (binaryGaussianIdentityEntry_spec i j).2 (by omega)) (BinaryGaussianRat.neg_fits (hP i j))
        simpa only [B,T,eagerFiniteMatrix_apply,Matrix.of_apply] using Nat.add_le_add_right (Nat.add_le_add hBC hTC) 5
      calc
        _ ≤ ∑ _ : Fin n, ∑ _ : Fin n, (2*rationalInstructionBudget 0 w+2+(2*rationalInstructionBudget 0 V+2)+5) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hTerm i j))
        _ = _ := by simp [Nat.mul_assoc]
    change (binaryLeastSquaresIterate T' B' k).2+P.2+(∑ i : Fin n, ∑ j : Fin n, ((B i j).2+(T i j).2+5))≤_
    change P.2≤_ at hPC
    unfold binaryLeastSquaresInverseBudget
    dsimp only [V] at *
    omega

end QMA1D

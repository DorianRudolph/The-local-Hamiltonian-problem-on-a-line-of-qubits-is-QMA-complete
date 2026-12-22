import QMA1D.GaussianMatrixPacking
import QMA1D.FiniteRationalMatrixSolve
import QMA1D.GaussianNeumannRationalBits

/-! Exact fixed-dimensional interpolation with a single shared denominator per iterate. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def finiteLeastSquaresIteratePacked {n : ℕ} (T B : Matrix (Fin n) (Fin n) GaussianRat) (k : ℕ) :
    Matrix (Fin n) (Fin n) GaussianRat :=
  gaussianNeumannRational (gaussianMatrixNumerator T) (gaussianMatrixNumerator B)
    (gaussianMatrixDenominator T) k (1/(gaussianMatrixDenominator B : ℚ))

private theorem finiteLeastSquaresIterate_complex {n : ℕ} (T B : Matrix (Fin n) (Fin n) GaussianRat) (k : ℕ) :
    (finiteLeastSquaresIterate T B k).map gaussianRatComplex=
      ∑ j ∈ Finset.range k, (T.map gaussianRatComplex)^j*(B.map gaussianRatComplex) := by
  induction k with
  | zero => simp [finiteLeastSquaresIterate]
  | succ k ih =>
    rw [finiteLeastSquaresIterate,eagerFiniteMatrix_eq, Matrix.map_add _ (map_add _), Matrix.map_mul,ih,
      Finset.sum_range_succ',pow_zero,Matrix.one_mul,add_comm,Matrix.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [pow_succ',Matrix.mul_assoc]

theorem finiteLeastSquaresIteratePacked_eq {n : ℕ} (T B : Matrix (Fin n) (Fin n) GaussianRat) (k : ℕ) :
    finiteLeastSquaresIteratePacked T B k=finiteLeastSquaresIterate T B k := by
  have h : (finiteLeastSquaresIteratePacked T B k).map gaussianRatComplex =
      (finiteLeastSquaresIterate T B k).map gaussianRatComplex := by
    rw [finiteLeastSquaresIteratePacked,gaussianNeumannRational_exact _ _ _ _ (gaussianMatrixDenominator_pos T),
      ← gaussianPackedComplex,gaussianMatrixPacking_exact,finiteLeastSquaresIterate_complex]
    simp only [one_div,Rat.cast_inv,Rat.cast_natCast,Finset.smul_sum,← Matrix.mul_smul]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun A => (T.map gaussianRatComplex)^j*A) (gaussianMatrixPacking_exact B)
  ext i j : 1
  exact gaussianRatComplex_injective (congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i j) h)

theorem finiteLeastSquaresIterate_bits {n : ℕ} (T B : Matrix (Fin n) (Fin n) GaussianRat)
    (p k : ℕ) (hT : ∀ i j, GaussianRatFitsBits p (T i j)) (hB : ∀ i j, GaussianRatFitsBits p (B i j))
    (i j : Fin n) :
    let w := max (n.log2+1) ((2*n*n+1)*p+1)
    GaussianRatFitsBits ((3*w+4)+(3*w+2)*k) (finiteLeastSquaresIterate T B k i j) := by
  intro w
  let d := gaussianMatrixDenominator T
  let D := gaussianMatrixDenominator B
  obtain ⟨hd,hX⟩ := gaussianMatrixPacking_bits T p hT
  obtain ⟨hD,hY⟩ := gaussianMatrixPacking_bits B p hB
  have hN : n≤2^w := Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hMax : 2^((2*n*n+1)*p+1)≤(2 : ℕ)^w := Nat.pow_le_pow_right (by decide) (le_max_right _ _)
  have hD₀ : 0<D := gaussianMatrixDenominator_pos B
  have hScale : RatFitsBits (w+1) (1/(D : ℚ)) := by
    rw [one_div]
    apply ratFitsBits_inv _ (Nat.cast_ne_zero.mpr hD₀.ne')
    exact ratFitsBits_natCast _ (hD.trans_lt (hMax.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))) (by omega)
  rw [← finiteLeastSquaresIteratePacked_eq]
  have h := gaussianNeumannRational_bits (gaussianMatrixNumerator T) (gaussianMatrixNumerator B)
    d k w (w+1) _ hScale (gaussianMatrixDenominator_pos T) (hd.trans hMax) hN
    (fun i j => (hX i j).trans hMax) (fun i j => (hY i j).trans hMax) i j
  exact h.mono (by omega)

end QMA1D

import QMA1D.RationalRotatedBackground
import QMA1D.RationalCoreAxisBits
import QMA1D.RationalOutputBits

/-! Polynomial-width inputs to the two rational Part II field programs. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000

private theorem gaussianRatPauli_bits (a : PauliAxis) (i j : Fin 2) : GaussianRatFitsBits 1 (gaussianRatPauli a i j) := by
  cases a <;> fin_cases i <;> fin_cases j <;> unfold GaussianRatFitsBits RatFitsBits <;> decide

private theorem pauli_sum_bits (f : PauliAxis → ℚ) (w : ℕ) (h : ∀ a, RatFitsBits w (f a)) :
    RatFitsBits (3*w+4) (∑ a, f a) := by
  have hc : Fintype.card PauliAxis=3 := by decide
  have he := ratFitsBits_finset_sum Finset.univ f w (fun a _ => h a)
  rw [Finset.card_univ,hc] at he
  exact ratFitsBits_mono (by omega) he

theorem referenceXYZLocalTermsRat_bits {m w : ℕ} (H : RationalXYZChain (m+1)) (h : H.fitsBits w)
    (i : Fin (m+1)) (a b : Fin 2) : GaussianRatFitsBits (3*w+7) (referenceXYZLocalTermsRat H i a b) := by
  have hc : Fintype.card PauliAxis=3 := by decide
  have hOne {r : ℚ} (z : GaussianRat) : gaussianRatScale r 1*z=gaussianRatScale r z := by
    apply QuadraticAlgebra.ext <;> simp [gaussianRatScale,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  have hZ (k : PauliAxis) : GaussianRatFitsBits (w+1) (gaussianRatScale (H.field i k) (gaussianRatPauli k a b)) :=
    (gaussianRatPauli_bits k a b).scale (h.2.2 i k)
  unfold referenceXYZLocalTermsRat
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,hOne]
  have hB := GaussianRatFitsBits.sum Finset.univ _ _ (fun k _ => hZ k)
  rw [Finset.card_univ,hc] at hB
  exact hB.mono (by omega)

theorem rationalPauliRotation_bits {v : ℕ} (U : Matrix (Fin 2) (Fin 2) GaussianRat)
    (hU : ∀ i j, GaussianRatFitsBits v (U i j)) (a b : PauliAxis) :
    RatFitsBits (160*v+351) (rationalPauliRotation U a b) := by
  have hH (i j : Fin 2) : GaussianRatFitsBits v (Uᴴ i j) := (hU j i).star
  have hA := GaussianRatFitsBits.matrix_mul hU (gaussianRatPauli_bits b)
  have hB := GaussianRatFitsBits.matrix_mul hA hH
  have hC := GaussianRatFitsBits.matrix_mul (gaussianRatPauli_bits a) hB
  have hT := GaussianRatFitsBits.sum Finset.univ (fun i : Fin 2 => (gaussianRatPauli a*(U*gaussianRatPauli b*Uᴴ)) i i)
    _ (fun i _ => hC i i)
  have hHalf : RatFitsBits 2 (2 : ℚ) := by unfold RatFitsBits; decide
  simp only [Finset.card_univ,Fintype.card_fin] at hT
  have h := ratFitsBits_div_total hT.1 hHalf
  exact ratFitsBits_mono (by omega) h

theorem referenceRotatedLocalTermsRat_bits {m v w : ℕ} (H : RationalXYZChain (m+1))
    (h : H.fitsBits w) (U : Matrix (Fin 2) (Fin 2) GaussianRat) (hU : ∀ i j, GaussianRatFitsBits v (U i j))
    (i : Fin (m+1)) (a b : Fin 2) : GaussianRatFitsBits (20*v+48*w+137) (referenceRotatedLocalTermsRat H U i a b) := by
  have hH (i j : Fin 2) : GaussianRatFitsBits v (Uᴴ i j) := (hU j i).star
  have hA := GaussianRatFitsBits.matrix_mul hU (referenceXYZLocalTermsRat_bits H h i)
  have hB := GaussianRatFitsBits.matrix_mul hA hH a b
  simp only [Fintype.card_fin] at hB
  exact hB.mono (by omega)

theorem referenceRotatedInteractionsRat_bits {m v w : ℕ} (H : RationalXYZChain (m+1))
    (h : H.fitsBits w) (U : Matrix (Fin 2) (Fin 2) GaussianRat) (hU : ∀ i j, GaussianRatFitsBits v (U i j))
    (e : Fin m) (r : Fin 9) : RatFitsBits (3*w+960*v+2110) (referenceRotatedInteractionsRat H U e r) := by
  let a := (responseAxisPairEquiv.symm r).1
  let b := (responseAxisPairEquiv.symm r).2
  have hSum := pauli_sum_bits (fun k => H.exchange e k*rationalPauliRotation U a k*rationalPauliRotation U b k)
    (w+(160*v+351)+(160*v+351)) (fun k => ratFitsBits_mul (ratFitsBits_mul (h.2.1 e k)
        (rationalPauliRotation_bits U hU a k)) (rationalPauliRotation_bits U hU b k))
  let t := ∑ k : PauliAxis, H.exchange e k*rationalPauliRotation U a k*rationalPauliRotation U b k
  change RatFitsBits _ (max (-1) (min 1 t))
  have hNeg : RatFitsBits (3*w+960*v+2110) (-1 : ℚ) :=
    ratFitsBits_mono (by omega) (by unfold RatFitsBits; decide : RatFitsBits 1 (-1:ℚ))
  have hOne : RatFitsBits (3*w+960*v+2110) (1 : ℚ) :=
    ratFitsBits_mono (by omega) (by unfold RatFitsBits; decide : RatFitsBits 1 (1:ℚ))
  by_cases hUpper : t≤1
  · rw [min_eq_right hUpper]
    by_cases hLower : -1≤t
    · rw [max_eq_right hLower]
      exact ratFitsBits_mono (by omega) hSum
    · rw [max_eq_left (le_of_not_ge hLower)]
      exact hNeg
  · rw [min_eq_left (le_of_not_ge hUpper),max_eq_right (by norm_num)]
    exact hOne

end QMA1D

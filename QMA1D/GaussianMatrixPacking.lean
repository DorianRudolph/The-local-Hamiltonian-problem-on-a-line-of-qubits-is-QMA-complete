import QMA1D.GaussianNewtonExact
import QMA1D.ResponseRationalCoreBasis
import QMA1D.RationalArithmeticBits

/-! Pack reduced Gaussian rationals for the bounded integer Newton iteration. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def gaussianMatrixDenominator {n : ℕ} (X : Matrix (Fin n) (Fin n) GaussianRat) : ℕ :=
  ∏ ij : Fin n × Fin n, (X ij.1 ij.2).re.den*(X ij.1 ij.2).im.den

def gaussianMatrixNumerator {n : ℕ} (X : Matrix (Fin n) (Fin n) GaussianRat) : Matrix (Fin n) (Fin n) GaussianInt :=
  let d := gaussianMatrixDenominator X
  Matrix.of fun i j => ⟨(X i j).re.num*(d/(X i j).re.den : ℕ), (X i j).im.num*(d/(X i j).im.den : ℕ)⟩

theorem gaussianMatrixDenominator_pos {n : ℕ} (X : Matrix (Fin n) (Fin n) GaussianRat) :
    0<gaussianMatrixDenominator X := Finset.prod_pos fun _ _ => Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)

theorem gaussianMatrixPacking_bits {n : ℕ} (X : Matrix (Fin n) (Fin n) GaussianRat) (p : ℕ)
    (h : ∀ i j, RatFitsBits p (X i j).re ∧ RatFitsBits p (X i j).im) :
    let b := (2*n*n+1)*p+1
    gaussianMatrixDenominator X≤2^b ∧ ∀ i j, gaussianIntegerMagnitude (gaussianMatrixNumerator X i j)≤2^b := by
  intro b
  let d := gaussianMatrixDenominator X
  let w := 2*n*n*p
  have hd : d≤2^w := by
    unfold d gaussianMatrixDenominator
    calc
      _ ≤ ∏ _ : Fin n × Fin n, (2^p)*(2^p) := Finset.prod_le_prod' fun z _ =>
        Nat.mul_le_mul (h z.1 z.2).1.2.le (h z.1 z.2).2.2.le
      _ = _ := by
        simp only [Finset.prod_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,← pow_add,← pow_mul,w]
        congr 1
        ring
  have hval {q : ℚ} (hq : RatFitsBits p q) :
      (q.num*(d/q.den : ℕ) : ℤ).natAbs≤2^(p+w) := by
    rw [Int.natAbs_mul,Int.natAbs_natCast,pow_add]
    exact Nat.mul_le_mul hq.1.le ((Nat.div_le_self _ _).trans hd)
  refine ⟨hd.trans (Nat.pow_le_pow_right (by decide) (by unfold b w; rw [Nat.add_mul,one_mul]; omega)),?_⟩
  intro i j
  change (((X i j).re.num*(d/(X i j).re.den : ℕ) : ℤ).natAbs)+
    ((X i j).im.num*(d/(X i j).im.den : ℕ) : ℤ).natAbs≤2^b
  refine (Nat.add_le_add (hval (h i j).1) (hval (h i j).2)).trans_eq ?_
  rw [← two_mul,← pow_succ']
  congr 1
  unfold b w
  ring

private theorem gaussianMatrixDenominator_dvd {n : ℕ} (X : Matrix (Fin n) (Fin n) GaussianRat) (i j : Fin n) :
    (X i j).re.den∣gaussianMatrixDenominator X ∧ (X i j).im.den∣gaussianMatrixDenominator X := by
  have h : (X i j).re.den*(X i j).im.den∣gaussianMatrixDenominator X :=
    Finset.dvd_prod_of_mem (fun z : Fin n × Fin n => (X z.1 z.2).re.den*(X z.1 z.2).im.den) (Finset.mem_univ (i,j))
  exact ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩

noncomputable section

private theorem gaussianPack_component {q : ℚ} {d : ℕ} (hd : 0<d) (hq : q.den∣d) :
    (d : ℝ)⁻¹*((q.num*(d/q.den : ℕ) : ℤ) : ℝ)=(q : ℝ) := by
  have h : ((d/q.den : ℕ) : ℝ)*(q.den : ℝ)=d := by exact_mod_cast Nat.div_mul_cancel hq
  rw [Int.cast_mul,Int.cast_natCast,Rat.cast_def]
  have hd' : (d : ℝ)≠0 := Nat.cast_ne_zero.mpr hd.ne'
  have hq' : (q.den : ℝ)≠0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  field_simp [hd',hq']
  linear_combination (q.num : ℝ)*h

theorem gaussianMatrixPacking_exact {n : ℕ} (X : Matrix (Fin n) (Fin n) GaussianRat) :
    gaussianPackedComplex (gaussianMatrixNumerator X) (gaussianMatrixDenominator X)=X.map gaussianRatComplex := by
  ext i j : 1
  have hd := gaussianMatrixDenominator_pos X
  obtain ⟨he,hf⟩ := gaussianMatrixDenominator_dvd X i j
  have h₁ := gaussianPack_component hd he
  have h₂ := gaussianPack_component hd hf
  apply Complex.ext
  · simp only [gaussianPackedComplex,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,gaussianMatrixNumerator,Matrix.of_apply,
      gaussianRatComplex_re,GaussianInt.toComplex_def₂,← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.mul_re,
      Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
    exact h₁
  · simp only [gaussianPackedComplex,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,gaussianMatrixNumerator,Matrix.of_apply,
      gaussianRatComplex_im,GaussianInt.toComplex_def₂,← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.mul_im,
      Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_one,mul_zero,zero_mul,add_zero,zero_add]
    exact h₂

theorem gaussianRatComplex_injective : Function.Injective gaussianRatComplex := by
  intro x y h
  apply QuadraticAlgebra.ext
  · have hr := congrArg Complex.re h
    rw [gaussianRatComplex_re,gaussianRatComplex_re] at hr
    exact_mod_cast hr
  · have hi := congrArg Complex.im h
    rw [gaussianRatComplex_im,gaussianRatComplex_im] at hi
    exact_mod_cast hi

theorem gaussianNewtonRational_packed_eq {n : ℕ} (G : Matrix (Fin n) (Fin n) GaussianRat) (k : ℕ) :
    gaussianNewtonRational (gaussianMatrixNumerator G) (gaussianMatrixDenominator G) k=
      eagerGramInverseSqrtNewton G k := by
  have h := gaussianNewtonRational_exact (gaussianMatrixNumerator G) (gaussianMatrixDenominator_pos G) k
  rw [gaussianMatrixPacking_exact,← gaussianRat_matrix_newton,← eagerGramInverseSqrtNewton_exact] at h
  ext i j : 1
  exact gaussianRatComplex_injective (congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i j) h)

end

def responseRationalCoreBasisPacked (p : ℕ) : Matrix (Fin 8) (Fin 2) GaussianRat :=
  let k := (p+4).log2+1
  let V := eagerFiniteMatrix (responseProjectedCalibrationApprox (p+4*k+10))
  let G := eagerFiniteMatrix (Vᴴ*V)
  V*gaussianNewtonRational (gaussianMatrixNumerator G) (gaussianMatrixDenominator G) k

theorem responseRationalCoreBasisPacked_eq (p : ℕ) :
    responseRationalCoreBasisPacked p=responseRationalCoreBasis p := by
  simp only [responseRationalCoreBasisPacked,responseRationalCoreBasis,gaussianNewtonRational_packed_eq]

end QMA1D

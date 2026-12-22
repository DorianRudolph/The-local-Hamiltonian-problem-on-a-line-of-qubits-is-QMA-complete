import QMA1D.ResponseRationalSource
import QMA1D.EagerFiniteTable

/-! A single integer denominator for all mediator source columns. -/

namespace QMA1D

open Matrix

def responseSourceBasisDenominator (W : Matrix (Fin 8) (Fin 2) GaussianRat) : ℕ :=
  ∏ i : Fin 8, ∏ j : Fin 2, (W i j).re.den*(W i j).im.den

theorem responseSourceBasisDenominator_pos (W : Matrix (Fin 8) (Fin 2) GaussianRat) :
    0 < responseSourceBasisDenominator W := by
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j _
  exact Nat.mul_pos (W i j).re.den_pos (W i j).im.den_pos

private theorem responseSourceBasisDenominator_dvd (W : Matrix (Fin 8) (Fin 2) GaussianRat)
    (i : Fin 8) (j : Fin 2) :
    (W i j).re.den ∣ responseSourceBasisDenominator W ∧
      (W i j).im.den ∣ responseSourceBasisDenominator W := by
  have h₀ : (W i j).re.den*(W i j).im.den ∣ ∏ j : Fin 2, (W i j).re.den*(W i j).im.den :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  have h₁ : (∏ j : Fin 2, (W i j).re.den*(W i j).im.den) ∣ responseSourceBasisDenominator W :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  exact ⟨(dvd_mul_right _ _).trans (h₀.trans h₁),(dvd_mul_left _ _).trans (h₀.trans h₁)⟩

def responseClearRatDenominator (D : ℕ) (q : ℚ) : ℤ := q.num*(D/q.den : ℕ)

private theorem responseClearRatDenominator_exact (D : ℕ) (q : ℚ) (hD : q.den ∣ D) :
    ((responseClearRatDenominator D q : ℤ) : ℚ) = (D : ℚ)*q := by
  have hEq : (D/q.den)*q.den = D := Nat.div_mul_cancel hD
  have hDen : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  have hQ : q = (q.num : ℚ)/(q.den : ℚ) := (Rat.num_div_den q).symm
  rw [responseClearRatDenominator,Int.cast_mul,Int.cast_natCast]
  conv_rhs => rw [hQ]
  rw [← mul_div_assoc]
  apply (eq_div_iff hDen).mpr
  have hEqQ : ((D/q.den : ℕ) : ℚ)*(q.den : ℚ) = D := by exact_mod_cast hEq
  rw [mul_assoc,hEqQ,mul_comm]

def responseSourceBasisNumerator (W : Matrix (Fin 8) (Fin 2) GaussianRat) : Matrix (Fin 8) (Fin 2) GaussianInt :=
  let D := responseSourceBasisDenominator W
  eagerFiniteMatrix (Matrix.of fun i j =>
    ⟨responseClearRatDenominator D (W i j).re,responseClearRatDenominator D (W i j).im⟩)

private theorem responseSourceBasisNumerator_exact (W : Matrix (Fin 8) (Fin 2) GaussianRat)
    (i : Fin 8) (j : Fin 2) :
    (responseSourceBasisNumerator W i j : ℂ) =
      (responseSourceBasisDenominator W : ℂ) * gaussianRatComplex (W i j) := by
  let D := responseSourceBasisDenominator W
  obtain ⟨hre,him⟩ := responseSourceBasisDenominator_dvd W i j
  have hR := congrArg (fun q : ℚ => (q : ℝ)) (responseClearRatDenominator_exact D (W i j).re hre)
  have hI := congrArg (fun q : ℚ => (q : ℝ)) (responseClearRatDenominator_exact D (W i j).im him)
  rw [responseSourceBasisNumerator,eagerFiniteMatrix_apply,GaussianInt.toComplex_def₂]
  apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.natCast_re,Complex.natCast_im,Complex.intCast_re,Complex.intCast_im,
    Complex.I_re,Complex.I_im,gaussianRatComplex_re,gaussianRatComplex_im,mul_zero,zero_mul,sub_zero,
    add_zero,zero_add,mul_one,Matrix.of_apply] <;> push_cast at hR hI <;> assumption

def responseIntegerSourceFromBasis (W : Matrix (Fin 8) (Fin 2) GaussianInt) :
    Matrix (Fin 65472) (Fin 24) GaussianInt :=
  eagerFiniteMatrix (Matrix.of fun i j =>
    let v := responseExcitedTripletEquiv (responseCertificateRowEquiv.symm i)
    let c := responseSourceColumnEquiv j
    if v.2.1 = responseSingleFlip c.2.1 then
      W (responseSpinNumbering 3 v.1) c.1 * W (responseSpinNumbering 3 v.2.2) c.2.2
    else 0)

theorem responseIntegerSourceFromBasis_exact (W : Matrix (Fin 8) (Fin 2) GaussianRat) :
    (responseIntegerSourceFromBasis (responseSourceBasisNumerator W)).map GaussianInt.toComplex =
      ((responseSourceBasisDenominator W : ℂ)^2) •
        (responseRationalSourceFromBasis W).map gaussianRatComplex := by
  ext i j : 1
  simp only [responseIntegerSourceFromBasis,eagerFiniteMatrix_apply,responseRationalSourceFromBasis,
    Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply]
  split_ifs
  · simp only [map_mul,responseSourceBasisNumerator_exact]
    ring
  · simp only [map_zero,mul_zero]

end QMA1D

import QMA1D.ResponseRationalCalibration
import QMA1D.ResponseProgrammablePair

/-! Compute the entire two-core second-order matrix, including its on-site byproducts. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def responseRationalComplexCoordinates (v : Fin 12 → ℚ) (j : Fin 6) : GaussianRat :=
  ⟨v (Fin.castAdd 6 j),v (Fin.natAdd 6 j)⟩

def responseRationalSecondOrder (G : Matrix (Fin 24) (Fin 24) GaussianRat)
    (x : Fin 6 → GaussianRat) : Matrix (Fin 4) (Fin 4) GaussianRat :=
  Matrix.of fun u v => -(∑ j : Fin 6, ∑ k : Fin 6,
    star (x j)*G (responseGramIndex j u) (responseGramIndex k v)*x k)

noncomputable section

def responseCanonicalSecondOrder (x : Fin 6 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  -((responseMixedSource responseCanonicalSource x)ᴴ * responseExcitedHamiltonian⁻¹ *
    responseMixedSource responseCanonicalSource x)

theorem responseCanonicalSecondOrder_hermitian (x : Fin 6 → ℂ) :
    (responseCanonicalSecondOrder x).IsHermitian := by
  unfold responseCanonicalSecondOrder
  exact (Matrix.isHermitian_conjTranspose_mul_mul _ responseExcitedHamiltonian_isHermitian.inv).neg

theorem responseCanonicalSecondOrder_quadratic (x : Fin 6 → ℂ) (a : Fin 9) :
    (responseInteractionTrace (responseCanonicalSecondOrder x) a).re =
      -responseQuadratic (responseGramForms responseCanonicalGram) (responseRealCoordinates x) a := by
  rw [responseCanonicalGram,responseMixedSource_quadratic]
  simp only [responseCanonicalSecondOrder,responseInteractionTrace,Matrix.neg_apply,mul_neg,
    Finset.sum_neg_distrib,neg_div,Complex.neg_re]

private theorem response_mixedSource_gram_entry {ι : Type*} [Fintype ι]
    (B : Matrix ι (Fin 24) ℂ) (R : Matrix ι ι ℂ) (x : Fin 6 → ℂ) (u v : Fin 4) :
    ((responseMixedSource B x)ᴴ*R*responseMixedSource B x) u v =
      ∑ j : Fin 6, ∑ k : Fin 6, star (x j)*(Bᴴ*R*B) (responseGramIndex j u) (responseGramIndex k v)*x k := by
  let B₀ (j : Fin 6) : Matrix ι (Fin 4) ℂ := Matrix.of fun i v => B i (responseGramIndex j v)
  have hMix : responseMixedSource B x=∑ j : Fin 6, x j • B₀ j := by
    ext i v : 1
    simp [responseMixedSource_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,B₀]
  rw [hMix,Matrix.conjTranspose_sum,Matrix.sum_mul,Matrix.sum_mul]
  simp only [Matrix.conjTranspose_smul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have h : (B₀ j)ᴴ*R*B₀ k=(Bᴴ*R*B).submatrix (responseGramIndex j) (responseGramIndex k) := by
    ext i l : 1
    simp only [B₀,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,Matrix.submatrix_apply]
  rw [h,Matrix.submatrix_apply]
  ring

theorem responseCanonicalSecondOrder_entry (x : Fin 6 → ℂ) (u v : Fin 4) :
    responseCanonicalSecondOrder x u v = -(∑ j : Fin 6, ∑ k : Fin 6,
      star (x j)*responseCanonicalGram (responseGramIndex j u) (responseGramIndex k v)*x k) := by
  rw [responseCanonicalSecondOrder,Matrix.neg_apply,response_mixedSource_gram_entry]
  rfl

theorem responseRationalSecondOrder_exact (G : Matrix (Fin 24) (Fin 24) GaussianRat)
    (x : Fin 6 → GaussianRat) (u v : Fin 4) :
    gaussianRatComplex (responseRationalSecondOrder G x u v) = -(∑ j : Fin 6, ∑ k : Fin 6,
      star (gaussianRatComplex (x j))*(G.map gaussianRatComplex) (responseGramIndex j u) (responseGramIndex k v)*
        gaussianRatComplex (x k)) := by
  simp [responseRationalSecondOrder]

theorem responseCanonicalSecondOrder_program (x : Fin 6 → ℂ) (J : Fin 9 → ℝ)
    (h : responseQuadratic (responseGramForms responseCanonicalGram) (responseRealCoordinates x) =
      (-responseChartTargetScale) • J) (a : Fin 9) :
    responsePauliProductCoordinate (responseCanonicalSecondOrder x) (responseChartPauliPair a) =
      (responseChartTargetScale*J a : ℝ) := by
  have hRe : (responsePauliProductCoordinate (responseCanonicalSecondOrder x) (responseChartPauliPair a)).re =
      responseChartTargetScale*J a := by
    rw [responsePauliProductCoordinate_chart,responseCanonicalSecondOrder_quadratic,h]
    simp only [Pi.smul_apply,smul_eq_mul,neg_mul,neg_neg]
  exact (responsePauliProductCoordinate_real (responseCanonicalSecondOrder_hermitian x) _).symm.trans
    (congrArg Complex.ofReal hRe)

end
end QMA1D

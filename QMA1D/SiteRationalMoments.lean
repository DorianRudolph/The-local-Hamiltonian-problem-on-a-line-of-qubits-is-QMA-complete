import QMA1D.AuxRationalLadder
import QMA1D.SiteBondTable
import QMA1D.DataRationalContact
import QMA1D.ResponseRationalCoreBasis

/-! Evaluate the Part I occupation moments and Gram matrices by rational arithmetic. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def auxSiteOccupationWeightRat (t : ℚ) (k : Fin 64) : ℚ :=
  (t^2)^k.val/auxSiteProductRat k

theorem auxSiteOccupationWeightRat_exact (t : ℚ) (k : Fin 64) :
    (auxSiteOccupationWeightRat t k : ℝ)=Complex.normSq (centralAmplitude auxSiteLadder (t : ℂ) k.val) := by
  rw [auxSiteOccupationWeightRat,Rat.cast_div,Rat.cast_pow,Rat.cast_pow,auxSiteProductRat_exact,
    centralAmplitude_normSq,← Complex.ofReal_ratCast,Complex.normSq_ofReal]
  rw [pow_two]

def siteRationalOneMoment (A : Matrix (Fin 8) (Fin 8) GaussianRat) (k : ℕ) :
    Matrix (Fin 8) (Fin 8) GaussianRat :=
  let P := eagerMatrixPowerAction A (1 : Matrix (Fin 8) (Fin 8) GaussianRat) k
  Pᴴ*P

def siteRationalTwoMoment (A : Matrix (Fin 8) (Fin 8) GaussianRat) (t : ℚ) (k : Fin 64) :
    Matrix (Fin 8) (Fin 8) GaussianRat :=
  ∑ r : Fin 64, (gaussianRatScale (auxSiteOccupationWeightRat t r) 1) •
    siteRationalOneMoment A (k.val+r.val)

def siteRationalGram (p : SitePort) (A : Matrix (Fin 8) (Fin 8) GaussianRat) (t : ℚ) :
    Matrix (Fin 8) (Fin 8) GaussianRat :=
  ∑ k : Fin 64, (gaussianRatScale (auxSiteOccupationWeightRat t k) 1) •
    match p with
    | .single => siteRationalOneMoment A k.val
    | .first | .second => siteRationalTwoMoment A t k

def siteRationalScaledEffect (port : SitePort) (A : Matrix (Fin 8) (Fin 8) GaussianRat)
    (t : ℚ) (iterations : ℕ) (k : Fin 64) : Matrix (Fin 8) (Fin 8) GaussianRat :=
  let R := eagerGramInverseSqrtNewton (eagerFiniteMatrix (siteRationalGram port A t)) iterations
  let M := match port with
    | .single => siteRationalOneMoment A k.val
    | .first | .second => siteRationalTwoMoment A t k
  Rᴴ*M*R

theorem siteRationalOneMoment_exact (A : Matrix (Fin 8) (Fin 8) GaussianRat) (k : ℕ) :
    (siteRationalOneMoment A k).map gaussianRatComplex =
    ((A.map gaussianRatComplex)^k)ᴴ * (A.map gaussianRatComplex)^k := by
  simp only [siteRationalOneMoment,eagerMatrixPowerAction_exact,Matrix.mul_one,Matrix.map_mul,
    Matrix.conjTranspose_map _ gaussianRatComplex_star,Matrix.map_pow]

private theorem gaussianRat_matrix_sum {ι : Type*} [Fintype ι]
    (M : ι → Matrix (Fin 8) (Fin 8) GaussianRat) :
    (∑ i, M i).map gaussianRatComplex = ∑ i, (M i).map gaussianRatComplex := by
  ext i j : 1
  simp only [Matrix.map_apply, Matrix.sum_apply, map_sum]

theorem siteRationalTwoMoment_exact (A : Matrix (Fin 8) (Fin 8) GaussianRat) (t : ℚ) (k : Fin 64) :
    (siteRationalTwoMoment A t k).map gaussianRatComplex =
      siteTwoOccupationMoment auxSiteLadder (t : ℂ) (A.map gaussianRatComplex) k := by
  rw [siteRationalTwoMoment,gaussianRat_matrix_sum,siteTwoOccupationMoment]
  apply Finset.sum_congr rfl
  intro r _
  rw [Matrix.map_smul' _ _ _ (map_mul _),siteRationalOneMoment_exact,gaussianRatComplex_scale,map_one,mul_one,
    ← Complex.ofReal_ratCast,auxSiteOccupationWeightRat_exact]

noncomputable section

def sitePortTransferGram (p : SitePort) (A : Matrix (Fin 8) (Fin 8) ℂ) (t : ℂ) :
    Matrix (Fin 8) (Fin 8) ℂ :=
  match p with
  | .single => let V := siteTransferOne (m := 63) auxSiteLadder t A; Vᴴ*V
  | .first | .second => let V := siteTransferTwo (m := 63) auxSiteLadder t A; Vᴴ*V

private theorem siteRational_occupation_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι (Fin 8) ℂ) (label : ι → Fin 64) :
    ∑ k : Fin 64, matrixPullback T (siteOccupationProjection label k) = Tᴴ*T := by
  rw [← map_sum]
  have h : (∑ k : Fin 64, siteOccupationProjection label k)=(1 : Matrix ι ι ℂ) := by
    ext i j : 1
    by_cases h : i=j
    · subst j
      simp [siteOccupationProjection,eq_comm]
    · simp [siteOccupationProjection,h]
  rw [h,matrixPullback_eq_mul,Matrix.mul_one]

def sitePortMoment (p : SitePort) (A : Matrix (Fin 8) (Fin 8) ℂ) (t : ℂ) (k : Fin 64) :
    Matrix (Fin 8) (Fin 8) ℂ :=
  match p with
  | .single => (A^k.val)ᴴ * A^k.val
  | .first | .second => siteTwoOccupationMoment auxSiteLadder t A k

theorem sitePortTransferGram_sum (p : SitePort) (A : Matrix (Fin 8) (Fin 8) ℂ) (t : ℂ) :
    sitePortTransferGram p A t =
      ∑ k : Fin 64, (Complex.normSq (centralAmplitude auxSiteLadder t k.val) : ℂ) • sitePortMoment p A t k := by
  cases p
  · rw [sitePortTransferGram,← siteRational_occupation_sum _ Prod.fst]
    exact Finset.sum_congr rfl fun k _ => siteTransferOne_occupation auxSiteLadder t A k
  all_goals
    rw [sitePortTransferGram,← siteRational_occupation_sum _ Prod.fst]
    apply Finset.sum_congr rfl
    intro k _
    rw [siteTransferTwo_first_occupation,sitePortMoment,siteTwoOccupationMoment,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [smul_smul,← Complex.ofReal_mul,← Complex.normSq_mul]

theorem siteRationalGram_exact (p : SitePort) (A : Matrix (Fin 8) (Fin 8) GaussianRat) (t : ℚ) :
    (siteRationalGram p A t).map gaussianRatComplex=sitePortTransferGram p (A.map gaussianRatComplex) t := by
  rw [siteRationalGram,gaussianRat_matrix_sum,sitePortTransferGram_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.map_smul' _ _ _ (map_mul _),gaussianRatComplex_scale,map_one,mul_one,
    ← Complex.ofReal_ratCast,auxSiteOccupationWeightRat_exact]
  cases p <;> simp only [sitePortMoment,siteRationalOneMoment_exact,siteRationalTwoMoment_exact]

theorem siteRationalScaledEffect_exact (p : SitePort) (A : Matrix (Fin 8) (Fin 8) GaussianRat)
    (t : ℚ) (k : Fin 64) (n : ℕ) :
    let M := A.map gaussianRatComplex
    let R := gramInverseSqrtNewton (sitePortTransferGram p M t) n
    (siteRationalScaledEffect p A t n k).map gaussianRatComplex = matrixPullback R (sitePortMoment p M t k) := by
  dsimp only
  rw [siteRationalScaledEffect.eq_def,eagerGramInverseSqrtNewton_exact,eagerFiniteMatrix_eq,matrixPullback_eq_mul,Matrix.map_mul,Matrix.map_mul,
    Matrix.conjTranspose_map _ gaussianRatComplex_star,gaussianRat_matrix_newton,siteRationalGram_exact]
  cases p <;> simp only [sitePortMoment,siteRationalOneMoment_exact,siteRationalTwoMoment_exact]

end
end QMA1D

import QMA1D.SiteRationalMomentBounds
import QMA1D.GramNewtonStability
import Mathlib.Tactic.NoncommRing

/-! Precision of the rational normalized occupation effects used in Part I. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

noncomputable section

def siteExactScaledEffect (port : SitePort) (A : Matrix (Fin 8) (Fin 8) ℂ) (t : ℂ) (k : Fin 64) :
    Matrix (Fin 8) (Fin 8) ℂ :=
  matrixPullback (CFC.sqrt (sitePortTransferGram port A t))⁻¹ (sitePortMoment port A t k)

theorem sitePortTransferGram_psd (port : SitePort) (A : Matrix (Fin 8) (Fin 8) ℂ) (t : ℂ) :
    (sitePortTransferGram port A t).PosSemidef := by
  cases port <;> exact Matrix.posSemidef_conjTranspose_mul_self _

attribute [local irreducible] sitePortTransferGram sitePortMoment dataRationalContact contactA

private theorem pullback_difference_bound (R S A B : Matrix (Fin 8) (Fin 8) ℂ)
    (hR : ‖R‖≤2) (hS : ‖S‖≤3) :
    ‖matrixPullback R A-matrixPullback S B‖ ≤ 4*‖A-B‖+5*‖B‖*‖R-S‖ := by
  simp only [matrixPullback_eq_mul]
  have hE : Rᴴ*A*R-Sᴴ*B*S =
      (Rᴴ*(A-B)*R + (R-S)ᴴ*B*R) + Sᴴ*B*(R-S) := by
    rw [Matrix.conjTranspose_sub]
    noncomm_ring
  rw [hE]
  have normTriple (X Y Z : Matrix (Fin 8) (Fin 8) ℂ) :
      ‖X*Y*Z‖≤‖X‖*‖Y‖*‖Z‖ :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (normTriple _ _ _) (normTriple _ _ _))) (normTriple _ _ _)).trans ?_)
  simp only [Matrix.l2_opNorm_conjTranspose]
  calc
    _ ≤ (2*‖A-B‖*2+‖R-S‖*‖B‖*2)+3*‖B‖*‖R-S‖ := by gcongr
    _ = _ := by ring

private theorem inverseSqrt_norm_le_three (G : Matrix (Fin 8) (Fin 8) ℂ)
    (hG : G.PosSemidef) (hNear : ‖G-1‖≤(1/2 : ℝ)) : ‖(CFC.sqrt G)⁻¹‖≤3 := by
  let T := gramInverseSqrtNewton G (((0:ℕ)+1).log2+1)
  have hApprox : ‖T-(CFC.sqrt G)⁻¹‖≤1 := by
    simpa only [pow_zero] using gramInverseSqrtNewton_error G hG hNear 0
  have hT : ‖T‖≤2 := gramInverseSqrtNewton_norm_le_two G hG hNear _
  let S := (CFC.sqrt G)⁻¹
  have hTri := norm_sub_le T (T-S)
  rw [sub_sub_cancel] at hTri
  exact hTri.trans (by linarith only [hApprox,hT])

/-- Fixed rational normalization can achieve any prescribed precision in the transfer moments. -/
theorem siteRationalScaledEffect_error (port : SitePort) (t : ℚ) (k : Fin 64) (p q : ℕ)
    (ht : Complex.normSq (t : ℂ)≤1) {M : ℝ} (hM : 1≤M)
    (hA : ‖contactA‖≤M) (hR : ‖(dataRationalContact q).map gaussianRatComplex‖≤M)
    (hNear : ‖sitePortTransferGram port contactA t-1‖≤(1/2 : ℝ))
    (hApproxNear : ‖sitePortTransferGram port ((dataRationalContact q).map gaussianRatComplex) t-1‖≤(1/2 : ℝ)) :
    let n := (p+1).log2+1
    let ε := 192*(1/(2 : ℝ)^q)
    let K := (1+siteAuxWeightSum)*M^252
    ‖(siteRationalScaledEffect port (dataRationalContact q) t n k).map gaussianRatComplex -
      siteExactScaledEffect port contactA t k‖ ≤
      4*(K*252*ε)+5*K*((1/2 : ℝ)^p+4*16^n*(siteAuxWeightSum*(K*252*ε))) := by
  let R := (dataRationalContact q).map gaussianRatComplex
  let G := sitePortTransferGram port contactA t
  let G' := sitePortTransferGram port R t
  let n := (p+1).log2+1
  let ε := 192*(1/(2 : ℝ)^q)
  let K := (1+siteAuxWeightSum)*M^252
  let S := (CFC.sqrt G)⁻¹
  let S' := gramInverseSqrtNewton G' n
  let A := sitePortMoment port R t k
  let B := sitePortMoment port contactA t k
  have hε : ‖R-contactA‖≤ε := dataRationalContact_error q
  have hG := sitePortTransferGram_psd port contactA t
  have hG' := sitePortTransferGram_psd port R t
  have hGN : ‖G'-G‖ ≤ siteAuxWeightSum*(K*252*ε) := by
    refine (sitePortTransferGram_difference port R contactA hM hR hA t ht).trans ?_
    have hW : 0 ≤ siteAuxWeightSum := siteAuxWeightSum_nonneg
    have hP : 0 ≤ (1+siteAuxWeightSum)*M^252 := by positivity
    calc
      _ = siteAuxWeightSum*(K*252*‖R-contactA‖) := by unfold K; ring
      _ ≤ _ := by gcongr
  have hAB : ‖A-B‖≤K*252*ε := by
    refine (sitePortMoment_difference port R contactA hM hR hA t ht k).trans ?_
    have hW : 0 ≤ siteAuxWeightSum := siteAuxWeightSum_nonneg
    calc
      _ = K*252*‖R-contactA‖ := by unfold K; ring
      _ ≤ _ := by gcongr
  have hSN : ‖S‖≤3 := inverseSqrt_norm_le_three G hG hNear
  have hDiff : ‖S'-S‖ ≤ (1/2 : ℝ)^p+4*16^n*(siteAuxWeightSum*(K*252*ε)) := by
    change ‖gramInverseSqrtNewton G' n - S‖≤_
    let T := gramInverseSqrtNewton G n
    rw [show gramInverseSqrtNewton G' n - S = (gramInverseSqrtNewton G' n - T)+(T-S) by abel]
    have h1 := gramInverseSqrtNewton_input_error G' G hG' hG hApproxNear hNear n
    have h2 := gramInverseSqrtNewton_error G hG hNear p
    have hsc : 0 ≤ 4*(16:ℝ)^n := by positivity
    exact (norm_add_le _ _).trans
      ((add_le_add (h1.trans (mul_le_mul_of_nonneg_left hGN hsc)) h2).trans_eq (add_comm _ _))
  dsimp only
  rw [siteRationalScaledEffect_exact,siteExactScaledEffect]
  change ‖matrixPullback S' A-matrixPullback S B‖≤_
  have hS' := gramInverseSqrtNewton_norm_le_two G' hG' hApproxNear n
  have hB := sitePortMoment_norm port contactA hM hA t ht k
  have hK : 0 ≤ K := (norm_nonneg B).trans hB
  exact (pullback_difference_bound S' S A B hS' hSN).trans
    (add_le_add (mul_le_mul_of_nonneg_left hAB (by norm_num))
      (mul_le_mul (mul_le_mul_of_nonneg_left hB (by norm_num)) hDiff (norm_nonneg _)
        (mul_nonneg (by norm_num) hK)))

end
end QMA1D

import QMA1D.SiteRationalBondSolve

/-! One precision schedule works for all sites, ports and sufficiently small dyadic drives. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def siteContactPrecision (p d : ℕ) : ℕ := p+4*((p+1).log2+1)+d

noncomputable section

attribute [local irreducible] sitePortTransferGram dataRationalContact contactA
  siteGramOneFactor siteGramTwoFactor siteAuxWeightSum siteRationalMoments auxSiteLadder

private theorem real_gram_radius (u v : ℝ) :
    ∃ r : ℝ, 0<r ∧ r≤1 ∧ ∀ t : ℂ, ‖t‖≤r →
      Complex.normSq t≤1 ∧ u*Complex.normSq t≤1/4 ∧ v*Complex.normSq t≤1/4 := by
  let C := 1+|u|+|v|
  let r := 1/(4*C)
  have hC : 1≤C := by dsimp only [C]; linarith only [abs_nonneg u,abs_nonneg v]
  have hr : 0<r := div_pos zero_lt_one (by linarith only [hC])
  have hr1 : r≤1 := div_le_one_of_le₀ (by linarith only [hC]) (by linarith only [hC])
  refine ⟨r,hr,hr1,fun t h => ?_⟩
  have ht : Complex.normSq t≤r := by
    rw [← Complex.sq_norm,pow_two]
    exact (mul_le_of_le_one_left (norm_nonneg t) (h.trans hr1)).trans h
  have hB : C*Complex.normSq t≤1/4 := by
    refine (mul_le_mul_of_nonneg_left ht (zero_le_one.trans hC)).trans_eq ?_
    dsimp only [r]
    field_simp
  have hu : u≤C := (le_abs_self u).trans (by dsimp only [C]; linarith only [abs_nonneg v])
  have hv : v≤C := (le_abs_self v).trans (by dsimp only [C]; linarith only [abs_nonneg u])
  exact ⟨ht.trans hr1, (mul_le_mul_of_nonneg_right hu (Complex.normSq_nonneg _)).trans hB,
    (mul_le_mul_of_nonneg_right hv (Complex.normSq_nonneg _)).trans hB⟩

theorem sitePortGram_uniform_near :
    ∃ t₀ : ℝ, 0<t₀ ∧ t₀≤1 ∧ ∀ (port : SitePort) (t : ℂ), ‖t‖≤t₀ →
      ‖sitePortTransferGram port contactA t-1‖≤(1/4 : ℝ) := by
  obtain ⟨r,hr,hr1,h⟩ := real_gram_radius (siteGramOneFactor 63 auxSiteLadder contactA)
    (siteGramTwoFactor 63 auxSiteLadder contactA)
  refine ⟨r,hr,hr1,fun port t ht => ?_⟩
  obtain ⟨ht1,hu,hv⟩ := h t ht
  cases port
  · unfold sitePortTransferGram
    exact (siteTransferOne_gram_sub_norm_le (m := 63) auxSiteLadder t contactA ht1).trans hu
  all_goals
    unfold sitePortTransferGram
    exact (siteTransferTwo_gram_sub_norm_le (m := 63) auxSiteLadder t contactA ht1).trans hv

private theorem siteMomentError_combine (K W F ε e : ℝ) (hK : 0≤K) (hW : 0≤W)
    (he : 0≤e) (hε : ε≤192*e) (hF : F*ε≤192*e) :
    4*(K*252*ε)+5*K*(e+4*F*(W*(K*252*ε))) ≤
      (1+4*(K*252*192)+5*K*(1+4*(W*(K*252))*192))*e := by
  have h₁ := mul_le_mul_of_nonneg_left hε
    (mul_nonneg (by norm_num : (0 : ℝ)≤4) (mul_nonneg hK (by norm_num : (0 : ℝ)≤252)))
  have h₂ := mul_le_mul_of_nonneg_left hF
    (mul_nonneg (by norm_num : (0 : ℝ)≤4) (mul_nonneg hW (mul_nonneg hK (by norm_num : (0 : ℝ)≤252))))
  have h₃ := mul_le_mul_of_nonneg_left (add_le_add_left h₂ e) (mul_nonneg (by norm_num : (0 : ℝ)≤5) hK)
  nlinarith only [h₁,h₃,he]

private theorem siteContactPrecision_radix (p d : ℕ) :
    1/(2 : ℝ)^siteContactPrecision p d =
      (1/2 : ℝ)^p*((16:ℝ)^((p+1).log2+1))⁻¹*(1/2 : ℝ)^d := by
  unfold siteContactPrecision
  rw [← _root_.one_div_pow,pow_add,pow_add,pow_mul,show (1/2:ℝ)^4=(16:ℝ)⁻¹ by norm_num,inv_pow]

private theorem site_contact_error_schedule {G : ℝ} (hG : 0≤G) :
    ∃ d : ℕ, ∀ p : ℕ,
      let q := siteContactPrecision p d
      let n := (p+1).log2+1
      let ε := 192*(1/(2 : ℝ)^q)
      0≤ε ∧ ε≤192 ∧ G*ε≤1/4 ∧ ε≤192*(1/2 : ℝ)^p ∧ (16 : ℝ)^n*ε≤192*(1/2 : ℝ)^p := by
  obtain ⟨d,hd⟩ := exists_pow_lt_of_lt_one
    (div_pos zero_lt_one (by linarith only [hG]) : 0 < 1/(768*(1+G))) (by norm_num : (1/2 : ℝ)<1)
  have hd' : G*(192*(1/2 : ℝ)^d)≤1/4 := by
    have hG' : 0<768*(1+G) := by linarith only [hG]
    have hh := (lt_div_iff₀ hG').mp hd
    have hdN : 0≤(1/2 : ℝ)^d := by positivity
    have hr : 768*G*(1/2 : ℝ)^d ≤ 768*(1+G)*(1/2 : ℝ)^d :=
      mul_le_mul_of_nonneg_right (by linarith only [hG]) hdN
    linarith only [hh,hr]
  refine ⟨d,fun p => ?_⟩
  let n := (p+1).log2+1
  let q := siteContactPrecision p d
  let ε := 192*(1/(2 : ℝ)^q)
  have hε : 0≤ε := by dsimp only [ε]; positivity
  have hε₁ : ε≤192 := by
    have hp : (1:ℝ)≤2^q := one_le_pow₀ (by norm_num)
    have hInv : 1/(2:ℝ)^q≤1 := div_le_one_of_le₀ hp (by positivity)
    exact (mul_le_mul_of_nonneg_left hInv (by norm_num)).trans_eq (mul_one _)
  have hDyadic : ε=192*((1/2 : ℝ)^p*((16:ℝ)^n)⁻¹*(1/2 : ℝ)^d) :=
    congrArg (fun z : ℝ => 192*z) (siteContactPrecision_radix p d)
  have hP : (1/2 : ℝ)^p≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hD : (1/2 : ℝ)^d≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hN : ((16:ℝ)^n)⁻¹≤1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hεD : ε≤192*(1/2 : ℝ)^d := by
    rw [hDyadic]
    calc
      _ ≤ 192*(1*1*(1/2 : ℝ)^d) := by gcongr
      _ = _ := by ring
  have hεP : ε≤192*(1/2 : ℝ)^p := by
    rw [hDyadic]
    calc
      _ ≤ 192*((1/2 : ℝ)^p*1*1) := by gcongr
      _ = _ := by ring
  have hOnce : (16:ℝ)^n*ε ≤ 192*(1/2 : ℝ)^p := by
    rw [hDyadic]
    have hCancel (a b c : ℝ) (hc : c≠0) : c*(192*(a*c⁻¹*b)) = 192*(a*b) := by
      calc
        _ = 192*(a*b)*(c*c⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hc,mul_one]
    calc
      _ = 192*((1/2 : ℝ)^p*(1/2 : ℝ)^d) := hCancel _ _ _ (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hD) (by norm_num)
  exact ⟨hε,hε₁,(mul_le_mul_of_nonneg_left hεD hG).trans hd',hεP,hOnce⟩

theorem siteRationalMoment_uniform_error :
    ∃ (C t₀ : ℝ) (d : ℕ), 0<C ∧ 0<t₀ ∧ t₀≤1 ∧
      ∀ (port : SitePort) (t : ℚ) (ht : ‖(t : ℂ)‖≤t₀) (p : ℕ) (k : Fin 64),
        ‖(siteRationalMoments port t p (siteContactPrecision p d) k).map gaussianRatComplex -
          port.scaledEffect (t : ℂ) k‖≤C*(1/2 : ℝ)^p := by
  obtain ⟨t₀,ht₀,ht₁,hGram⟩ := sitePortGram_uniform_near
  let M := 193+‖contactA‖
  let W := siteAuxWeightSum
  let K := (1+W)*M^252
  let G := W*(K*252)
  have hM : 1≤M := le_add_of_le_of_nonneg (by norm_num) (norm_nonneg contactA)
  have hW : 0≤W := siteAuxWeightSum_nonneg
  have hK : 0≤K := mul_nonneg (add_nonneg zero_le_one hW) (pow_nonneg (zero_le_one.trans hM) _)
  have hG : 0≤G := mul_nonneg hW (mul_nonneg hK (by norm_num))
  obtain ⟨d,hPrecision⟩ := site_contact_error_schedule hG
  let C : ℝ := 1+4*(K*252*192)+5*K*(1+4*G*192)
  have hC : 0<C := by
    have h₁ : 0≤4*(K*252*192) :=
      mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hK (by norm_num)) (by norm_num))
    have hg : 0≤4*G*192 := mul_nonneg (mul_nonneg (by norm_num) hG) (by norm_num)
    have h₂ : 0≤5*K*(1+4*G*192) := mul_nonneg (mul_nonneg (by norm_num) hK) (add_nonneg zero_le_one hg)
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one h₁) h₂
  refine ⟨C,t₀,d,hC,ht₀,ht₁,?_⟩
  intro port t ht p k
  let n := (p+1).log2+1
  let q := siteContactPrecision p d
  let ε := 192*(1/(2 : ℝ)^q)
  let A := (dataRationalContact q).map gaussianRatComplex
  have htN : Complex.normSq (t : ℂ)≤1 := by
    rw [← Complex.sq_norm]
    exact pow_le_one₀ (norm_nonneg _) (ht.trans ht₁)
  have hε : ‖A-contactA‖≤ε := dataRationalContact_error q
  obtain ⟨_,hε₁,hεG,hεP,hOnce⟩ := hPrecision p
  have hεBound : ε≤192 := hε₁
  have hεContact : ‖A-contactA‖≤193 := hε.trans (hεBound.trans (by norm_num))
  have hContact : ‖contactA‖≤M := le_add_of_nonneg_left (by norm_num)
  have hA : ‖A‖≤M := by
    calc
      _ ≤ ‖A-contactA‖+‖contactA‖ := by
        have hSum := norm_add_le (A-contactA) contactA
        rwa [sub_add_cancel] at hSum
      _ ≤ _ := add_le_add hεContact (le_refl ‖contactA‖)
  have hG0 := hGram port (t : ℂ) ht
  have hG1 : ‖sitePortTransferGram port A t-1‖≤(1/2 : ℝ) := by
    have hDiff := sitePortTransferGram_difference port A contactA hM hA hContact t htN
    have hD' : ‖sitePortTransferGram port A t-sitePortTransferGram port contactA t‖≤G*ε := by
      refine hDiff.trans ?_
      change W*((1+W)*(252*M^252*‖A-contactA‖))≤_
      calc
        _ = G*‖A-contactA‖ := by dsimp only [G,K]; ac_rfl
        _ ≤ _ := mul_le_mul_of_nonneg_left hε hG
    rw [show sitePortTransferGram port A t-1 =
      (sitePortTransferGram port A t-sitePortTransferGram port contactA t)+
        (sitePortTransferGram port contactA t-1) by abel]
    exact (norm_add_le _ _).trans ((add_le_add (hD'.trans
      hεG) hG0).trans_eq (by norm_num))
  have h0 : ‖sitePortTransferGram port contactA t-1‖≤(1/2 : ℝ) := hG0.trans (by norm_num)
  have h := siteRationalScaledEffect_error port t k p q htN hM hContact hA h0 hG1
  change _ ≤ 4*(K*252*ε)+5*K*((1/2 : ℝ)^p+4*16^n*(W*(K*252*ε))) at h
  have hCompare :
      4*(K*252*ε)+5*K*((1/2 : ℝ)^p+4*16^n*(W*(K*252*ε)))≤C*(1/2 : ℝ)^p :=
    siteMomentError_combine K W ((16 : ℝ)^n) ε ((1/2 : ℝ)^p) hK hW
      (pow_nonneg (by norm_num) _) hεP hOnce
  rw [← siteExactScaledEffect_is_port,siteRationalMoments]
  exact h.trans hCompare

end
end QMA1D

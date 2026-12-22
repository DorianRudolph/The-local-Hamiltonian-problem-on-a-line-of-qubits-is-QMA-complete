import QMA1D.SiteUniformTablePrecision

/-! Rational occupation coefficients approximate the exact real lookup table with a uniform schedule. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def siteScheduledLookup (portL portR : SitePort) (t s μ : ℚ) (stride extra contact p : ℕ)
    (H : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) GaussianRat) : Fin 64 × Fin 64 → ℚ :=
  siteRationalBondTable portL portR t s μ (p+extra) (siteContactPrecision (p+extra) contact) (stride*p) H

noncomputable section

private theorem matrix_product_entry_error {n : ℕ} (X Y A B T : Matrix (Fin n) (Fin n) ℂ)
    {D e : ℝ} (hD : 0≤D) (he : 0≤e)
    (hX : ∀ i j, ‖X i j‖≤D) (hB : ∀ i j, ‖B i j‖≤D) (hT : ∀ i j, ‖T i j‖≤1)
    (hL : ∀ i j, ‖X i j-A i j‖≤e) (hR : ∀ i j, ‖Y i j-B i j‖≤e) (i j : Fin n) :
    ‖(X*T*Yᵀ) i j-(A*T*Bᵀ) i j‖≤(n : ℝ)^2*(2*D*e) := by
  have hTerm (k l : Fin n) :
      ‖X i l*T l k*Y j k-A i l*T l k*B j k‖≤2*D*e := by
    rw [show X i l*T l k*Y j k-A i l*T l k*B j k=
      X i l*T l k*(Y j k-B j k)+(X i l-A i l)*T l k*B j k by ring]
    refine (norm_add_le ..).trans ?_
    simp only [norm_mul]
    have h₁ : ‖X i l‖*‖T l k‖*‖Y j k-B j k‖≤D*1*e := by gcongr; exact hX ..; exact hT ..; exact hR ..
    have h₂ : ‖X i l-A i l‖*‖T l k‖*‖B j k‖≤e*1*D := by gcongr; exact hL ..; exact hT ..; exact hB ..
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, ∑ _ : Fin n, 2*D*e := Finset.sum_le_sum fun k _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => hTerm k l)
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem lookupSolution_scaledEntry {p q : SitePort} {t s : ℂ}
    {K : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ} {g : Fin 64 × Fin 64 → ℝ}
    (ht : t≠0) (hs : s≠0) (hP : IsUnit (siteExactMomentBasis p t)) (hQ : IsUnit (siteExactMomentBasis q s))
    (hK : matrixPullback (p.encoding t ⊗ₖ q.encoding s) (siteBondLookup p q g)=K) :
    let A := siteExactMomentBasis p t
    let B := siteExactMomentBasis q s
    ∀ i j, (A⁻¹*siteBondEntryReshape K*(B⁻¹)ᵀ) i j *
      (SitePort.scale t i : ℂ)*(SitePort.scale s j : ℂ)=(g (i,j) : ℂ) := by
  intro A B i j
  have htS (k : Fin 64) : (SitePort.scale t k : ℂ)≠0 := by
    apply Complex.ofReal_ne_zero.mpr
    unfold SitePort.scale
    refine div_ne_zero (Finset.prod_ne_zero_iff.mpr (fun l hl => ?_)) (pow_ne_zero _ ((Complex.normSq_pos.mpr ht).ne'))
    exact (Complex.normSq_pos.mpr (auxSiteLadder_ne_zero ((Finset.mem_range.mp hl).trans_le (Nat.le_of_lt_succ k.isLt)))).ne'
  have hsS (k : Fin 64) : (SitePort.scale s k : ℂ)≠0 := by
    apply Complex.ofReal_ne_zero.mpr
    unfold SitePort.scale
    refine div_ne_zero (Finset.prod_ne_zero_iff.mpr (fun l hl => ?_)) (pow_ne_zero _ ((Complex.normSq_pos.mpr hs).ne'))
    exact (Complex.normSq_pos.mpr (auxSiteLadder_ne_zero ((Finset.mem_range.mp hl).trans_le (Nat.le_of_lt_succ k.isLt)))).ne'
  let U : Matrix (Fin 64) (Fin 64) ℂ := Matrix.of fun k l =>
    (g (k,l) : ℂ)/(SitePort.scale t k : ℂ)/(SitePort.scale s l : ℂ)
  have hSum : K=∑ k : Fin 64, ∑ l : Fin 64,
      U k l • (p.scaledEffect t k ⊗ₖ q.scaledEffect s l) := by
    rw [← hK,siteBondLookup_compression,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [p.scaledEffect_eq t k ht,q.scaledEffect_eq s l hs,
      Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,smul_smul]
    have hh : U k l*((SitePort.scale t k : ℂ)*(SitePort.scale s l : ℂ))=(g (k,l) : ℂ) := by
      dsimp only [U,Matrix.of_apply]
      field_simp [htS k,hsS l]
    rw [mul_assoc,hh]
  have hR : siteBondEntryReshape K=A*U*Bᵀ := by
    rw [hSum,siteBondEntryReshape_mul]
    rfl
  have hAinv : A⁻¹*A=1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hP)
  have hBinv : B⁻¹*B=1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ)
  have hBT : Bᵀ*(B⁻¹)ᵀ=1 := by rw [← Matrix.transpose_mul,hBinv,Matrix.transpose_one]
  rw [hR,show A⁻¹*(A*U*Bᵀ)*(B⁻¹)ᵀ=(A⁻¹*A)*U*(Bᵀ*(B⁻¹)ᵀ) by noncomm_ring,hAinv,hBT,
    Matrix.one_mul,Matrix.mul_one]
  change (g (i,j) : ℂ)/(SitePort.scale t i : ℂ)/(SitePort.scale s j : ℂ)*
    (SitePort.scale t i : ℂ)*(SitePort.scale s j : ℂ)=_
  field_simp [htS i,hsS j]

attribute [local irreducible] siteRationalMoments siteExactMomentBasis Matrix.inv finiteLeastSquaresInverse

/-- The extra work to resolve the lookup is logarithmic in the desired accuracy after
accounting for the two known occupation-scale factors. -/
theorem siteScheduledLookup_error :
    ∃ (C r : ℝ) (μ : ℚ) (stride extra contact : ℕ),
      0<C ∧ 0<r ∧ r≤1 ∧ 0<μ ∧ 0<stride ∧
      ∀ (portL portR : SitePort) (t s : ℚ), 0<t → 0<s → (t : ℝ)≤r → (s : ℝ)≤r →
        ∀ (H : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) GaussianRat),
          let K := H.map gaussianRatComplex
          K.IsHermitian → opNorm K≤1 →
          ∃ g : Fin 64 × Fin 64 → ℝ,
            matrixPullback (portL.encoding (t : ℂ) ⊗ₖ portR.encoding (s : ℂ)) (siteBondLookup portL portR g)=K ∧
            (∀ a, |g a|≤C*opNorm K/((t : ℝ)^(2*a.1.val)*(s : ℝ)^(2*a.2.val))) ∧
            ∀ p : ℕ, ∀ a : Fin 64 × Fin 64,
              |(siteScheduledLookup portL portR t s μ stride extra contact p H a : ℝ)-g a|≤
                C*(1/2 : ℝ)^p*SitePort.scale (t : ℂ) a.1*SitePort.scale (s : ℂ) a.2 := by
  obtain ⟨C₀,r₀,μ,stride,extra,contact,hC₀,hr₀,hr₁,hμ,hStride,hError⟩ := siteRationalBasisInverse_uniform_error
  obtain ⟨D,r₁,hD,hr₁',_,hInv⟩ := siteExactMomentBasis_inverse_uniform
  obtain ⟨C₁,r₂,hC₁,hr₂,_,hTables⟩ := auxSite_bond_table
  let r := min r₀ (min r₁ r₂)
  let M := D+C₀
  let C := C₁+8192*M*C₀
  have hM : 0≤M := by dsimp only [M]; positivity
  have hC : 0<C := by dsimp only [C]; positivity
  refine ⟨C,r,μ,stride,extra,contact,hC,lt_min hr₀ (lt_min hr₁' hr₂),(min_le_left _ _).trans hr₁,hμ,hStride,?_⟩
  intro portL portR t s ht hs htR hsR H K hK hKN
  have ht' : 0<(t : ℝ) := Rat.cast_pos.mpr ht
  have hs' : 0<(s : ℝ) := Rat.cast_pos.mpr hs
  have htN : ‖(t : ℂ)‖=(t : ℝ) := by rw [← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_of_nonneg ht'.le]
  have hsN : ‖(s : ℂ)‖=(s : ℝ) := by rw [← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_of_nonneg hs'.le]
  obtain ⟨g,hg,hgN⟩ := hTables portL portR (t : ℝ) (s : ℝ) ht'
    (htR.trans ((min_le_right _ _).trans (min_le_right _ _))) hs'
    (hsR.trans ((min_le_right _ _).trans (min_le_right _ _))) K hK
  refine ⟨g,hg,fun a => (hgN a).trans ?_,?_⟩
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [mul_nonneg (by positivity : 0≤8192*M) hC₀.le])
      (operatorNorm_nonneg K)
  intro p a
  let A := (siteExactMomentBasis portL (t : ℂ))⁻¹
  let B := (siteExactMomentBasis portR (s : ℂ))⁻¹
  let F (port : SitePort) (v : ℚ) := finiteLeastSquaresInverse
    (siteMomentBasisMatrix (siteRationalMoments port v (p+extra) (siteContactPrecision (p+extra) contact))) μ (stride*p)
  let X := (F portL t).map gaussianRatComplex
  let Y := (F portR s).map gaussianRatComplex
  let T := siteBondEntryReshape K
  let e := C₀*(1/2 : ℝ)^p
  have he : 0≤e := by dsimp only [e]; positivity
  have he' : e≤C₀ := mul_le_of_le_one_right hC₀.le (pow_le_one₀ (by norm_num) (by norm_num))
  obtain ⟨hPA,hDA⟩ := hInv portL (t : ℂ) (by rw [htN]; exact htR.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨hQB,hDB⟩ := hInv portR (s : ℂ) (by rw [hsN]; exact hsR.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hL : ‖X-A‖≤e := hError portL t (by rw [htN]; exact htR.trans (min_le_left _ _)) p
  have hR : ‖Y-B‖≤e := hError portR s (by rw [hsN]; exact hsR.trans (min_le_left _ _)) p
  have hEntry (P : Matrix (Fin 64) (Fin 64) ℂ) (i j : Fin 64) : ‖P i j‖≤‖P‖ :=
    (matrix_entry_norm_le_operatorNorm P i j).trans_eq (operatorNorm_eq_l2 P)
  have hX : ‖X‖≤M := by
    have h := norm_add_le (X-A) A
    rw [sub_add_cancel] at h
    exact h.trans ((add_le_add (hL.trans he') hDA).trans_eq (add_comm _ _))
  have hTB (i j : Fin 64) : ‖T i j‖≤1 := (matrix_entry_norm_le_operatorNorm K _ _).trans hKN
  have hDiff := matrix_product_entry_error X Y A B T hM he
    (fun i j => (hEntry X i j).trans hX) (fun i j => (hEntry B i j).trans (hDB.trans (by dsimp only [M]; linarith)))
    hTB (fun i j => (hEntry (X-A) i j).trans hL) (fun i j => (hEntry (Y-B) i j).trans hR) a.1 a.2
  have hExact := lookupSolution_scaledEntry (p := portL) (q := portR) (t := (t : ℂ)) (s := (s : ℂ))
    (by exact_mod_cast ht.ne') (by exact_mod_cast hs.ne') hPA hQB hg a.1 a.2
  have hExactR := congrArg Complex.re hExact
  change (((A*T*Bᵀ) a.1 a.2)*(SitePort.scale (t : ℂ) a.1 : ℂ)*
    (SitePort.scale (s : ℂ) a.2 : ℂ)).re=(g a : ℂ).re at hExactR
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at hExactR
  have hCast : (siteScheduledLookup portL portR t s μ stride extra contact p H a : ℝ)=
      ((X*T*Yᵀ) a.1 a.2).re*SitePort.scale (t : ℂ) a.1*SitePort.scale (s : ℂ) a.2 := by
    unfold siteScheduledLookup siteRationalBondTable siteRationalScaledTable
    rw [Rat.cast_mul,Rat.cast_mul,siteRationalBondScale_exact t a.1 ht.ne',siteRationalBondScale_exact s a.2 hs.ne']
    rw [← gaussianRatComplex_re]
    have hMap : (siteBondEntryReshape H).map gaussianRatComplex=T := by ext i j : 1; rfl
    have hh := congrArg (fun U : Matrix (Fin 64) (Fin 64) ℂ => U a.1 a.2)
      (show (F portL t*siteBondEntryReshape H*(F portR s)ᵀ).map gaussianRatComplex=X*T*Yᵀ by
        rw [Matrix.map_mul,Matrix.map_mul,Matrix.transpose_map,hMap])
    rw [Matrix.map_apply] at hh
    rw [hh]
  have hRe := (Complex.abs_re_le_norm ((X*T*Yᵀ) a.1 a.2-(A*T*Bᵀ) a.1 a.2)).trans hDiff
  rw [Complex.sub_re] at hRe
  rw [hCast,← hExactR,← mul_sub_right_distrib,← mul_sub_right_distrib,abs_mul,abs_mul,
    abs_of_nonneg (SitePort.scale_nonneg (t : ℂ) a.1),abs_of_nonneg (SitePort.scale_nonneg (s : ℂ) a.2)]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hRe.trans ?_)
    (SitePort.scale_nonneg (t : ℂ) a.1)) (SitePort.scale_nonneg (s : ℂ) a.2)
  change (64 : ℝ)^2*(2*M*(C₀*(1/2 : ℝ)^p))≤C*(1/2 : ℝ)^p
  unfold C
  nlinarith only [mul_nonneg hC₁.le (pow_nonneg (by norm_num : (0 : ℝ)≤1/2) p)]

end
end QMA1D

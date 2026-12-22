import QMA1D.SiteMomentBasisInverse
import QMA1D.LeastSquaresContraction

/-! Stable rational inverses for the occupation bases in the Part I lookup tables. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator Ring

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

noncomputable section

private theorem siteMomentBasisMatrix_norm {F : Fin 64 → Matrix (Fin 8) (Fin 8) ℂ}
    {B : ℝ} (hB : 0≤B) (hF : ∀ i, ‖F i‖≤B) :
    ‖siteMomentBasisMatrix F‖≤4096*B := by
  rw [← operatorNorm_eq_l2]
  have hEntry (i j : Fin 64) : ‖siteMomentBasisMatrix F i j‖≤B :=
    ((matrix_entry_norm_le_operatorNorm (F j) (siteMatrixEntryIndex.symm i).1
      (siteMatrixEntryIndex.symm i).2).trans_eq (operatorNorm_eq_l2 _)).trans (hF j)
  exact (operatorNorm_le_card_mul_entry_bound _ hEntry).trans_eq (by norm_num)

theorem siteExactMomentBasis_norm_uniform :
    ∃ B t₀ : ℝ, 0<B ∧ 0<t₀ ∧ t₀≤1 ∧ ∀ (port : SitePort) (t : ℂ), ‖t‖≤t₀ →
      ‖siteExactMomentBasis port t‖≤B := by
  obtain ⟨C,t₀,hC,ht₀,ht₁,h⟩ := auxSite_scaled_basis_norm_bounds
  refine ⟨4096*C,t₀,by positivity,ht₀,ht₁,fun port t ht => ?_⟩
  apply siteMomentBasisMatrix_norm hC.le
  intro j
  let u : Fin 64 → ℂ := Pi.single j (1 : ℂ)
  have hu : ‖u‖≤1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => by
    by_cases h : i=j <;> simp [u,Pi.single_apply,h])
  have hAt : ‖∑ k : Fin 64, u k • port.scaledEffect t k‖≤C*‖u‖ := by
    rw [← operatorNorm_eq_l2]
    cases port
    · exact (h t ht u).1.1
    all_goals exact (h t ht u).2.1
  have hPk : (∑ k : Fin 64, u k • port.scaledEffect t k)=port.scaledEffect t j := by
    rw [Finset.sum_eq_single j]
    · simp [u]
    · intro k _ hne
      simp [u,Pi.single_apply,hne]
    · simp
  rw [hPk] at hAt
  exact hAt.trans ((mul_le_mul_of_nonneg_left hu hC.le).trans_eq (mul_one _))

theorem siteMomentBasis_map_error (F : Fin 64 → Matrix (Fin 8) (Fin 8) GaussianRat)
    (G : Fin 64 → Matrix (Fin 8) (Fin 8) ℂ) {ε : ℝ} (hε : 0≤ε)
    (h : ∀ j, ‖(F j).map gaussianRatComplex-G j‖≤ε) :
    ‖(siteMomentBasisMatrix F).map gaussianRatComplex-siteMomentBasisMatrix G‖≤4096*ε := by
  have hM : (siteMomentBasisMatrix F).map gaussianRatComplex-siteMomentBasisMatrix G =
      siteMomentBasisMatrix (fun j => (F j).map gaussianRatComplex-G j) := by
    ext i j : 1
    rfl
  rw [hM]
  exact siteMomentBasisMatrix_norm hε h

attribute [local irreducible] Matrix.inv Ring.inverse

private theorem norm_inverse_perturbation_sum {R : Type*} [NormedAddCommGroup R]
    (W X Y : R) {B C e : ℝ} (hW : ‖W-X‖≤B) (hXY : ‖Y-X‖≤C*e) (he : 0≤e)
    {D : ℝ} (hC : C≤D) : ‖W-Y‖≤B+D*e := by
  calc
    _ = ‖(W-X)+(X-Y)‖ := congrArg norm (by abel)
    _ ≤ ‖W-X‖+‖X-Y‖ := norm_add_le _ _
    _ = ‖W-X‖+‖Y-X‖ := by rw [norm_sub_rev X Y]
    _ ≤ _ := add_le_add hW (hXY.trans (mul_le_mul_of_nonneg_right hC he))

set_option maxHeartbeats 3500000 in
theorem finiteLeastSquaresInverse_nearby_uniform {n : ℕ} [NeZero n] {D B : ℝ} (hD : 0<D) (hB : 0<B) :
    ∃ μ : ℚ, ∃ stride : ℕ, 0<μ ∧ 0<stride ∧ ∀ (A : Matrix (Fin n) (Fin n) ℂ)
      (R : Matrix (Fin n) (Fin n) GaussianRat) (p : ℕ),
      IsUnit A → ‖A‖≤D → ‖A⁻¹‖≤B →
      ‖R.map gaussianRatComplex-A‖≤1 →
      B*‖R.map gaussianRatComplex-A‖≤1/2 →
      ‖(finiteLeastSquaresInverse R μ (stride*p)).map gaussianRatComplex-A⁻¹‖≤
        (2*B)*(1/2 : ℝ)^p+2*B^2*‖R.map gaussianRatComplex-A‖ := by
  obtain ⟨μ,stride,hμ,hStride,hSolve⟩ :=
    finiteLeastSquaresInverse_uniform (n := n) (D := D+1) (B := 2*B) (by linarith only [hD]) (by positivity)
  refine ⟨μ,stride,hμ,hStride,fun A R p hUnit hAN hInv hClose hNear => ?_⟩
  let T := R.map gaussianRatComplex
  have hAinv : A⁻¹ʳ=A⁻¹ := (Matrix.inv_eq_left_inv (Ring.inverse_mul_cancel _ hUnit)).symm
  have hGap : ‖A⁻¹ʳ‖*‖A-T‖≤1/2 := by
    rw [hAinv,norm_sub_rev]
    exact (mul_le_mul_of_nonneg_right hInv (norm_nonneg _)).trans hNear
  obtain ⟨hT,hTN,hError⟩ := ringInverse_stability hUnit hGap
  have hTinv : T⁻¹ʳ=T⁻¹ := (Matrix.inv_eq_left_inv (Ring.inverse_mul_cancel _ hT)).symm
  rw [hTinv,hAinv] at hTN hError
  have hT' : ‖T‖≤D+1 := by
    have hh := norm_add_le (T-A) A
    rw [sub_add_cancel] at hh
    exact hh.trans ((add_le_add hClose hAN).trans_eq (add_comm _ _))
  have hTi : ‖T⁻¹‖≤2*B :=
    hTN.trans (mul_le_mul_of_nonneg_left hInv (by norm_num))
  have hId : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hSol := hSolve R T⁻¹ (Matrix.nonsing_inv_mul T hId) (Matrix.mul_nonsing_inv T hId) hT' hTi p
  let W := (finiteLeastSquaresInverse R μ (stride*p)).map gaussianRatComplex
  change ‖W-A⁻¹‖≤_
  have hErr : ‖A⁻¹-T⁻¹‖≤2*‖A⁻¹‖^2*‖T-A‖ := by
    calc
      _ = ‖T⁻¹-A⁻¹‖ := norm_sub_rev _ _
      _ ≤ _ := hError.trans_eq (congrArg (fun q : ℝ => 2*‖A⁻¹‖^2*q) (norm_sub_rev A T))
  exact norm_inverse_perturbation_sum W T⁻¹ A⁻¹ hSol hErr (norm_nonneg _)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hInv 2) (by norm_num))

end
end QMA1D

import QMA1D.SiteRationalBondSolve
import QMA1D.LinearSolveStability
import QMA1D.ContractiveMatrixPower

/-! The two occupation systems have a uniform condition bound at all small drives. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

noncomputable section

def siteExactMomentBasis (p : SitePort) (t : ℂ) : Matrix (Fin 64) (Fin 64) ℂ :=
  siteMomentBasisMatrix (p.scaledEffect t)

private theorem siteMomentBasisMatrix_action (A : Fin 64 → Matrix (Fin 8) (Fin 8) ℂ) (u : Fin 64 → ℂ) :
    (siteMomentBasisMatrix A).mulVec u =
      fun i =>
        let a := siteMatrixEntryIndex.symm i
        (∑ k, u k • A k) a.1 a.2 := by
  funext i
  simp only [siteMomentBasisMatrix,Matrix.of_apply,Matrix.mulVec,dotProduct,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm ..

private theorem siteVector_entry_bound (v : Fin 64 → ℂ) (i : Fin 64) :
    ‖v i‖≤Real.sqrt (vecNormSq v) := by
  have hn := vecNormSq_nonneg v
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hn,vecNormSq_sum_normSq,Complex.sq_norm]
  exact Finset.single_le_sum (f := fun j => Complex.normSq (v j))
    (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)

private theorem siteVector_l2_le_sup (v : Fin 64 → ℂ) :
    Real.sqrt (vecNormSq v) ≤ 8*‖v‖ := by
  have hn := vecNormSq_nonneg v
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt hn,vecNormSq_sum_normSq]
  have h (i : Fin 64) : Complex.normSq (v i)≤‖v‖^2 := by
    rw [← Complex.sq_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) _
  calc
    _ ≤ ∑ _ : Fin 64, ‖v‖^2 := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp [nsmul_eq_mul]; ring

private theorem siteMomentBasisMatrix_lower (A : Fin 64 → Matrix (Fin 8) (Fin 8) ℂ) {C : ℝ} (hC : 0≤C)
    (hCo : ∀ u : Fin 64 → ℂ, ‖u‖≤C*opNorm (∑ k, u k • A k)) (u : Fin 64 → ℂ) :
    Real.sqrt (vecNormSq u) ≤ 512*C*Real.sqrt (vecNormSq ((siteMomentBasisMatrix A).mulVec u)) := by
  let v := (siteMomentBasisMatrix A).mulVec u
  let H := ∑ k, u k • A k
  have hEntry (i j : Fin 8) : ‖H i j‖≤Real.sqrt (vecNormSq v) := by
    have h := siteVector_entry_bound v (siteMatrixEntryIndex (i,j))
    have hEq : v (siteMatrixEntryIndex (i,j))=H i j := by
      have hh := congrFun (siteMomentBasisMatrix_action A u) (siteMatrixEntryIndex (i,j))
      change v (siteMatrixEntryIndex (i,j))=
        H (siteMatrixEntryIndex.symm (siteMatrixEntryIndex (i,j))).1
          (siteMatrixEntryIndex.symm (siteMatrixEntryIndex (i,j))).2 at hh
      rw [Equiv.symm_apply_apply] at hh
      exact hh
    rwa [hEq] at h
  have hH : opNorm H≤64*Real.sqrt (vecNormSq v) := by
    have h := operatorNorm_le_card_mul_entry_bound H hEntry
    norm_num [Fintype.card_fin] at h
    exact h
  calc
    _ ≤ 8*‖u‖ := siteVector_l2_le_sup u
    _ ≤ 8*(C*opNorm H) := mul_le_mul_of_nonneg_left (hCo u) (by norm_num)
    _ ≤ 8*(C*(64*Real.sqrt (vecNormSq v))) := by gcongr
    _ = _ := by ring

theorem siteExactMomentBasis_inverse_uniform :
    ∃ (B t₀ : ℝ), 0<B ∧ 0<t₀ ∧ t₀≤1 ∧ ∀ (p : SitePort) (t : ℂ), ‖t‖≤t₀ →
      IsUnit (siteExactMomentBasis p t) ∧ ‖(siteExactMomentBasis p t)⁻¹‖≤B := by
  obtain ⟨C,t₀,hC,ht₀,h01,h⟩ := auxSite_scaled_basis_norm_bounds
  refine ⟨512*C,t₀,by positivity,ht₀,h01,fun p t ht => ?_⟩
  let A := siteExactMomentBasis p t
  have hCo (u : Fin 64 → ℂ) : ‖u‖≤C*opNorm (∑ k, u k • p.scaledEffect t k) := by
    cases p
    · exact (h t ht u).1.2
    · exact (h t ht u).2.2
    · exact (h t ht u).2.2
  have hLower := siteMomentBasisMatrix_lower (p.scaledEffect t) hC.le hCo
  have hInvertible : IsUnit A := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y he
    have hh := hLower (x-y)
    change Real.sqrt (vecNormSq (x-y))≤512*C*Real.sqrt (vecNormSq (A.mulVec (x-y))) at hh
    rw [Matrix.mulVec_sub,he,sub_self] at hh
    have hZ : vecNormSq (0 : Fin 64 → ℂ)=0 := by simp [vecNormSq_sum_normSq]
    rw [hZ,Real.sqrt_zero,mul_zero] at hh
    apply sub_eq_zero.mp
    funext j
    have hz := (siteVector_entry_bound (x-y) j).trans hh
    exact norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))
  refine ⟨hInvertible,?_⟩
  rw [← operatorNorm_eq_l2]
  apply opNorm_le_of_unit_bound
  intro u hu
  have hAB : A*A⁻¹=1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hInvertible)
  have hh := hLower (A⁻¹.mulVec u)
  change Real.sqrt (vecNormSq (A⁻¹.mulVec u))≤512*C*Real.sqrt (vecNormSq (A.mulVec (A⁻¹.mulVec u))) at hh
  rw [Matrix.mulVec_mulVec,hAB,Matrix.one_mulVec,hu,Real.sqrt_one,mul_one] at hh
  exact hh

end
end QMA1D

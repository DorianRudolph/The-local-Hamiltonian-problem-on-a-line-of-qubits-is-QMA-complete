import QMA1D.SiteRationalMoments
import Mathlib.Tactic.NoncommRing

/-! Uniform precision bounds for the fixed-degree data contact moments. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

noncomputable section

private theorem matrix_product_difference {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B C D : Matrix ι ι ℂ) :
    ‖A*B-C*D‖ ≤ ‖A-C‖*‖B‖ + ‖C‖*‖B-D‖ := by
  rw [show A*B-C*D=(A-C)*B+C*(B-D) by noncomm_ring]
  exact (norm_add_le _ _).trans (add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _))

private theorem contactPower_difference (A B : Matrix (Fin 8) (Fin 8) ℂ) {M : ℝ} (hM : 1≤M)
    (hA : ‖A‖≤M) (hB : ‖B‖≤M) (k : ℕ) :
    ‖A^k-B^k‖ ≤ k * M^k * ‖A-B‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ A,pow_succ B]
    refine (matrix_product_difference _ _ _ _).trans ?_
    have hP : ‖B^k‖≤M^k := (norm_pow_le B k).trans (pow_le_pow_left₀ (norm_nonneg _) hB _)
    have hQ : M^k ≤ M^(k+1) := pow_le_pow_right₀ hM (Nat.le_succ k)
    calc
      _ ≤ (k*M^k*‖A-B‖)*M + M^k*‖A-B‖ := by gcongr
      _ ≤ (k*M^k*‖A-B‖)*M + M^(k+1)*‖A-B‖ := by gcongr
      _ = _ := by push_cast; rw [pow_succ M]; ring

private theorem contactMoment_norm (A : Matrix (Fin 8) (Fin 8) ℂ) {M : ℝ} (hM : 1≤M)
    (hA : ‖A‖≤M) {k : ℕ} (hk : k≤126) :
    ‖(A^k)ᴴ*A^k‖ ≤ M^252 := by
  rw [Matrix.l2_opNorm_conjTranspose_mul_self,← pow_two]
  have hP : ‖A^k‖≤M^k := (norm_pow_le A k).trans (pow_le_pow_left₀ (norm_nonneg _) hA _)
  refine (pow_le_pow_left₀ (norm_nonneg _) hP 2).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ hM (by omega)

private theorem contactMoment_difference (A B : Matrix (Fin 8) (Fin 8) ℂ)
    {M : ℝ} (hM : 1≤M) (hA : ‖A‖≤M) (hB : ‖B‖≤M) {k : ℕ} (hk : k≤126) :
    ‖(A^k)ᴴ*A^k-(B^k)ᴴ*B^k‖≤252*M^252*‖A-B‖ := by
  refine (matrix_product_difference _ _ _ _).trans ?_
  rw [← Matrix.conjTranspose_sub,Matrix.l2_opNorm_conjTranspose,Matrix.l2_opNorm_conjTranspose]
  have hP (C : Matrix (Fin 8) (Fin 8) ℂ) (hC : ‖C‖≤M) : ‖C^k‖≤M^k :=
    (norm_pow_le C k).trans (pow_le_pow_left₀ (norm_nonneg _) hC _)
  have hE := contactPower_difference A B hM hA hB k
  have hQ : M^(k+k)≤M^252 := pow_le_pow_right₀ hM (by omega)
  have hK : (k : ℝ) ≤ 126 := by exact_mod_cast hk
  calc
    _ ≤ (k*M^k*‖A-B‖)*M^k + M^k*(k*M^k*‖A-B‖) := by gcongr <;> first | exact hP _ hA | exact hP _ hB
    _ = (2*k)*M^(k+k)*‖A-B‖ := by rw [pow_add]; ring
    _ ≤ _ := by gcongr <;> linarith

def siteAuxWeightSum : ℝ := ∑ r : Fin 64, (centralProduct auxSiteLadder r.val)⁻¹

private theorem auxSiteCentralProduct_nonneg (r : Fin 64) :
    0 ≤ centralProduct auxSiteLadder r.val := by
  apply (centralProduct_pos ?_).le
  intro q hq
  exact auxSiteLadder_ne_zero (by have := r.isLt; omega)

theorem siteAuxWeightSum_nonneg : 0 ≤ siteAuxWeightSum := by
  unfold siteAuxWeightSum
  exact Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (auxSiteCentralProduct_nonneg _)

private theorem auxSiteWeight_le (t : ℂ) (ht : Complex.normSq t≤1) (r : Fin 64) :
    Complex.normSq (centralAmplitude auxSiteLadder t r.val) ≤ (centralProduct auxSiteLadder r.val)⁻¹ := by
  rw [centralAmplitude_normSq,div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (Complex.normSq_nonneg _) ht)
    (inv_nonneg.mpr (auxSiteCentralProduct_nonneg _))).trans_eq (one_mul _)

private theorem weightedMatrixSum_le {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, 0≤w i) (A : ι → Matrix (Fin 8) (Fin 8) ℂ) (M : ℝ) (hA : ∀ i, ‖A i‖≤M) :
    ‖∑ i, (w i : ℂ) • A i‖ ≤ (∑ i, w i)*M := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (hw i)]
  exact mul_le_mul_of_nonneg_left (hA i) (hw i)

theorem sitePortMoment_norm (port : SitePort) (A : Matrix (Fin 8) (Fin 8) ℂ)
    {M : ℝ} (hM : 1≤M) (hA : ‖A‖≤M) (t : ℂ) (ht : Complex.normSq t≤1) (k : Fin 64) :
    ‖sitePortMoment port A t k‖≤(1+siteAuxWeightSum)*M^252 := by
  have hk := k.isLt
  have hSum : (∑ r : Fin 64, Complex.normSq (centralAmplitude auxSiteLadder t r.val))≤siteAuxWeightSum :=
    Finset.sum_le_sum fun r _ => auxSiteWeight_le t ht r
  cases port
  · exact (contactMoment_norm A hM hA (k := k.val) (by omega)).trans
      (le_mul_of_one_le_left (pow_nonneg (by linarith) _) (by linarith [siteAuxWeightSum_nonneg]))
  all_goals
    rw [sitePortMoment,siteTwoOccupationMoment]
    refine (weightedMatrixSum_le _ (fun _ => Complex.normSq_nonneg _) _ (M^252) ?_).trans ?_
    · intro r
      exact contactMoment_norm A hM hA (k := k.val+r.val) (by have := r.isLt; omega)
    · exact mul_le_mul_of_nonneg_right (hSum.trans (by linarith)) (pow_nonneg (by linarith) _)

theorem sitePortMoment_difference (port : SitePort) (A B : Matrix (Fin 8) (Fin 8) ℂ)
    {M : ℝ} (hM : 1≤M) (hA : ‖A‖≤M) (hB : ‖B‖≤M) (t : ℂ) (ht : Complex.normSq t≤1) (k : Fin 64) :
    ‖sitePortMoment port A t k-sitePortMoment port B t k‖≤
      (1+siteAuxWeightSum)*(252*M^252*‖A-B‖) := by
  have hk := k.isLt
  have hSum : (∑ r : Fin 64, Complex.normSq (centralAmplitude auxSiteLadder t r.val))≤siteAuxWeightSum :=
    Finset.sum_le_sum fun r _ => auxSiteWeight_le t ht r
  have hP : 0≤252*M^252*‖A-B‖ := by positivity
  cases port
  · exact (contactMoment_difference A B hM hA hB (k := k.val) (by omega)).trans (by
      exact le_mul_of_one_le_left hP (by linarith [siteAuxWeightSum_nonneg]))
  all_goals
    simp only [sitePortMoment,siteTwoOccupationMoment,← Finset.sum_sub_distrib,← smul_sub]
    refine (weightedMatrixSum_le _ (fun _ => Complex.normSq_nonneg _) _ (252*M^252*‖A-B‖) ?_).trans ?_
    · intro r
      exact contactMoment_difference A B hM hA hB (k := k.val+r.val) (by have := r.isLt; omega)
    · exact mul_le_mul_of_nonneg_right (hSum.trans (by linarith)) hP

theorem sitePortTransferGram_difference (port : SitePort) (A B : Matrix (Fin 8) (Fin 8) ℂ)
    {M : ℝ} (hM : 1≤M) (hA : ‖A‖≤M) (hB : ‖B‖≤M) (t : ℂ) (ht : Complex.normSq t≤1) :
    ‖sitePortTransferGram port A t-sitePortTransferGram port B t‖≤
      siteAuxWeightSum*((1+siteAuxWeightSum)*(252*M^252*‖A-B‖)) := by
  rw [sitePortTransferGram_sum,sitePortTransferGram_sum,← Finset.sum_sub_distrib]
  simp only [← smul_sub]
  have hSum : (∑ r : Fin 64, Complex.normSq (centralAmplitude auxSiteLadder t r.val))≤siteAuxWeightSum :=
    Finset.sum_le_sum fun r _ => auxSiteWeight_le t ht r
  refine (weightedMatrixSum_le _ (fun _ => Complex.normSq_nonneg _) _ _
    (sitePortMoment_difference port A B hM hA hB t ht)).trans ?_
  have hWeight := siteAuxWeightSum_nonneg
  exact mul_le_mul_of_nonneg_right hSum (by positivity)

end
end QMA1D

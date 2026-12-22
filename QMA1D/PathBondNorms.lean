import QMA1D.PathBondCompression

/-! Uniform bond norm and code-action estimates on the full open site path. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

theorem pathBondOperator_isHermitian {n : ℕ} (g : Fin (n - 1) → Fin 64 × Fin 64 → ℝ) :
    (pathBondOperator g).IsHermitian := by
  unfold pathBondOperator
  apply isSelfAdjoint_sum
  intro e _
  have hlookup : (pathBondLookup e (g e)).IsHermitian := by
    unfold pathBondLookup siteBondLookup
    apply Matrix.IsHermitian.reindex
    apply Matrix.isHermitian_diagonal_of_self_adjoint
    funext x
    exact Complex.conj_ofReal _
  unfold liftSitePair liftSiteSupport
  apply Matrix.IsHermitian.reindex
  have hreindex := hlookup.reindex (sitePairEquiv _ _ (pathBondOdd_ne_even e)
    (fun j => (pathSitePort j).Index)).symm
  change (_ ⊗ₖ _)ᴴ = _
  rw [Matrix.conjTranspose_kronecker, hreindex.eq, Matrix.conjTranspose_one]

private theorem opNorm_reindex_mul {α β γ α' β' γ' : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype α'] [Fintype β'] [Fintype γ']
    [DecidableEq γ] [DecidableEq γ'] [Nonempty γ] [Nonempty γ']
    (e : α ≃ α') (f : β ≃ β') (g : γ ≃ γ') (A : Matrix α β ℂ) (B : Matrix β γ ℂ) :
    opNorm (Matrix.reindex e f A * Matrix.reindex f g B) = opNorm (A * B) := by
  have h : Matrix.reindex e f A * Matrix.reindex f g B = Matrix.reindex e g (A * B) := by
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  rw [h, operatorNorm_reindex]

private theorem pathBond_sum_norm_le {n : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [Nonempty β] (A : Fin (n - 1) → Matrix α β ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ e, opNorm (A e) ≤ B) :
    opNorm (∑ e, A e) ≤ (n : ℝ) * B := by
  refine (operatorNorm_sum_le _ _).trans ((Finset.sum_le_sum (fun e _ => h e)).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) hB

attribute [local irreducible] SitePort.occupationMass SitePort.occupationActionMass

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- Path-wide perturbation norms and restricted actions for both site projections. -/
theorem path_bond_operator_norm_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {G t s : ℝ} (g : Fin (n - 1) → Fin 64 × Fin 64 → ℝ),
      0 ≤ G → 0 < t → t ≤ 1 → 0 < s → s ≤ 1 →
      (∀ e a, |g e a| ≤ G / (t ^ (2 * a.1.val) * s ^ (2 * a.2.val))) →
      let V := pathBondOperator g
      let U := siteTensor (pathFirstEncoding t s)
      let Z := siteTensor (pathSecondEncoding t s)
      let V' := matrixPullback U V
      opNorm V ≤ (n : ℝ) * (G / (t ^ 126 * s ^ 126)) ∧
        opNorm (V * U) ≤ (n : ℝ) * (C * G / (t ^ 63 * s ^ 126)) ∧
        opNorm V' ≤ (n : ℝ) * (C * G / s ^ 126) ∧
        opNorm (V' * Z) ≤ (n : ℝ) * (C * G / s ^ 63) := by
  let masses (p : SitePort) := max p.occupationMass p.occupationActionMass
  let M := max 1 (max (masses .single) (max (masses .first) (masses .second)))
  let C := max (64 * M) (M ^ 2)
  have hM : 0 < M := (zero_lt_one : (0 : ℝ) < 1).trans_le (le_max_left 1 _)
  have hC : 0 < C := (mul_pos (by norm_num : (0 : ℝ) < 64) hM).trans_le (le_max_left (64 * M) _)
  have hmass (p : SitePort) : masses p ≤ M := by
    cases p <;> simp only [M, le_max_iff, le_refl, true_or, or_true]
  have hnorm (p : SitePort) : p.occupationMass ≤ M := (le_max_left _ _).trans (hmass p)
  have hact (p : SitePort) : p.occupationActionMass ≤ M := (le_max_right _ _).trans (hmass p)
  refine ⟨C, hC, fun {n G t s} g hG ht htt hs hss hg => ?_⟩
  have hlocal (x B : ℝ) (hx : x ≤ M) (hB : 0 ≤ B) :
      64 * (G * x / B) ≤ C * G / B := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (by calc
        64 * (G * x) = (64 * x) * G := by ring
        _ ≤ C * G := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hx (by norm_num)).trans (le_max_left _ _)) hG) hB
  have hact_nonneg (p : SitePort) : 0 ≤ p.occupationActionMass := by
    rw [SitePort.occupationActionMass]
    exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold pathBondOperator
    apply pathBond_sum_norm_le _ (by positivity)
    intro e
    refine (liftSitePair_norm_le _ _ _ _).trans ?_
    rw [pathBondLookup, operatorNorm_reindex]
    exact siteBondLookup_norm_le _ _ _ hG ht htt hs hss (hg e)
  · rw [pathBondOperator, Matrix.sum_mul]
    apply pathBond_sum_norm_le _ (by positivity)
    intro e
    refine (liftSitePair_action_norm_le _ _ _ _ _ (pathFirstEncoding_isometry t s)).trans ?_
    rw [pathFirstEncoding_pair, pathBondLookup, opNorm_reindex_mul]
    exact (siteBondLookup_first_action_norm_le _ _ _ hG ht htt hs hss (hg e)).trans
      (hlocal _ _ (hact (pathOddPort e)) (by positivity))
  · rw [pathBondOperator_first_compression]
    apply pathBond_sum_norm_le _ (by positivity)
    intro e
    refine (liftSitePair_norm_le _ _ _ _).trans ?_
    rw [pathBondHalfLookup, operatorNorm_reindex]
    exact (siteBondHalf_norm_le _ _ _ hG ht htt hs hss (hg e)).trans
      (hlocal _ _ (hnorm (pathOddPort e)) (by positivity))
  · rw [pathBondOperator_first_compression, Matrix.sum_mul]
    apply pathBond_sum_norm_le _ (by positivity)
    intro e
    refine (liftSitePair_action_norm_le _ _ _ _ _ (pathSecondEncoding_isometry t s)).trans ?_
    rw [pathSecondEncoding_pair, pathBondHalfLookup, opNorm_reindex_mul]
    refine (siteBondHalf_second_action_norm_le _ _ _ hG ht htt hs hss (hg e)).trans ?_
    apply div_le_div_of_nonneg_right _ (pow_nonneg hs.le _)
    have hMM : M * M ≤ C := by
      rw [← pow_two]
      exact le_max_right (64 * M) (M ^ 2)
    calc
      _ = ((pathOddPort e).occupationMass * (pathEvenPort e).occupationActionMass) * G := by ring
      _ ≤ C * G := mul_le_mul_of_nonneg_right
        ((mul_le_mul (hnorm _) (hact _) (hact_nonneg _) hM.le).trans hMM) hG

end
end QMA1D

import QMA1D.PhysicalMediatorPath
import QMA1D.PhysicalSitePenalty

/-! The exact physical block Hamiltonian and its energy after the parent projection. -/

namespace QMA1D

open Matrix

noncomputable section

/-- All physical terms of the first reduction other than the parent penalty. -/
def pathPhysicalPerturbation {n : ℕ} (t s τ : ℝ)
    (left right : ℝ × (Fin 63 → ℝ)) (center : ℝ × (Fin medD → ℝ))
    (u : Fin (n - 1) → Fin medD → ℝ) : Matrix (PathPhysicalConfig n) (PathPhysicalConfig n) ℂ :=
  ((1 / τ ^ 8191 : ℝ) : ℂ) •
      pathPhysicalMediatorLifts (fun _ => mediatorClusterOperator τ (τ ^ 2 • left) (τ ^ 2 • right) center) +
    (pathPhysicalSitePenalty n t s + pathPhysicalMediatorLifts (fun e => mediatorPhysicalTable τ (u e)))

/-- The Hamiltonian before placing the physical blocks in qubit order. -/
def pathPhysicalBlockHamiltonian {n : ℕ} (Δp : ℕ) (t s τ : ℝ)
    (left right : ℝ × (Fin 63 → ℝ)) (center : ℝ × (Fin medD → ℝ))
    (u : Fin (n - 1) → Fin medD → ℝ) : Matrix (PathPhysicalConfig n) (PathPhysicalConfig n) ℂ :=
  (((Δp : ℝ) : ℂ) • pathParentHamiltonian n) + pathPhysicalPerturbation t s τ left right center u

attribute [local irreducible] mediatorClusterOperator mediatorPhysicalTable pathSitePenalty pathParentEncoding
  pathPhysicalMediatorLifts pathPhysicalSitePenalty pathParentHamiltonian pathMediatorSquareSum pathMediatorReadoutSum

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
private theorem pathPhysicalPerturbation_compression {n : ℕ} (hn : 2 ≤ n) (t s τ : ℝ)
    (left right : ℝ × (Fin 63 → ℝ)) (center : ℝ × (Fin medD → ℝ)) (u : Fin (n - 1) → Fin medD → ℝ)
    (hSquare : Matrix.reindex (pathParentToClusters n) (pathParentToClusters n)
      (matrixPullback (pathParentEncoding n) (pathPhysicalMediatorLifts (n := n)
        (fun _ => mediatorClusterOperator τ (τ ^ 2 • left) (τ ^ 2 • right) center))) =
          pathMediatorSquareSum n τ) :
    Matrix.reindex (pathParentToClusters n) (pathParentToClusters n)
      (matrixPullback (pathParentEncoding n) (pathPhysicalPerturbation t s τ left right center u)) =
      pathMediatorHamiltonian hn t s τ u := by
  let e := pathParentToClusters n
  change Matrix.reindexLinearEquiv ℂ ℂ e e
      (matrixPullback (pathParentEncoding n) (pathPhysicalPerturbation t s τ left right center u)) = _
  simp only [pathPhysicalPerturbation, map_add, map_smul, Matrix.coe_reindexLinearEquiv, e, hSquare,
    pathPhysicalSitePenalty_compression_toClusters hn t s, (pathPhysicalMediatorReadout_compression τ u).1]
  rfl

private theorem hermitian_scaled_add {ι : Type*} (d : ℝ) {S H : Matrix ι ι ℂ}
    (hS : S.IsHermitian) (hH : H.IsHermitian) : ((d : ℂ) • S + H).IsHermitian :=
  (hS.smul (k := (d : ℂ)) (Complex.conj_ofReal d)).add hH

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 8192 in
set_option linter.constructorNameAsVariable false in
/-- The physical block construction achieves the first reduction's energy budget before rounding. -/
theorem exists_pathPhysicalBlock_energy_and_norm :
    ∃ (G Cparent Cread B cSite cMed : ℚ)
      (left right : ℝ × (Fin 63 → ℝ)) (center : ℝ × (Fin medD → ℝ)),
        0 < G ∧ 0 < Cparent ∧ 0 < Cread ∧ 0 < B ∧ 0 < cSite ∧ 0 < cMed ∧
        ∀ (inp : HNNInput) {η : ℝ}, 0 < η → η ≤ 1 →
          ∃ (k j : ℕ) (u : Fin (inp.n - 1) → Fin medD → ℝ),
            let s := (1 / 2 : ℝ) ^ k
            let t := s ^ 253
            let τ := (1 / 2 : ℝ) ^ j
            let R := (inp.n : ℝ) * ((Cparent : ℝ) / t ^ 127)
            let Gtab := (G : ℝ) / (t ^ 126 * s ^ 126)
            let r := pathMediatorBudget inp.n R Gtab
            let N := ((inp.n - 1 : ℕ) : ℝ)
            let M := N * ((B : ℝ) / τ ^ 8191) + (R + N * ((Cread : ℝ) * Gtab / τ ^ mStar))
            let Δp := parentPenaltyScale pathParentGap M η
            let H := pathPhysicalBlockHamiltonian Δp t s τ left right center u
            (cSite : ℝ) * η / (2 * (inp.n : ℝ) ^ 2) < s ∧
            s ≤ (cSite : ℝ) * η / (inp.n : ℝ) ^ 2 ∧
            (cMed : ℝ) * η / (2 * r ^ 2) < τ ∧ τ ≤ (cMed : ℝ) * η / r ^ 2 ∧
            (∀ e, opNorm (mediatorPhysicalTable τ (u e)) ≤ (Cread : ℝ) * Gtab / τ ^ mStar) ∧
            (Emin inp.totalHamiltonian - 5 * η ≤ Emin H ∧
              Emin H ≤ Emin inp.totalHamiltonian + 3 * η) ∧
            opNorm (pathPhysicalPerturbation t s τ left right center u) ≤ M := by
  obtain ⟨G, Csite, Cread, cSite, cMed, hG, hCsite, hCread, hcSite, hcMed, hCode⟩ :=
    exists_path_parent_code_energy
  obtain ⟨C₀, hC₀, hSitePhys⟩ := exists_pathPhysicalSitePenalty_norm_bound
  obtain ⟨B₀, left, right, center, hB₀, hSquare⟩ := exists_pathPhysicalMediatorSquares
  obtain ⟨C₁, hC₁⟩ := exists_rat_gt C₀
  obtain ⟨B, hB⟩ := exists_rat_gt B₀
  let Cparent : ℚ := max Csite C₁
  have hc : 0 < Cparent := hCsite.trans_le (le_max_left _ _)
  have hBpos : 0 < (B : ℝ) := hB₀.trans hB
  have hC₁' : (C₁ : ℝ) ≤ (Cparent : ℝ) := by
    change (C₁ : ℝ) ≤ ((max Csite C₁ : ℚ) : ℝ)
    exact_mod_cast (le_max_right Csite C₁)
  have hC : C₀ ≤ (Cparent : ℝ) := hC₁.le.trans hC₁'
  refine ⟨G, Cparent, Cread, B, cSite, cMed, left, right, center,
    hG, hc, hCread, by exact_mod_cast hBpos, hcSite, hcMed, fun inp {η} hη hη₁ => ?_⟩
  obtain ⟨k, j, _, u, hlo, hhi, hτlo, hτhi, _, _, hReadNorm, hCodeLo, hCodeHi⟩ :=
    hCode inp hη hη₁ (le_max_left Csite C₁)
  let s := (1 / 2 : ℝ) ^ k
  let t := s ^ 253
  let τ := (1 / 2 : ℝ) ^ j
  let R := (inp.n : ℝ) * ((Cparent : ℝ) / t ^ 127)
  let Gtab := (G : ℝ) / (t ^ 126 * s ^ 126)
  let N := ((inp.n - 1 : ℕ) : ℝ)
  let M := N * ((B : ℝ) / τ ^ 8191) + (R + N * ((Cread : ℝ) * Gtab / τ ^ mStar))
  let D := 1 / τ ^ 8191
  let S := pathPhysicalMediatorLifts (n := inp.n)
    (fun _ => mediatorClusterOperator τ (τ ^ 2 • left) (τ ^ 2 • right) center)
  let O := pathPhysicalMediatorLifts (fun e => mediatorPhysicalTable τ (u e))
  let P := pathPhysicalSitePenalty inp.n t s
  let U := pathPhysicalPerturbation t s τ left right center u
  have hs : 0 < s := pow_pos (by norm_num) _
  have hs₁ : s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ht : 0 < t := pow_pos hs _
  have hts : t ≤ s := by
    simpa only [t, pow_one] using pow_le_pow_of_le_one hs.le hs₁ (show 1 ≤ 253 by decide)
  have hτ : 0 < τ := pow_pos (by norm_num) _
  have hτ₁ : τ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨hSc, hSH, hSN⟩ := hSquare inp.n τ hτ.le hτ₁
  have hOH : O.IsHermitian :=
    pathPhysicalMediatorLifts_isHermitian _ (fun e => mediatorPhysicalTable_isHermitian τ (u e))
  have hPH : P.IsHermitian := pathPhysicalSitePenalty_isHermitian _ _ _
  have hUH : U.IsHermitian := by
    change ((D : ℂ) • S + (P + O)).IsHermitian
    exact hermitian_scaled_add D hSH (hPH.add hOH)
  have hPN : opNorm P ≤ R := by
    unfold P pathPhysicalSitePenalty
    refine (operatorNorm_sum_le _ _).trans ((hSitePhys inp.n ht hts hs₁).trans ?_)
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hC (pow_nonneg ht.le _)) (Nat.cast_nonneg _)
  have hON : opNorm O ≤ N * ((Cread : ℝ) * Gtab / τ ^ mStar) :=
    pathPhysicalMediatorLifts_norm_le _ hReadNorm
  have hDN : opNorm ((D : ℂ) • S) ≤ N * ((B : ℝ) / τ ^ 8191) := by
    refine (operatorNorm_smul_le _ _).trans ?_
    have hD : 0 ≤ D := one_div_nonneg.mpr (pow_nonneg hτ.le _)
    rw [Complex.norm_real, Real.norm_of_nonneg hD]
    calc
      _ ≤ D * (N * B₀) := mul_le_mul_of_nonneg_left hSN hD
      _ ≤ D * (N * (B : ℝ)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hB.le (Nat.cast_nonneg _)) hD
      _ = _ := by dsimp only [D]; ring
  have hUN : opNorm U ≤ M := by
    change opNorm ((D : ℂ) • S + (P + O)) ≤ M
    exact (operatorNorm_add_le _ _).trans (add_le_add hDN ((operatorNorm_add_le _ _).trans (add_le_add hPN hON)))
  have hEnergy := pathParent_projection_energy_bounds U hη hUH hUN
  have hComp := pathPhysicalPerturbation_compression inp.hn t s τ left right center u hSc
  have hE := emin_reindex (pathParentToClusters inp.n) (matrixPullback (pathParentEncoding inp.n) U)
  rw [hComp] at hE
  let H := pathPhysicalBlockHamiltonian (parentPenaltyScale pathParentGap M η) t s τ left right center u
  change Emin (matrixPullback (pathParentEncoding inp.n) U) - η ≤ Emin H ∧
    Emin H ≤ Emin (matrixPullback (pathParentEncoding inp.n) U) at hEnergy
  rw [← hE] at hEnergy
  refine ⟨k, j, u, hlo, hhi, hτlo, hτhi, hReadNorm, ⟨?_, ?_⟩, hUN⟩
  · calc
      _ = Emin inp.totalHamiltonian - 4 * η - η := by ring
      _ ≤ Emin (pathMediatorHamiltonian inp.hn t s τ u) - η := sub_le_sub_right hCodeLo _
      _ ≤ _ := hEnergy.1
  · exact hEnergy.2.trans hCodeHi

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 8192 in
set_option linter.constructorNameAsVariable false in
/-- The first reduction's energy and interpolation bounds in block coordinates. -/
theorem exists_pathPhysicalBlock_energy :
    ∃ (G Cparent Cread B cSite cMed : ℚ)
      (left right : ℝ × (Fin 63 → ℝ)) (center : ℝ × (Fin medD → ℝ)),
        0 < G ∧ 0 < Cparent ∧ 0 < Cread ∧ 0 < B ∧ 0 < cSite ∧ 0 < cMed ∧
        ∀ (inp : HNNInput) {η : ℝ}, 0 < η → η ≤ 1 →
          ∃ (k j : ℕ) (u : Fin (inp.n - 1) → Fin medD → ℝ),
            let s := (1 / 2 : ℝ) ^ k
            let t := s ^ 253
            let τ := (1 / 2 : ℝ) ^ j
            let R := (inp.n : ℝ) * ((Cparent : ℝ) / t ^ 127)
            let Gtab := (G : ℝ) / (t ^ 126 * s ^ 126)
            let r := pathMediatorBudget inp.n R Gtab
            let N := ((inp.n - 1 : ℕ) : ℝ)
            let M := N * ((B : ℝ) / τ ^ 8191) + (R + N * ((Cread : ℝ) * Gtab / τ ^ mStar))
            let Δp := parentPenaltyScale pathParentGap M η
            let H := pathPhysicalBlockHamiltonian Δp t s τ left right center u
            (cSite : ℝ) * η / (2 * (inp.n : ℝ) ^ 2) < s ∧
            s ≤ (cSite : ℝ) * η / (inp.n : ℝ) ^ 2 ∧
            (cMed : ℝ) * η / (2 * r ^ 2) < τ ∧ τ ≤ (cMed : ℝ) * η / r ^ 2 ∧
            (∀ e, opNorm (mediatorPhysicalTable τ (u e)) ≤ (Cread : ℝ) * Gtab / τ ^ mStar) ∧
            Emin inp.totalHamiltonian - 5 * η ≤ Emin H ∧
            Emin H ≤ Emin inp.totalHamiltonian + 3 * η := by
  obtain ⟨G, Cparent, Cread, B, cSite, cMed, left, right, center, hG, hCparent, hCread, hB, hCS, hCM, h⟩ :=
    exists_pathPhysicalBlock_energy_and_norm
  refine ⟨G, Cparent, Cread, B, cSite, cMed, left, right, center, hG, hCparent, hCread, hB, hCS, hCM,
    fun inp {η} hη hη₁ => ?_⟩
  obtain ⟨k, j, u, hlo, hhi, hloτ, hhiτ, hRead, hEnergy, _⟩ := h inp hη hη₁
  exact ⟨k, j, u, hlo, hhi, hloτ, hhiτ, hRead, hEnergy⟩

end
end QMA1D

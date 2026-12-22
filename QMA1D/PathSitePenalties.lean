import QMA1D.PathBondCompression
import QMA1D.SitePenaltyBounds

/-! The sum of the parent-compressed squares used in the site Hamiltonian. -/

namespace QMA1D

open Matrix

noncomputable section

attribute [local irreducible] pathSitePort SitePort.comparison SitePort.square liftSite

def pathComparisonPart (n : ℕ) (t s : ℝ) (odd : Bool) : Matrix (PathSiteConfig n) (PathSiteConfig n) ℂ :=
  ∑ j ∈ Finset.univ.filter (fun j => pathSiteIsOdd j = odd),
    liftSite j ((pathSitePort j).comparison (pathSiteDrive t s j))

/-- The site-square sum inside the parent ground spaces. -/
def pathSitePenalty (n : ℕ) (t s : ℝ) : Matrix (PathSiteConfig n) (PathSiteConfig n) ℂ :=
  ∑ j, ((1 / (pathSiteDrive t s j) ^ 127 : ℝ) : ℂ) •
    liftSite j ((pathSitePort j).square (pathSiteDrive t s j))

def pathSiteHamiltonian {n : ℕ} (t s : ℝ) (g : Fin (n - 1) → Fin 64 × Fin 64 → ℝ) :
    Matrix (PathSiteConfig n) (PathSiteConfig n) ℂ :=
  pathSitePenalty n t s + pathBondOperator g


/-- The weighted site-square term before inserting it into the site product. -/
def pathWeightedSiteSquare {n : ℕ} (t s : ℝ) (i : Fin n) :
    Matrix (pathSitePort i).Index (pathSitePort i).Index ℂ :=
  ((1 / (pathSiteDrive t s i) ^ 127 : ℝ) : ℂ) • (pathSitePort i).square (pathSiteDrive t s i)

theorem pathSitePenalty_eq_sum_liftSite (n : ℕ) (t s : ℝ) :
    pathSitePenalty n t s = ∑ i, liftSite i (pathWeightedSiteSquare t s i) := by
  simp only [pathSitePenalty, pathWeightedSiteSquare, liftSite_smul]

theorem pathSitePenalty_isHermitian (n : ℕ) (t s : ℝ) : (pathSitePenalty n t s).IsHermitian := by
  rw [pathSitePenalty_eq_sum_liftSite]
  apply isSelfAdjoint_sum
  intro i _
  exact liftSite_isHermitian i (((pathSitePort i).square_isHermitian _).smul (Complex.conj_ofReal _))

set_option maxRecDepth 8192 in
theorem pathWeightedSiteSquare_norm_sum_le {n : ℕ} {t s C : ℝ}
    (ht : 0 < t) (hts : t ≤ s) (hs : s ≤ 1) (hC : 0 ≤ C)
    (hSquare : ∀ (p : SitePort) (u : ℝ), 0 ≤ u → u ≤ 1 → opNorm (p.square u) ≤ C) :
    (∑ i : Fin n, opNorm (pathWeightedSiteSquare t s i)) ≤ (n : ℝ) * (C / t ^ 127) := by
  calc
    _ ≤ ∑ _ : Fin n, C / t ^ 127 := by
      refine Finset.sum_le_sum fun i _ => ?_
      let d := pathSiteDrive t s i
      have htd : t ≤ d := by unfold d pathSiteDrive; split; exact le_rfl; exact hts
      have hd := ht.trans_le htd
      have hd₁ : d ≤ 1 := by unfold d pathSiteDrive; split; exact hts.trans hs; exact hs
      unfold pathWeightedSiteSquare
      change opNorm (((1 / d ^ 127 : ℝ) : ℂ) • (pathSitePort i).square d) ≤ _
      refine (operatorNorm_smul_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (one_div_nonneg.mpr (pow_nonneg hd.le _))]
      calc
        _ ≤ (1 / d ^ 127) * C := mul_le_mul_of_nonneg_left (hSquare _ d hd.le hd₁) (by positivity)
        _ = C / d ^ 127 := by ring
        _ ≤ _ := div_le_div_of_nonneg_left hC (pow_pos ht _) (pow_le_pow_left₀ ht.le htd _)
    _ = _ := by simp

theorem pathSitePenalty_norm_le {n : ℕ} (t s : ℝ) :
    opNorm (pathSitePenalty n t s) ≤ ∑ i : Fin n, opNorm (pathWeightedSiteSquare t s i) := by
  rw [pathSitePenalty_eq_sum_liftSite]
  exact (operatorNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => liftSite_norm_le i _)

theorem pathComparisonPart_isHermitian (n : ℕ) (t s : ℝ) (odd : Bool) :
    (pathComparisonPart n t s odd).IsHermitian := by
  unfold pathComparisonPart
  apply isSelfAdjoint_sum
  intro j _
  exact liftSite_isHermitian j ((pathSitePort j).comparison_isHermitian _)

theorem pathComparisonPart_norm_le {n : ℕ} {t s C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (p : SitePort) (u : ℝ), 0 ≤ u → u ≤ 1 → opNorm (p.comparison u) ≤ C)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) (hs : 0 ≤ s) (hs₁ : s ≤ 1) (odd : Bool) :
    opNorm (pathComparisonPart n t s odd) ≤ (n : ℝ) * C := by
  unfold pathComparisonPart
  refine (operatorNorm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin n => pathSiteIsOdd j = odd), C := by
      refine Finset.sum_le_sum fun j _ => (liftSite_norm_le j _).trans ?_
      unfold pathSiteDrive
      split
      · exact h _ _ ht ht₁
      · exact h _ _ hs hs₁
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hC
      have hCard : (Finset.univ.filter (fun j : Fin n => pathSiteIsOdd j = odd)).card ≤ n := by
        simpa only [Finset.card_univ, Fintype.card_fin] using
          Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun j => pathSiteIsOdd j = odd)
      exact_mod_cast hCard

private theorem rayleigh_add_matrix {α : Type*} [Fintype α] (A B : Matrix α α ℂ) (v : α → ℂ) :
    rayleigh (A + B) v = rayleigh A v + rayleigh B v := by
  simp only [rayleigh, Matrix.add_mulVec, innerVec_add_right, Complex.add_re]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
private theorem pathComparisonPart_weighted (n : ℕ) (t s : ℝ) :
    ((1 / t ^ 127 : ℝ) : ℂ) • pathComparisonPart n t s true +
      ((1 / s ^ 127 : ℝ) : ℂ) • pathComparisonPart n t s false =
        ∑ j, ((1 / (pathSiteDrive t s j) ^ 127 : ℝ) : ℂ) •
          liftSite j ((pathSitePort j).comparison (pathSiteDrive t s j)) := by
  let F (j : Fin n) : Matrix (PathSiteConfig n) (PathSiteConfig n) ℂ :=
    ((1 / (pathSiteDrive t s j) ^ 127 : ℝ) : ℂ) •
    liftSite j ((pathSitePort j).comparison (pathSiteDrive t s j))
  let p (j : Fin n) := pathSiteIsOdd j = true
  have hEven : Finset.univ.filter (fun j : Fin n => pathSiteIsOdd j = false) =
      Finset.univ.filter (fun j => ¬ p j) := by
    ext j
    cases h : pathSiteIsOdd j <;> simp [p, h]
  have ho : ((1 / t ^ 127 : ℝ) : ℂ) • pathComparisonPart n t s true =
      ∑ j ∈ Finset.univ.filter p, F j := by
    rw [pathComparisonPart, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have ht : pathSiteIsOdd j = true := (Finset.mem_filter.mp hj).2
    simp only [F, pathSiteDrive, ht, ite_true]
  have he : ((1 / s ^ 127 : ℝ) : ℂ) • pathComparisonPart n t s false =
      ∑ j ∈ Finset.univ.filter (fun j => ¬ p j), F j := by
    rw [← hEven, pathComparisonPart, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have ht := (Finset.mem_filter.mp hj).2
    simp only [F, pathSiteDrive, ht, Bool.false_eq_true, ite_false]
  rw [ho, he]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ p F

private theorem matLe_add_right_matrix {α : Type*} [Fintype α] {A B : Matrix α α ℂ}
    (h : matLe A B) (C : Matrix α α ℂ) : matLe (A + C) (B + C) := by
  intro v
  rw [rayleigh_add_matrix, rayleigh_add_matrix]
  exact add_le_add (h v) le_rfl

private theorem matLe_finset_sum_matrix {α σ : Type*} [Fintype α] (I : Finset σ)
    {A B : σ → Matrix α α ℂ} (h : ∀ j ∈ I, matLe (A j) (B j)) :
    matLe (∑ j ∈ I, A j) (∑ j ∈ I, B j) := by
  intro v
  rw [rayleigh_finset_sum, rayleigh_finset_sum]
  exact Finset.sum_le_sum (fun j hj => h j hj v)

private theorem matLe_real_smul_matrix {α : Type*} [Fintype α] {A B : Matrix α α ℂ}
    (h : matLe A B) {c : ℝ} (hc : 0 ≤ c) : matLe ((c : ℂ) • A) ((c : ℂ) • B) := by
  intro v
  rw [rayleigh_real_smul, rayleigh_real_smul]
  exact mul_le_mul_of_nonneg_left (h v) hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
private theorem pathSitePenalty_dominates (n : ℕ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    matLe (((1 / t ^ 127 : ℝ) : ℂ) • pathComparisonPart n t s true +
      ((1 / s ^ 127 : ℝ) : ℂ) • pathComparisonPart n t s false) (pathSitePenalty n t s) := by
  rw [pathComparisonPart_weighted, pathSitePenalty]
  refine matLe_finset_sum_matrix Finset.univ fun j _ => ?_
  let d := pathSiteDrive t s j
  let p := pathSitePort j
  have hd : 0 ≤ d := by unfold d pathSiteDrive; split <;> assumption
  have h := liftSite_matLe (ι := fun i => (pathSitePort i).Index) j (p.comparison_isHermitian d)
    (p.square_isHermitian d) (p.square_dominates d)
  exact matLe_real_smul_matrix h (one_div_nonneg.mpr (pow_nonneg hd 127))

theorem pathSiteHamiltonian_dominates {n : ℕ} (g : Fin (n - 1) → Fin 64 × Fin 64 → ℝ)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    matLe (((1 / t ^ 127 : ℝ) : ℂ) • pathComparisonPart n t s true +
      (((1 / s ^ 127 : ℝ) : ℂ) • pathComparisonPart n t s false + pathBondOperator g))
      (pathSiteHamiltonian t s g) := by
  have h := matLe_add_right_matrix (pathSitePenalty_dominates n ht hs) (pathBondOperator g)
  rwa [add_assoc] at h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem pathSitePenalty_compressed_norm {n : ℕ} {t s C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (p : SitePort) (u : ℝ), 0 ≤ u → u ≤ 1 →
      opNorm (matrixPullback (p.encoding u) (p.square u)) ≤ C * u ^ 128)
    (ht : 0 < t) (hts : t ≤ s) (hs₁ : s ≤ 1) :
    opNorm (matrixPullback (siteTensor (pathSiteEncoding t s)) (pathSitePenalty n t s)) ≤
      (n : ℝ) * (C * s) := by
  rw [pathSitePenalty, map_sum]
  refine (operatorNorm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, C * s := by
      refine Finset.sum_le_sum fun j _ => ?_
      let d := pathSiteDrive t s j
      let p := pathSitePort j
      have hs := ht.trans_le hts
      have hd : 0 < d := by unfold d pathSiteDrive; split <;> assumption
      have hds : d ≤ s := by unfold d pathSiteDrive; split; exact hts; exact le_rfl
      rw [map_smul, matrixPullback_liftSite _ (pathSiteEncoding_isometry t s)]
      refine (operatorNorm_smul_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (one_div_nonneg.mpr (pow_nonneg hd.le _))]
      calc
        _ ≤ (1 / d ^ 127) * (C * d ^ 128) := mul_le_mul_of_nonneg_left
          ((liftSite_norm_le (ι := fun _ : Fin n => Fin 8) j _).trans (h p d hd.le (hds.trans hs₁)))
          (one_div_nonneg.mpr (pow_nonneg hd.le _))
        _ = (1 / d ^ 127) * (d ^ 127 * (C * d)) := by
          rw [show d ^ 128 = d ^ 127 * d from pow_succ d 127]
          ring
        _ = C * d := by rw [one_div, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hd.ne'), one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left hds hC
    _ = _ := by simp

end
end QMA1D

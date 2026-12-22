import QMA1D.PathSitePenalties
import QMA1D.PathBondNorms
import QMA1D.SiteChainProjections
import QMA1D.FintypeSiteEnergy

/-! The two-sided energy estimate for the actual site path in Part I. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

attribute [local irreducible] pathSitePort pathSitePenalty pathBondOperator SitePort.comparison SitePort.square

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- The site-stage energy budget of AI-12, inside the data and auxiliary parent codes. -/
theorem exists_path_site_energy_at_cutoff (ρ : ℝ) (hρ : 0<ρ) :
    ∃ (G : ℝ) (c : ℚ), 0 < G ∧ 0 < c ∧
      ∀ (inp : HNNInput) (η : ℝ), 0 < η → η ≤ 1 →
        ∃ (k : ℕ) (g : Fin (inp.n - 1) → Fin 64 × Fin 64 → ℝ),
          let s := (1 / 2 : ℝ) ^ k
          let t := s ^ 253
          (c : ℝ) * η / (2 * (inp.n : ℝ) ^ 2) < s ∧
            s ≤ (c : ℝ) * η / (inp.n : ℝ) ^ 2 ∧
            s≤ρ ∧
            (∀ e, matrixPullback ((pathOddPort e).encoding t ⊗ₖ (pathEvenPort e).encoding s)
              (siteBondLookup (pathOddPort e) (pathEvenPort e) (g e))=pathBondTarget inp e) ∧
            (∀ e a, |g e a| ≤ G / (t ^ (2 * a.1.val) * s ^ (2 * a.2.val))) ∧
            Matrix.reindex (spinBasis 8 inp.n) (spinBasis 8 inp.n)
              (matrixPullback (siteTensor (pathSiteEncoding t s)) (pathBondOperator g)) = inp.totalHamiltonian ∧
            Emin inp.totalHamiltonian - 2 * η ≤ Emin (pathSiteHamiltonian t s g) ∧
            Emin (pathSiteHamiltonian t s g) ≤ Emin inp.totalHamiltonian + η := by
  obtain ⟨G, tBond, hG, hBondPos, _, hTables⟩ := exists_path_bond_tables_local
  obtain ⟨γ, tGap, hγ, hGapPos, _, hProj⟩ := auxSite_partial_chain_projections
  obtain ⟨CBond, hCBond, hBondNorms⟩ := path_bond_operator_norm_bounds
  obtain ⟨CL, hCL, hLocalNorm⟩ := SitePort.comparison_uniform_norm_bound
  obtain ⟨CT, hCT, hLocalTop⟩ := SitePort.square_terminal_norm_bound
  let C := max CL (max CT (max G (CBond * G)))
  let t₀ := min tBond (min tGap ρ)
  have hCL' : CL ≤ C := le_max_left _ _
  have hCT' : CT ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hG' : G ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCB' : CBond * G ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC : 0 < C := hCL.trans_le hCL'
  obtain ⟨c, hc, hDrive⟩ := exists_staggered_site_drive hC hγ (lt_min hBondPos (lt_min hGapPos hρ) : 0 < t₀)
  refine ⟨G, c, hG, hc, fun inp η hη hη₁ => ?_⟩
  obtain ⟨k, hlo, hhi, hs, hs₁, hst, htt, hMargin, hCost, hTerminal⟩ :=
    hDrive (n := inp.n) (by have := inp.hn; omega) hη hη₁
  let s := (1 / 2 : ℝ) ^ k
  let t := s ^ 253
  let a := C * (inp.n : ℝ)
  have ht : 0 < t := pow_pos hs _
  have hts : t ≤ s := by
    change s ^ 253 ≤ s
    simpa only [pow_one] using pow_le_pow_of_le_one hs.le hs₁ (show 1 ≤ 253 by decide)
  have ht₁ := hts.trans hs₁
  obtain ⟨g,hLocal,hcoeff,hExact⟩ := hTables inp t s ht (htt.trans (min_le_left _ _))
    hs (hst.trans (min_le_left _ _))
  have hSiteDrive (j : Fin inp.n) : 0 ≤ pathSiteDrive t s j ∧ pathSiteDrive t s j ≤ tGap := by
    unfold pathSiteDrive
    split
    · exact ⟨ht.le, htt.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
    · exact ⟨hs.le, hst.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  obtain ⟨hU, hZ, hUZ, hGapO, hKerO, hGapE, hKerE, hNoCross⟩ :=
    hProj pathSitePort (pathSiteDrive t s) pathSiteIsOdd hSiteDrive
  obtain ⟨hV, hVU, hV', hV'Z⟩ := hBondNorms g hG.le ht ht₁ hs hs₁ hcoeff
  let U := siteTensor (pathFirstEncoding (n := inp.n) t s)
  let Z := siteTensor (pathSecondEncoding (n := inp.n) t s)
  let Lo := pathComparisonPart inp.n t s true
  let Le := pathComparisonPart inp.n t s false
  let V := pathBondOperator g
  let H := pathSiteHamiltonian t s g
  have hUZ' : U * Z = siteTensor (pathSiteEncoding t s) := hUZ
  have hK : Emin (matrixPullback Z (matrixPullback U V)) = Emin inp.totalHamiltonian := by
    rw [matrixPullback_comp, hUZ']
    change Emin (matrixPullback (siteTensor (pathSiteEncoding t s)) (pathBondOperator g)) = _
    rw [← hExact, emin_reindex]
  have hScale (x D : ℝ) (hx : x ≤ C) (hD : 0 ≤ D) : (inp.n : ℝ) * (x / D) ≤ a / D := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)) hD
  have hLeNorm : opNorm Le ≤ a := by
    exact (pathComparisonPart_norm_le hCL.le hLocalNorm ht.le ht₁ hs.le hs₁ false).trans
      ((mul_le_mul_of_nonneg_left hCL' (Nat.cast_nonneg _)).trans_eq (mul_comm _ _))
  have hNormO : opNorm (((1 / s ^ 127 : ℝ) : ℂ) • Le + V) ≤
      a * (1 / s ^ 127 + 1 / (t ^ 126 * s ^ 126)) := by
    refine (operatorNorm_add_le _ _).trans ?_
    calc
      _ ≤ (1 / s ^ 127) * a + a / (t ^ 126 * s ^ 126) := by
        apply add_le_add _ (hV.trans (hScale G _ hG' (by positivity)))
        refine (operatorNorm_smul_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_of_nonneg (one_div_nonneg.mpr (pow_nonneg hs.le _))]
        exact mul_le_mul_of_nonneg_left hLeNorm (by positivity)
      _ = _ := by ring
  have hNormE : opNorm (matrixPullback U V) ≤ a * (1 / s ^ 126) := by
    rw [mul_one_div]
    exact hV'.trans (hScale (CBond * G) _ hCB' (by positivity))
  have hActionO : opNorm (V * U) ≤ a * (1 / (t ^ 63 * s ^ 126)) := by
    rw [mul_one_div]
    exact hVU.trans (hScale (CBond * G) _ hCB' (by positivity))
  have hActionE : opNorm (matrixPullback U V * Z) ≤ a * (1 / s ^ 63) := by
    rw [mul_one_div]
    exact hV'Z.trans (hScale (CBond * G) _ hCB' (by positivity))
  have hTop : opNorm (matrixPullback Z (matrixPullback U H) - matrixPullback Z (matrixPullback U V)) ≤ a * s := by
    rw [matrixPullback_comp, matrixPullback_comp, hUZ']
    change opNorm (matrixPullback (siteTensor (pathSiteEncoding t s)) (pathSitePenalty inp.n t s + V) -
      matrixPullback (siteTensor (pathSiteEncoding t s)) V) ≤ _
    rw [map_add, add_sub_cancel_right]
    refine (pathSitePenalty_compressed_norm hCT.le hLocalTop ht hts hs₁).trans ?_
    calc
      _ = ((inp.n : ℝ) * CT) * s := by ring
      _ ≤ a * s := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hCT' (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)) hs.le
  have ha : 0 ≤ a := mul_nonneg hC.le (Nat.cast_nonneg inp.n)
  have hResult := staggered_site_energy_budget_fintype U Z hU hZ H Lo Le V
    (s := s) (a := a) (γ := γ) (η := η) hs hs₁ ha hγ hη.le hMargin hCost hTerminal
    (pathComparisonPart_isHermitian _ _ _ true) (pathComparisonPart_isHermitian _ _ _ false)
    (pathBondOperator_isHermitian g) hKerO hKerE hGapO hGapE hNoCross
    (pathSiteHamiltonian_dominates g ht.le hs.le) hNormO hNormE hActionO hActionE hTop
  change Emin (matrixPullback Z (matrixPullback U V)) - 2 * η ≤ Emin H ∧
    Emin H ≤ Emin (matrixPullback Z (matrixPullback U V)) + η at hResult
  rw [hK] at hResult
  exact ⟨k,g,hlo,hhi,hst.trans ((min_le_right _ _).trans (min_le_right _ _)),hLocal,hcoeff,hExact,hResult⟩

theorem exists_path_site_energy :
    ∃ (G : ℝ) (c : ℚ), 0 < G ∧ 0 < c ∧
      ∀ (inp : HNNInput) (η : ℝ), 0 < η → η ≤ 1 →
        ∃ (k : ℕ) (g : Fin (inp.n - 1) → Fin 64 × Fin 64 → ℝ),
          let s := (1 / 2 : ℝ) ^ k
          let t := s ^ 253
          (c : ℝ) * η / (2 * (inp.n : ℝ) ^ 2) < s ∧
            s ≤ (c : ℝ) * η / (inp.n : ℝ) ^ 2 ∧
            (∀ e a, |g e a| ≤ G / (t ^ (2 * a.1.val) * s ^ (2 * a.2.val))) ∧
            Matrix.reindex (spinBasis 8 inp.n) (spinBasis 8 inp.n)
              (matrixPullback (siteTensor (pathSiteEncoding t s)) (pathBondOperator g)) = inp.totalHamiltonian ∧
            Emin inp.totalHamiltonian - 2 * η ≤ Emin (pathSiteHamiltonian t s g) ∧
            Emin (pathSiteHamiltonian t s g) ≤ Emin inp.totalHamiltonian + η := by
  obtain ⟨G,c,hG,hc,h⟩ := exists_path_site_energy_at_cutoff 1 zero_lt_one
  refine ⟨G,c,hG,hc,fun inp η hη hη₁ => ?_⟩
  obtain ⟨k,g,hlo,hhi,_,_,hBound,hComp,hEnergy⟩ := h inp η hη hη₁
  exact ⟨k,g,hlo,hhi,hBound,hComp,hEnergy⟩

end
end QMA1D

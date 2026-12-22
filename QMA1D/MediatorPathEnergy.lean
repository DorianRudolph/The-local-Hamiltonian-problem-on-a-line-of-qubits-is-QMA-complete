import QMA1D.MediatorPathReadout
import QMA1D.MediatorPathSupport
import QMA1D.PathSiteEnergy

/-! The central mediator energy budget for the open AI-12 path. -/

namespace QMA1D

open Matrix

noncomputable section

/-- The parameter (L_c) for the dyadic mediator drive. -/
def pathMediatorBudget (n : ℕ) (R Gtab : ℝ) : ℝ := 1 + R + (n : ℝ) * max 1 Gtab

def pathMediatorSquareSum (n : ℕ) (τ : ℝ) :
    Matrix (PathClusterCoordinates n) (PathClusterCoordinates n) ℂ :=
  mediatorLifts (Data := SpinConfig 8 n) (fun _ : Fin (n - 1) => mediatorSquare τ)

def pathMediatorReadoutSum {n : ℕ} (τ : ℝ) (u : Fin (n - 1) → Fin medD → ℝ) :
    Matrix (PathClusterCoordinates n) (PathClusterCoordinates n) ℂ :=
  mediatorLifts (Data := SpinConfig 8 n) (fun e => mediatorTableOperator τ (u e))

/-- The path Hamiltonian in the data, auxiliary, and mediator parent codes. -/
def pathMediatorHamiltonian {n : ℕ} (hn : 2 ≤ n) (t s τ : ℝ) (u : Fin (n - 1) → Fin medD → ℝ) :
    Matrix (PathClusterCoordinates n) (PathClusterCoordinates n) ℂ :=
  ((1 / τ ^ 8191 : ℝ) : ℂ) • pathMediatorSquareSum n τ +
    (pathLiftToClusters hn (pathSitePenalty n t s) + pathMediatorReadoutSum τ u)

private theorem add_div_le_of_budget {R X a v : ℝ} (hR : 0 ≤ R) (hv : 0 < v) (hv₁ : v ≤ 1)
    (ha : R + X ≤ a) : R + X / v ≤ a / v := by
  apply (le_div_iff₀ hv).mpr
  rw [add_mul, div_mul_cancel₀ _ hv.ne']
  exact (add_le_add (mul_le_of_le_one_right hR hv₁) (le_refl X)).trans ha

attribute [local irreducible] mediatorEnergyFactor mediatorReadoutRadius centralVacuumFactor centralLadder
  mediatorSquare mediatorComparison mediatorTableOperator mediatorPhysicalTable mediatorClusterEncoding
  pathSitePenalty pathBondOperator

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
/-- The central mediator budget of AI-12, with the physical readout witnesses and the dyadic drive. -/
theorem exists_path_mediator_energy_with_readout :
    ∃ (C : ℝ) (c : ℚ), 0 < C ∧ 0 < c ∧
    ∀ {n : ℕ} (hn : 2 ≤ n) {t s G R η : ℝ},
      0 < t → t ≤ 1 → 0 < s → s ≤ 1 → 0 ≤ G →
      (∑ i : Fin n, opNorm (pathWeightedSiteSquare t s i)) ≤ R → 0 < η → η ≤ 1 →
      ∀ g : Fin (n - 1) → Fin 64 × Fin 64 → ℝ,
      (∀ e a, |g e a| ≤ G / (t ^ (2 * a.1.val) * s ^ (2 * a.2.val))) →
        ∃ (k : ℕ) (u : Fin (n - 1) → Fin medD → ℝ),
          let τ := (1 / 2 : ℝ) ^ k
          let Gtab := G / (t ^ 126 * s ^ 126)
          let r := pathMediatorBudget n R Gtab
          (c : ℝ) * η / (2 * r ^ 2) < τ ∧ τ ≤ (c : ℝ) * η / r ^ 2 ∧
          τ^2≤mediatorReadoutRadius ∧
          (∀ e, centralExpectedTable (centralLadder medD) mediatorRatio (mediatorDrive τ) (τ^2) (u e)=
            pathMediatorReadout g e) ∧
          (∀ e, tableSup (u e)≤mediatorReadoutNormFactor*tableSup (pathMediatorReadout g e)) ∧
          (∀ e, Matrix.reindex mediatorSectorIndex mediatorSectorIndex
            (mediatorClusterEncodingᴴ * mediatorPhysicalTable τ (u e) * mediatorClusterEncoding) =
              mediatorTableOperator τ (u e)) ∧
          (∀ e, opNorm (mediatorPhysicalTable τ (u e)) ≤ C * Gtab / τ ^ mStar) ∧
          Emin (pathSiteHamiltonian t s g) - 2 * η ≤ Emin (pathMediatorHamiltonian hn t s τ u) ∧
          Emin (pathMediatorHamiltonian hn t s τ u) ≤ Emin (pathSiteHamiltonian t s g) + 2 * η := by
  obtain ⟨CT, hCT, hSyn⟩ := pathMediatorLifts_synthesis_with_readout
  obtain ⟨γ, hγ, hGap⟩ := mediatorCode_uniformGap
  let CB := 6 * Real.sqrt (centralVacuumFactor medD (centralLadder medD) 18)
  let C := 1 + CT + CB + |mediatorEnergyFactor|
  have hCB : 0 ≤ CB := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hC : 0 < C := by dsimp only [C]; linarith only [hCT, hCB, abs_nonneg mediatorEnergyFactor]
  have hCCB : CB ≤ C := by dsimp only [C]; linarith only [hCT, abs_nonneg mediatorEnergyFactor]
  have hCE : |mediatorEnergyFactor| ≤ C := by dsimp only [C]; linarith only [hCT, hCB]
  let τ₀ := min mediatorReadoutRadius (γ / 35)
  have hτ₀ : 0 < τ₀ := lt_min mediatorReadoutRadius_pos (div_pos hγ (by norm_num))
  obtain ⟨c, hc, hScale⟩ := exists_dyadic_energy_scale hC hγ hτ₀
  refine ⟨CT, c, hCT, hc, fun {n} hn {t s G R η} ht ht₁ hs hs₁ hG hR hη hη₁ g hg => ?_⟩
  let Gtab := G / (t ^ 126 * s ^ 126)
  let r := pathMediatorBudget n R Gtab
  let N : ℝ := ((n - 1 : ℕ) : ℝ)
  let a := C * r
  have hR₀ : 0 ≤ R := (Finset.sum_nonneg fun i _ =>
    operatorNorm_nonneg (pathWeightedSiteSquare t s i)).trans hR
  have hGtab : 0 ≤ Gtab := by dsimp only [Gtab]; positivity
  have hNa : N ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
  have hN₀ : 0 ≤ N := Nat.cast_nonneg _
  have hMax : 0 ≤ max 1 Gtab := zero_le_one.trans (le_max_left _ _)
  have hRest : 0 ≤ (n : ℝ) * max 1 Gtab := mul_nonneg (Nat.cast_nonneg _) hMax
  have hr : 1 ≤ r := by dsimp only [r, pathMediatorBudget]; linarith only [hR₀, hRest]
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have hRr : R ≤ r := by dsimp only [r, pathMediatorBudget]; linarith only [hRest]
  have hNr : N ≤ r := by
    refine hNa.trans ?_
    have h := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) n) (le_max_left 1 Gtab)
    dsimp only [r, pathMediatorBudget]
    linarith only [h, hR₀]
  have hGr : N * Gtab ≤ r := by
    refine (mul_le_mul hNa (le_max_right 1 Gtab) hGtab (Nat.cast_nonneg _)).trans ?_
    dsimp only [r, pathMediatorBudget]
    linarith only [hR₀]
  have hSize : R + N * (CT * Gtab) ≤ a := by
    calc
      _ = R + CT * (N * Gtab) := by ring
      _ ≤ r + CT * r := add_le_add hRr (mul_le_mul_of_nonneg_left hGr hCT.le)
      _ = (1 + CT) * r := by ring
      _ ≤ a := mul_le_mul_of_nonneg_right (by
        dsimp only [C]
        linarith only [hCB, abs_nonneg mediatorEnergyFactor]) hr₀
  obtain ⟨k, hlo, hhi, hτ, hτ₁, hτsmall, hMargin, hError, hSmall⟩ := hScale hr hη hη₁
  let τ := (1 / 2 : ℝ) ^ k
  have hRadius : τ ^ 2 ≤ mediatorReadoutRadius := by
    rw [sq]
    exact (mul_le_of_le_one_right hτ.le hτ₁).trans (hτsmall.trans (min_le_left _ _))
  obtain ⟨u, hEq, hBound, hPhys, hPhysNorm, hComp, hAH, hAN, hAW⟩ :=
    hSyn hn (τ := τ) hτ hRadius ht ht₁ hs hs₁ hG g hg
  refine ⟨k, u, hlo, hhi, hRadius, hEq, hBound, hPhys, hPhysNorm, ?_⟩
  let W := mediatorProductCode (Data := SpinConfig 8 n) (E := Fin (n - 1)) τ
  let L := mediatorLifts (Data := SpinConfig 8 n) (fun _ : Fin (n - 1) => mediatorComparison τ)
  let S := pathMediatorSquareSum n τ
  let A := pathMediatorReadoutSum τ u
  let P := pathLiftToClusters hn (pathSitePenalty n t s)
  let H₀ := Matrix.reindex (pathGroupedSiteEquiv hn) (pathGroupedSiteEquiv hn) (pathSiteHamiltonian t s g)
  have hW : Wᴴ * W = 1 :=
    siteTensor_isometry _ (mediatorFactorCode_isometry (Data := SpinConfig 8 n) τ)
  have hP : opNorm P ≤ R :=
    (pathLiftToClusters_norm_le hn _).trans ((pathSitePenalty_norm_le t s).trans hR)
  have hPW : opNorm (P * W) ≤ R :=
    (operatorNorm_mul_le _ _).trans ((mul_le_of_le_one_right (operatorNorm_nonneg P)
      (operatorNorm_isometry_le_one W hW)).trans hP)
  have hL : L.IsHermitian := mediatorLifts_isHermitian _ (fun _ => mediatorComparison_isHermitian τ)
  have hPS : (P + A).IsHermitian := (pathLiftToClusters_isHermitian hn (pathSitePenalty_isHermitian n t s)).add hAH
  obtain ⟨hgap, hker⟩ := mediatorLifts_gap_of_cluster_gap (Data := SpinConfig 8 n) (E := Fin (n - 1))
    τ γ hγ.le (hGap τ hτ.le (hτsmall.trans (min_le_right _ _)))
  have hdom : matLe L S := mediatorLifts_matLe _ _ (fun _ => mediatorComparison_isHermitian τ)
    (fun _ => mediatorSquare_isHermitian τ) (fun _ => mediatorComparison_le_square τ)
  have hScaleNorm (k : ℕ) : R + N * ((CT * Gtab) / τ ^ k) ≤ a / τ ^ k := by
    rw [← mul_div_assoc]
    exact add_div_le_of_budget hR₀ (pow_pos hτ k) (pow_le_one₀ hτ.le hτ₁) hSize
  have hNfull : opNorm (P + A) ≤ a / τ ^ 8190 :=
    (operatorNorm_add_le _ _).trans ((add_le_add hP hAN).trans (hScaleNorm 8190))
  have hNact : opNorm ((P + A) * W) ≤ a / τ ^ 4095 := by
    rw [Matrix.add_mul]
    exact (operatorNorm_add_le _ _).trans ((add_le_add hPW hAW).trans (hScaleNorm 4095))
  have hTop : opNorm (matrixPullback W S) ≤ a * τ ^ 8192 := by
    have h := mediatorLifts_terminal_norm (Data := SpinConfig 8 n) (E := Fin (n - 1)) τ hτ.le hτ₁
    rw [Fintype.card_fin] at h
    refine h.trans ?_
    calc
      N * (mediatorEnergyFactor * τ ^ 8192) = (N * mediatorEnergyFactor) * τ ^ 8192 := by ring
      _ ≤ a * τ ^ 8192 := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hτ.le _)
        calc
          _ ≤ N * |mediatorEnergyFactor| := mul_le_mul_of_nonneg_left (le_abs_self _) hN₀
          _ = |mediatorEnergyFactor| * N := mul_comm _ _
          _ ≤ a := mul_le_mul hCE hNr hN₀ hC.le
  have hDist : opNorm (matrixPullback W (P + A) - H₀) ≤ a * τ := by
    refine (pathMediatorPerturbation_compression_sub_norm_le hn t s τ hτ.le hτ₁ g A hComp).trans ?_
    change CB * τ * (∑ i : Fin n, opNorm (pathWeightedSiteSquare t s i)) ≤ a * τ
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hCCB (hR.trans hRr)
      (Finset.sum_nonneg fun i _ => operatorNorm_nonneg (pathWeightedSiteSquare t s i)) hC.le) hτ.le
  have hE := mediator_stage_energy_bounds_fintype W hW L S (P + A) H₀ hτ hγ hη.le hMargin hError hSmall
    hL hPS hker hgap hdom hNfull hNact hTop hDist
  change Emin H₀ - 2 * η ≤ Emin (pathMediatorHamiltonian hn t s τ u) ∧
    Emin (pathMediatorHamiltonian hn t s τ u) ≤ Emin H₀ + 2 * η at hE
  simpa only [H₀, emin_reindex] using hE

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem exists_path_mediator_energy :
    ∃ (C : ℝ) (c : ℚ), 0 < C ∧ 0 < c ∧
    ∀ {n : ℕ} (hn : 2 ≤ n) {t s G R η : ℝ},
      0 < t → t ≤ 1 → 0 < s → s ≤ 1 → 0 ≤ G →
      (∑ i : Fin n, opNorm (pathWeightedSiteSquare t s i)) ≤ R → 0 < η → η ≤ 1 →
      ∀ g : Fin (n - 1) → Fin 64 × Fin 64 → ℝ,
      (∀ e a, |g e a| ≤ G / (t ^ (2 * a.1.val) * s ^ (2 * a.2.val))) →
        ∃ (k : ℕ) (u : Fin (n - 1) → Fin medD → ℝ),
          let τ := (1 / 2 : ℝ) ^ k
          let Gtab := G / (t ^ 126 * s ^ 126)
          let r := pathMediatorBudget n R Gtab
          (c : ℝ) * η / (2 * r ^ 2) < τ ∧ τ ≤ (c : ℝ) * η / r ^ 2 ∧
          (∀ e, Matrix.reindex mediatorSectorIndex mediatorSectorIndex
            (mediatorClusterEncodingᴴ * mediatorPhysicalTable τ (u e) * mediatorClusterEncoding) =
              mediatorTableOperator τ (u e)) ∧
          (∀ e, opNorm (mediatorPhysicalTable τ (u e)) ≤ C * Gtab / τ ^ mStar) ∧
          Emin (pathSiteHamiltonian t s g) - 2 * η ≤ Emin (pathMediatorHamiltonian hn t s τ u) ∧
          Emin (pathMediatorHamiltonian hn t s τ u) ≤ Emin (pathSiteHamiltonian t s g) + 2 * η := by
  obtain ⟨C,c,hC,hc,h⟩ := exists_path_mediator_energy_with_readout
  refine ⟨C,c,hC,hc,?_⟩
  intro n hn t s G R η ht ht₁ hs hs₁ hG hR hη hη₁ g hg
  obtain ⟨k,u,hl,hr,_,_,_,hu⟩ := h hn ht ht₁ hs hs₁ hG hR hη hη₁ g hg
  exact ⟨k,u,hl,hr,hu⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
set_option linter.constructorNameAsVariable false in
/-- The combined site and central mediator estimate before the physical parent projection. -/
theorem exists_path_parent_code_energy :
    ∃ (G Csite Cread cSite cMed : ℚ), 0 < G ∧ 0 < Csite ∧ 0 < Cread ∧ 0 < cSite ∧ 0 < cMed ∧
    ∀ (inp : HNNInput) {η : ℝ}, 0 < η → η ≤ 1 → ∀ {Cparent : ℚ}, Csite ≤ Cparent →
      ∃ (k j : ℕ) (g : Fin (inp.n - 1) → Fin 64 × Fin 64 → ℝ)
        (u : Fin (inp.n - 1) → Fin medD → ℝ),
        let s := (1 / 2 : ℝ) ^ k
        let t := s ^ 253
        let τ := (1 / 2 : ℝ) ^ j
        let R := (inp.n : ℝ) * ((Cparent : ℝ) / t ^ 127)
        let Gtab := (G : ℝ) / (t ^ 126 * s ^ 126)
        let r := pathMediatorBudget inp.n R Gtab
        (cSite : ℝ) * η / (2 * (inp.n : ℝ) ^ 2) < s ∧
        s ≤ (cSite : ℝ) * η / (inp.n : ℝ) ^ 2 ∧
        (cMed : ℝ) * η / (2 * r ^ 2) < τ ∧ τ ≤ (cMed : ℝ) * η / r ^ 2 ∧
        (∀ e a, |g e a| ≤ (G : ℝ) / (t ^ (2 * a.1.val) * s ^ (2 * a.2.val))) ∧
        (∀ e, Matrix.reindex mediatorSectorIndex mediatorSectorIndex
          (mediatorClusterEncodingᴴ * mediatorPhysicalTable τ (u e) * mediatorClusterEncoding) =
            mediatorTableOperator τ (u e)) ∧
        (∀ e, opNorm (mediatorPhysicalTable τ (u e)) ≤ (Cread : ℝ) * Gtab / τ ^ mStar) ∧
        Emin inp.totalHamiltonian - 4 * η ≤ Emin (pathMediatorHamiltonian inp.hn t s τ u) ∧
        Emin (pathMediatorHamiltonian inp.hn t s τ u) ≤ Emin inp.totalHamiltonian + 3 * η := by
  obtain ⟨G₀, cSite, hG₀, hcSite, hSite⟩ := exists_path_site_energy
  obtain ⟨Cs, hCs, hSquares⟩ := SitePort.square_uniform_norm_bound
  obtain ⟨CT, cMed, hCT, hcMed, hMed⟩ := exists_path_mediator_energy
  obtain ⟨G, hG⟩ := exists_rat_gt G₀
  obtain ⟨Csite, hCsite⟩ := exists_rat_gt Cs
  obtain ⟨Cread, hCread⟩ := exists_rat_gt CT
  have hGpos : 0 < (G : ℝ) := hG₀.trans hG
  have hSitePos : 0 < (Csite : ℝ) := hCs.trans hCsite
  have hReadPos : 0 < (Cread : ℝ) := hCT.trans hCread
  refine ⟨G, Csite, Cread, cSite, cMed, by exact_mod_cast hGpos, by exact_mod_cast hSitePos,
    by exact_mod_cast hReadPos, hcSite, hcMed, fun inp {η} hη hη₁ {Cparent} hParent => ?_⟩
  obtain ⟨k, g, hslo, hshi, hg, _, hSiteLo, hSiteHi⟩ := hSite inp η hη hη₁
  let s := (1 / 2 : ℝ) ^ k
  let t := s ^ 253
  let R := (inp.n : ℝ) * ((Cparent : ℝ) / t ^ 127)
  let Gtab := (G : ℝ) / (t ^ 126 * s ^ 126)
  have hs : 0 < s := pow_pos (by norm_num) _
  have hs₁ : s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ht : 0 < t := pow_pos hs _
  have hts : t ≤ s := by
    simpa only [t, pow_one] using pow_le_pow_of_le_one hs.le hs₁ (show 1 ≤ 253 by decide)
  have hParent' : (Csite : ℝ) ≤ (Cparent : ℝ) := by exact_mod_cast hParent
  have hCs' : Cs ≤ (Cparent : ℝ) := hCsite.le.trans hParent'
  have hR : (∑ i : Fin inp.n, opNorm (pathWeightedSiteSquare t s i)) ≤ R :=
    pathWeightedSiteSquare_norm_sum_le ht hts hs₁ (hCs.le.trans hCs') fun p u hu hu₁ =>
      (hSquares p u hu hu₁).trans hCs'
  have hg' (e : Fin (inp.n - 1)) (a : Fin 64 × Fin 64) :
      |g e a| ≤ (G : ℝ) / (t ^ (2 * a.1.val) * s ^ (2 * a.2.val)) :=
    (hg e a).trans (div_le_div_of_nonneg_right hG.le (by positivity))
  obtain ⟨j, u, hτlo, hτhi, hPhys, hNorm, hMedLo, hMedHi⟩ :=
    hMed inp.hn ht (hts.trans hs₁) hs hs₁ hGpos.le hR hη hη₁ g hg'
  let τ := (1 / 2 : ℝ) ^ j
  refine ⟨k, j, g, u, hslo, hshi, hτlo, hτhi, hg', hPhys, ?_, ?_, ?_⟩
  · intro e
    have hGtab : 0 ≤ Gtab := by dsimp only [Gtab]; positivity
    have hτ : 0 ≤ τ := pow_nonneg (by norm_num) _
    exact (hNorm e).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCread.le hGtab) (pow_nonneg hτ _))
  · linarith only [hSiteLo, hMedLo]
  · linarith only [hSiteHi, hMedHi]

end
end QMA1D

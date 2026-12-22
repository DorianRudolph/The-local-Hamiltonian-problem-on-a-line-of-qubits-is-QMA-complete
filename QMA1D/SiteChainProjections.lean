import QMA1D.PartialSiteCompression
import QMA1D.SiteChainGap

/-! Instantiate the two projection codes and their spectral conditions for the AI-12 sites. -/

namespace QMA1D

open Matrix

private theorem siteTensor_in_selected_range {σ : Type*} [Fintype σ] [DecidableEq σ]
    {ι κ : σ → Type*} [∀ j, Fintype (ι j)] [∀ j, Fintype (κ j)]
    [∀ j, DecidableEq (ι j)] [∀ j, DecidableEq (κ j)] (s : Finset σ)
    (W : ∀ j, Matrix (ι j) (κ j) ℂ) (hW : ∀ j, (W j)ᴴ * W j = 1) :
    selectedSiteProjector s (fun j => W j * (W j)ᴴ) * siteTensor W = siteTensor W := by
  rw [selectedSiteProjector, siteTensor_mul]
  congr 1
  funext j
  by_cases hj : j ∈ s
  · rw [ite_eq_left hj, Matrix.mul_assoc, hW, Matrix.mul_one]
  · rw [ite_eq_right hj, Matrix.one_mul]

private theorem matrixPullback_zero_of_annihilates_projector {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq β] (W : Matrix α β ℂ) (hW : Wᴴ * W = 1)
    (L : Matrix α α ℂ) (hL : L * (W * Wᴴ) = 0) : matrixPullback W L = 0 := by
  have h : L * W = 0 := by
    calc
      _ = (L * (W * Wᴴ)) * W := by simp only [Matrix.mul_assoc, hW, Matrix.mul_one]
      _ = _ := by rw [hL, Matrix.zero_mul]
  change Wᴴ * L * W = 0
  rw [Matrix.mul_assoc, h, Matrix.mul_zero]

/-- The two product isometries meet the gap, annihilation and off-diagonal conditions for KKR. -/
theorem auxSite_partial_chain_projections :
    ∃ (γ t₀ : ℝ), 0 < γ ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧
      ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (p : σ → SitePort) (t : σ → ℝ)
        (selected : σ → Bool), (∀ j, 0 ≤ t j ∧ t j ≤ t₀) →
        let W := fun j => (p j).encoding (t j)
        let U := siteTensor (fun j => partialSiteFirst (W j) (selected j))
        let Z := siteTensor (fun j => partialSiteSecond (W j) (selected j))
        let Lo := ∑ j ∈ Finset.univ.filter (fun j => selected j = true), liftSite j ((p j).comparison (t j))
        let Le := ∑ j ∈ Finset.univ.filter (fun j => selected j = false), liftSite j ((p j).comparison (t j))
        Uᴴ * U = 1 ∧ Zᴴ * Z = 1 ∧ U * Z = siteTensor W ∧
          matLe ((γ : ℂ) • (1 - U * Uᴴ)) Lo ∧ matrixPullback U Lo = 0 ∧
          matLe ((γ : ℂ) • (1 - Z * Zᴴ)) (matrixPullback U Le) ∧
          matrixPullback Z (matrixPullback U Le) = 0 ∧
          (1 - U * Uᴴ) * (Le * U) = 0 := by
  obtain ⟨γ, t₀, hγ, ht₀, ht₁, hSite⟩ := auxSite_selected_chain_gap
  refine ⟨γ, t₀, hγ, ht₀, ht₁, fun {σ} _ _ p t selected ht => ?_⟩
  let W := fun j => (p j).encoding (t j)
  let U := siteTensor (fun j => partialSiteFirst (W j) (selected j))
  let Z := siteTensor (fun j => partialSiteSecond (W j) (selected j))
  let sO := Finset.univ.filter (fun j => selected j = true)
  let sE := Finset.univ.filter (fun j => selected j = false)
  let Lo := ∑ j ∈ sO, liftSite j ((p j).comparison (t j))
  let Le := ∑ j ∈ sE, liftSite j ((p j).comparison (t j))
  let Pe := selectedSiteProjector sE (fun j => W j * (W j)ᴴ)
  have hW (j : σ) : (W j)ᴴ * W j = 1 := (p j).encoding_isometry (t j)
  have hU : Uᴴ * U = 1 := siteTensor_isometry _ (fun j => partialSiteFirst_isometry _ (hW j) _)
  have hZ : Zᴴ * Z = 1 := siteTensor_isometry _ (fun j => partialSiteSecond_isometry _ (hW j) _)
  have hUZ : U * Z = siteTensor W := partialSiteTensors_mul W selected
  obtain ⟨hGapO, hAnnO, _⟩ := hSite p t sO (fun j _ => ht j)
  obtain ⟨hGapE, hAnnE, _⟩ := hSite p t sE (fun j _ => ht j)
  have hProj := partialSiteTensor_projector W selected
  have hFullE : Le * siteTensor W = 0 := by
    have hPe : Pe * siteTensor W = siteTensor W := siteTensor_in_selected_range sE W hW
    calc
      _ = (Le * Pe) * siteTensor W := by rw [Matrix.mul_assoc, hPe]
      _ = _ := by rw [show Le * Pe = 0 from hAnnE, Matrix.zero_mul]
  refine ⟨hU, hZ, hUZ, ?_, ?_, ?_, ?_, ?_⟩
  · change matLe ((γ : ℂ) • (1 - U * Uᴴ)) Lo
    rw [hProj]
    exact hGapO
  · apply matrixPullback_zero_of_annihilates_projector U hU Lo
    rw [hProj]
    exact hAnnO
  · exact partialSiteTensor_complement_gap W hW selected Le γ hGapE
  · change Zᴴ * (Uᴴ * Le * U) * Z = 0
    calc
      _ = (U * Z)ᴴ * (Le * (U * Z)) := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hUZ, hFullE, Matrix.mul_zero]
  · exact partialSiteTensor_complement_offdiag W hW selected sE _ (fun j hj => (Finset.mem_filter.mp hj).2)

end QMA1D

import QMA1D.PathGeometry
import QMA1D.SiteProductGap
import QMA1D.PartialSiteCompression
import QMA1D.SitePenaltyBounds
import QMA1D.FintypeSiteEnergy
import QMA1D.MediatorPathCoordinates

/-! The data, mediator, and auxiliary physical parent blocks of the open path. -/

namespace QMA1D

open Matrix
open scoped ComplexOrder MatrixOrder

noncomputable section

/-- A data block, a mediator block, or one of the two auxiliaries of an edge. -/
abbrev PathParentBlock (n : ℕ) := Fin n ⊕ (Fin (n - 1) ⊕ (Fin (n - 1) × Bool))

abbrev pathParentBlockLength {n : ℕ} : PathParentBlock n → ℕ
  | .inl _ => 7
  | .inr (.inl _) => medD
  | .inr (.inr _) => 63

theorem pathParentBlockLength_sum (n : ℕ) : ∑ b : PathParentBlock n, pathParentBlockLength b = nPath n := by
  simp only [Fintype.sum_sum_type, pathParentBlockLength,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, nPath]
  ring

abbrev PathPhysicalConfig (n : ℕ) := ∀ b : PathParentBlock n, Fin (2 ^ pathParentBlockLength b)
abbrev PathParentConfig (n : ℕ) := ∀ b : PathParentBlock n, Fin (pathParentBlockLength b + 1)

theorem pathPhysicalConfig_card (n : ℕ) : Fintype.card (PathPhysicalConfig n) = 2 ^ nPath n := by
  simp only [PathPhysicalConfig, Fintype.card_pi, Fintype.card_fin, Finset.prod_pow_eq_pow_sum,
    pathParentBlockLength_sum]

private def pathParentSector {n : ℕ} (x : PathParentConfig n) (e : Fin (n - 1)) :
    (Fin 64 × Fin 64) × Fin (medD + 1) :=
  ((x (.inr (.inr (e, false))), x (.inr (.inr (e, true)))), x (.inr (.inl e)))

set_option maxRecDepth 8192 in
/-- Regroup the parent-code product into the data register and disjoint mediator clusters. -/
def pathParentToClusters (n : ℕ) : PathParentConfig n ≃ PathClusterCoordinates n where
  toFun x
    | none => fun i => x (.inl i)
    | some e => mediatorSectorIndex (pathParentSector x e)
  invFun y
    | .inl i => y none i
    | .inr (.inl e) => (mediatorSectorIndex.symm (y (some e))).2
    | .inr (.inr (e, false)) => (mediatorSectorIndex.symm (y (some e))).1.1
    | .inr (.inr (e, true)) => (mediatorSectorIndex.symm (y (some e))).1.2
  left_inv x := by
    funext j
    rcases j with i | e | ⟨e, _ | _⟩
    · rfl
    · change (mediatorSectorIndex.symm (mediatorSectorIndex (pathParentSector x e))).2 = _
      rw [Equiv.symm_apply_apply]
      rfl
    · change (mediatorSectorIndex.symm (mediatorSectorIndex (pathParentSector x e))).1.1 = _
      rw [Equiv.symm_apply_apply]
      rfl
    · change (mediatorSectorIndex.symm (mediatorSectorIndex (pathParentSector x e))).1.2 = _
      rw [Equiv.symm_apply_apply]
      rfl
  right_inv y := by
    funext j
    cases j with
    | none => rfl
    | some e =>
      let p := mediatorSectorIndex.symm (y (some e))
      change mediatorSectorIndex ((p.1.1, p.1.2), p.2) = y (some e)
      exact mediatorSectorIndex.apply_symm_apply _

theorem pathParentToClusters_none {n : ℕ} (x : PathParentConfig n) :
    pathParentToClusters n x none = fun i => x (.inl i) := rfl

theorem pathParentToClusters_some {n : ℕ} (x : PathParentConfig n) (e : Fin (n - 1)) :
    pathParentToClusters n x (some e) =
      mediatorSectorIndex ((x (.inr (.inr (e, false))), x (.inr (.inr (e, true)))), x (.inr (.inl e))) := rfl


/-- Split the parent-code product into the original site labels and mediator rungs. -/
def pathParentToSites {n : ℕ} (hn : 2 ≤ n) : PathParentConfig n ≃ PathSiteConfig n × PathMediatorRungs n :=
  (pathParentToClusters n).trans (pathClusterEquiv hn).symm

theorem pathParentToSites_symm_data {n : ℕ} (hn : 2 ≤ n) (x : PathSiteConfig n) (r : PathMediatorRungs n)
    (i : Fin n) : (pathParentToSites hn).symm (x, r) (.inl i) = (pathSitePort i).coordinateData (x i) := by
  change pathClusterEquiv hn (x, r) none i = _
  rw [pathClusterEquiv_none, pathGroupedSiteEquiv_none]

set_option maxRecDepth 8192 in
theorem pathParentToSites_symm_mediator {n : ℕ} (hn : 2 ≤ n) (x : PathSiteConfig n)
    (r : PathMediatorRungs n) (e : Fin (n - 1)) :
    (pathParentToSites hn).symm (x, r) (.inr (.inl e)) = r e := by
  change (mediatorSectorIndex.symm (pathClusterEquiv hn (x, r) (some e))).2 = _
  rw [pathClusterEquiv_some, Equiv.symm_apply_apply]

set_option maxRecDepth 8192 in
theorem pathParentToSites_symm_auxLeft {n : ℕ} (hn : 2 ≤ n) (x : PathSiteConfig n)
    (r : PathMediatorRungs n) (e : Fin (n - 1)) :
    (pathParentToSites hn).symm (x, r) (.inr (.inr (e, false))) =
      (pathSitePort (bondLeft e)).coordinateAux true (x (bondLeft e)) := by
  change (mediatorSectorIndex.symm (pathClusterEquiv hn (x, r) (some e))).1.1 = _
  rw [pathClusterEquiv_some, Equiv.symm_apply_apply]
  rfl

set_option maxRecDepth 8192 in
theorem pathParentToSites_symm_auxRight {n : ℕ} (hn : 2 ≤ n) (x : PathSiteConfig n)
    (r : PathMediatorRungs n) (e : Fin (n - 1)) :
    (pathParentToSites hn).symm (x, r) (.inr (.inr (e, true))) =
      (pathSitePort (bondRight e)).coordinateAux false (x (bondRight e)) := by
  change (mediatorSectorIndex.symm (pathClusterEquiv hn (x, r) (some e))).1.2 = _
  rw [pathClusterEquiv_some, Equiv.symm_apply_apply]
  rfl

attribute [local irreducible] W_aux W_data weightedChainXYZ weightedParentGap γ_data medWeights auxWeights

/-- The parent chain of a single physical block, in its own qubit order. -/
def pathParentBlockChain {n : ℕ} : (b : PathParentBlock n) → XYZChain (pathParentBlockLength b)
  | .inl _ => dataParentChain
  | .inr (.inl _) => weightedChainXYZ medD medWeights
  | .inr (.inr _) => weightedChainXYZ 63 auxWeights

def pathParentBlockCode {n : ℕ} :
    (b : PathParentBlock n) → Isometry (2 ^ pathParentBlockLength b) (pathParentBlockLength b + 1)
  | .inl _ => W_data
  | .inr (.inl _) => W_aux medWeights medWeights_spec.1
  | .inr (.inr _) => W_aux auxWeights auxWeights_pos

def pathParentEncoding (n : ℕ) : Matrix (PathPhysicalConfig n) (PathParentConfig n) ℂ :=
  siteTensor (fun b => (pathParentBlockCode b).mat)

def pathParentHamiltonian (n : ℕ) : Matrix (PathPhysicalConfig n) (PathPhysicalConfig n) ℂ :=
  ∑ b : PathParentBlock n, liftSite b (pathParentBlockChain b).toMatrix

theorem pathParentEncoding_isometry (n : ℕ) : (pathParentEncoding n)ᴴ * pathParentEncoding n = 1 :=
  siteTensor_isometry _ (fun b => (pathParentBlockCode b).is_iso)

theorem pathParentHamiltonian_isHermitian (n : ℕ) : (pathParentHamiltonian n).IsHermitian := by
  unfold pathParentHamiltonian
  apply isSelfAdjoint_sum
  intro b _
  exact liftSite_isHermitian b (pathParentBlockChain b).toMatrix_isHermitian

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 8192 in
theorem pathParentBlock_annihilates {n : ℕ} (b : PathParentBlock n) :
    (pathParentBlockChain b).toMatrix * (pathParentBlockCode b).mat = 0 := by
  rcases b with _ | _ | _
  · exact dataParent_annihilates_data
  · change (weightedChainXYZ medD medWeights).toMatrix * (W_aux medWeights medWeights_spec.1).mat = 0
    rw [weightedChainXYZ_toMatrix (q := medD) medWeights medWeights_spec.1]
    exact weightedParent_annihilates medWeights medWeights_spec.1
  · change (weightedChainXYZ 63 auxWeights).toMatrix * (W_aux auxWeights auxWeights_pos).mat = 0
    rw [weightedChainXYZ_toMatrix auxWeights auxWeights_pos]
    exact weightedParent_annihilates auxWeights auxWeights_pos

/-- One positive gap for all of the fixed parent block sizes. -/
def pathParentGap : ℝ := min γ_data (min (weightedParentGap medWeights) (weightedParentGap auxWeights))

set_option maxRecDepth 8192 in
theorem pathParentGap_pos : 0 < pathParentGap := by
  have hm : 0 < weightedParentGap medWeights :=
    weightedParentGap_pos (q := medD) (w := medWeights) (by decide) medWeights_spec.1
  have ha : 0 < weightedParentGap auxWeights :=
    weightedParentGap_pos (q := 63) (w := auxWeights) (by decide) auxWeights_pos
  exact lt_min γ_data_pos (lt_min hm ha)

private theorem decrease_parent_gap {D d : ℕ} (W : Isometry D d) (H : Matrix (Fin D) (Fin D) ℂ)
    {γ γ' : ℝ} (hγ : γ ≤ γ') (hGap : matLe ((γ' : ℂ) • W.perpProj) H) :
    matLe ((γ : ℂ) • W.perpProj) H := by
  intro v
  have hv : 0 ≤ rayleigh W.perpProj v := by
    rw [rayleigh_perpProj_eq]
    exact vecNormSq_nonneg _
  rw [rayleigh_real_smul]
  exact (mul_le_mul_of_nonneg_right hγ hv).trans (by simpa only [rayleigh_real_smul] using hGap v)

set_option maxRecDepth 8192 in
private theorem pathParentBlock_gap {n : ℕ} (b : PathParentBlock n) :
    matLe ((pathParentGap : ℂ) • (pathParentBlockCode b).perpProj) (pathParentBlockChain b).toMatrix := by
  rcases b with _ | _ | _
  · exact decrease_parent_gap W_data _ (min_le_left _ _) dataParent_kernel.2
  · exact decrease_parent_gap (W_aux medWeights medWeights_spec.1) _
      ((min_le_right _ _).trans (min_le_left _ _)) medParent_gap
  · exact decrease_parent_gap (W_aux auxWeights auxWeights_pos) _
      ((min_le_right _ _).trans (min_le_right _ _)) auxParent_gap

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
/-- The physical parent sum annihilates its product code and has a size-independent gap above it. -/
theorem pathParentHamiltonian_gap (n : ℕ) :
    let W := pathParentEncoding n
    let H := pathParentHamiltonian n
    matLe ((pathParentGap : ℂ) • (1 - W * Wᴴ)) H ∧ matrixPullback W H = 0 := by
  intro W H
  let F (b : PathParentBlock n) := (pathParentBlockCode b).mat
  let P (b : PathParentBlock n) := F b * (F b)ᴴ
  have hP (b : PathParentBlock n) : (P b).IsHermitian := by
    change (F b * (F b)ᴴ)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hPP (b : PathParentBlock n) : P b * P b = P b := by
    have hF : (F b)ᴴ * F b = 1 := (pathParentBlockCode b).is_iso
    change (F b * (F b)ᴴ) * (F b * (F b)ᴴ) = _
    rw [← Matrix.mul_assoc (F b * (F b)ᴴ) (F b) (F b)ᴴ, Matrix.mul_assoc (F b) (F b)ᴴ (F b), hF,
      Matrix.mul_one]
  have hproj : selectedSiteProjector Finset.univ P = W * Wᴴ := by
    simp only [selectedSiteProjector, Finset.mem_univ, ite_true, W, pathParentEncoding, siteTensor_conjTranspose,
      siteTensor_mul, P, F]
  constructor
  · have hLocal (b : PathParentBlock n) :
        ((pathParentBlockChain b).toMatrix - (pathParentGap : ℂ) • (1 - P b)).PosSemidef :=
      posSemidef_sub_of_matLe ((Matrix.isHermitian_one.sub (hP b)).smul (Complex.conj_ofReal _))
        (pathParentBlockChain b).toMatrix_isHermitian (pathParentBlock_gap b)
    have h := sitePenalty_gap (Finset.univ : Finset (PathParentBlock n))
      (fun b => (pathParentBlockChain b).toMatrix) P pathParentGap_pos.le hP hPP (fun b _ => hLocal b)
    rw [hproj] at h
    exact h
  · change matrixPullback (siteTensor F) (∑ b, liftSite b (pathParentBlockChain b).toMatrix) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro b _
    rw [matrixPullback_liftSite F (fun j => (pathParentBlockCode j).is_iso)]
    have hZero : matrixPullback (F b) (pathParentBlockChain b).toMatrix = 0 := by
      change (F b)ᴴ * (pathParentBlockChain b).toMatrix * F b = 0
      rw [Matrix.mul_assoc, pathParentBlock_annihilates b, Matrix.mul_zero]
    rw [hZero, liftSite_eq_reindex, Matrix.zero_kronecker]
    rfl


/-- The physical parent projection has at most `η` cost and no upper variational cost. -/
theorem pathParent_projection_energy_bounds {n : ℕ}
    (U : Matrix (PathPhysicalConfig n) (PathPhysicalConfig n) ℂ) {M η : ℝ} (hη : 0 < η)
    (hU : U.IsHermitian) (hM : opNorm U ≤ M) :
    let Δ : ℝ := parentPenaltyScale pathParentGap M η
    let Hc := matrixPullback (pathParentEncoding n) U
    Emin Hc - η ≤ Emin ((Δ : ℂ) • pathParentHamiltonian n + U) ∧
      Emin ((Δ : ℂ) • pathParentHamiltonian n + U) ≤ Emin Hc :=
  parent_projection_energy_bounds_fintype (pathParentEncoding n) (pathParentEncoding_isometry n)
    (pathParentHamiltonian n) U pathParentGap_pos hη (pathParentHamiltonian_isHermitian n)
    hU (pathParentHamiltonian_gap n).2 (pathParentHamiltonian_gap n).1 hM

end
end QMA1D

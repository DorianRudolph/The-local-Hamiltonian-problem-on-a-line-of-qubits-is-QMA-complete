import QMA1D.MediatorPathVacuum
import QMA1D.MediatorAssembly
import QMA1D.PathSitePenalties

/-! Locality of the site operators after adding and regrouping the mediator rungs. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

/-- Add identity on the mediator rungs and move to the cluster coordinates. -/
def pathLiftToClusters {n : ℕ} (hn : 2 ≤ n) (R : Matrix (PathSiteConfig n) (PathSiteConfig n) ℂ) :
    Matrix (PathClusterCoordinates n) (PathClusterCoordinates n) ℂ :=
  Matrix.reindex (pathClusterEquiv hn) (pathClusterEquiv hn)
    (R ⊗ₖ (1 : Matrix (PathMediatorRungs n) (PathMediatorRungs n) ℂ))

theorem pathLiftToClusters_isHermitian {n : ℕ} (hn : 2 ≤ n)
    {R : Matrix (PathSiteConfig n) (PathSiteConfig n) ℂ} (hR : R.IsHermitian) :
    (pathLiftToClusters hn R).IsHermitian := by
  unfold pathLiftToClusters
  apply Matrix.IsHermitian.reindex
  rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hR.eq, Matrix.conjTranspose_one]

private def replacePathSite {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (a : (pathSitePort i).Index)
    (x : PathClusterCoordinates n) : PathClusterCoordinates n :=
  let p := (pathClusterEquiv hn).symm x
  pathClusterEquiv hn (Function.update p.1 i a, p.2)

private theorem edge_labels_update {n : ℕ} (i : Fin n) (a : (pathSitePort i).Index)
    (p : PathSiteConfig n) (e : Fin (n - 1)) :
    pathEdgeLabels (Function.update p i a) e =
      (if h : bondLeft e = i then (pathSitePort (bondLeft e)).coordinateAux true (h.symm ▸ a)
        else (pathEdgeLabels p e).1,
      if h : bondRight e = i then (pathSitePort (bondRight e)).coordinateAux false (h.symm ▸ a)
        else (pathEdgeLabels p e).2) := by
  apply Prod.ext
  · change (pathSitePort (bondLeft e)).coordinateAux true (Function.update p i a (bondLeft e)) =
      (if h : bondLeft e = i then (pathSitePort (bondLeft e)).coordinateAux true (h.symm ▸ a)
        else (pathEdgeLabels p e).1)
    split
    · rename_i h
      subst i
      rw [Function.update_self]
    · rename_i h
      rw [Function.update_of_ne h]
      rfl
  · change (pathSitePort (bondRight e)).coordinateAux false (Function.update p i a (bondRight e)) =
      (if h : bondRight e = i then (pathSitePort (bondRight e)).coordinateAux false (h.symm ▸ a)
        else (pathEdgeLabels p e).2)
    split
    · rename_i h
      subst i
      rw [Function.update_self]
    · rename_i h
      rw [Function.update_of_ne h]
      rfl

set_option maxRecDepth 8192 in
/-- The change at a cluster coordinate uses just its old value and the replacement site value. -/
private theorem replacePathSite_congr_at {n : ℕ} (hn : 2 ≤ n) (i : Fin n)
    (a : (pathSitePort i).Index) (x y : PathClusterCoordinates n) (j : Option (Fin (n - 1)))
    (h : x j = y j) : replacePathSite hn i a x j = replacePathSite hn i a y j := by
  let p := (pathClusterEquiv hn).symm x
  let q := (pathClusterEquiv hn).symm y
  have hp : pathClusterEquiv hn p = x := Equiv.apply_symm_apply _ _
  have hq : pathClusterEquiv hn q = y := Equiv.apply_symm_apply _ _
  cases j with
  | none =>
    have hData : pathClusterEquiv hn (p.1, p.2) none = pathClusterEquiv hn (q.1, q.2) none := by
      change pathClusterEquiv hn p none = pathClusterEquiv hn q none
      rwa [hp, hq]
    rw [pathClusterEquiv_none, pathClusterEquiv_none, pathGroupedSiteEquiv_none, pathGroupedSiteEquiv_none] at hData
    change pathClusterEquiv hn (Function.update p.1 i a, p.2) none =
      pathClusterEquiv hn (Function.update q.1 i a, q.2) none
    rw [pathClusterEquiv_none, pathClusterEquiv_none, pathGroupedSiteEquiv_none, pathGroupedSiteEquiv_none]
    funext k
    by_cases hk : k = i
    · subst k
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hk]
      exact congrFun hData k
  | some e =>
    have hCluster : pathClusterEquiv hn (p.1, p.2) (some e) =
        pathClusterEquiv hn (q.1, q.2) (some e) := by
      change pathClusterEquiv hn p (some e) = pathClusterEquiv hn q (some e)
      rwa [hp, hq]
    rw [pathClusterEquiv_some, pathClusterEquiv_some] at hCluster
    have he := mediatorSectorIndex.injective hCluster
    change pathClusterEquiv hn (Function.update p.1 i a, p.2) (some e) =
      pathClusterEquiv hn (Function.update q.1 i a, q.2) (some e)
    have hLabels : pathEdgeLabels p.1 e = pathEdgeLabels q.1 e := congrArg Prod.fst he
    have hRung := congrArg (fun z : (Fin 64 × Fin 64) × Fin (medD + 1) => z.2) he
    change p.2 e = q.2 e at hRung
    rw [pathClusterEquiv_some, pathClusterEquiv_some, edge_labels_update, edge_labels_update, hLabels, hRung]

set_option maxRecDepth 8192 in
private theorem replacePathSite_off_support {n : ℕ} (hn : 2 ≤ n) (i : Fin n)
    (a : (pathSitePort i).Index) (x : PathClusterCoordinates n) (j : Option (Fin (n - 1)))
    (h : ¬ pathIncidentSupport i j) : replacePathSite hn i a x j = x j := by
  cases j with
  | none => exact (h trivial).elim
  | some e =>
    let p := (pathClusterEquiv hn).symm x
    have hp : pathClusterEquiv hn (p.1, p.2) = x := Equiv.apply_symm_apply _ _
    change ¬ (bondLeft e = i ∨ bondRight e = i) at h
    obtain ⟨hl, hr⟩ := not_or.mp h
    change pathClusterEquiv hn (Function.update p.1 i a, p.2) (some e) = x (some e)
    rw [← hp, pathClusterEquiv_some, pathClusterEquiv_some, edge_labels_update,
      dite_eq_right hl, dite_eq_right hr]

private theorem update_eq_iff_spectators {σ : Type*} [DecidableEq σ] {ι : σ → Type*}
    (i : σ) (x y : ∀ j, ι j) :
    Function.update x i (y i) = y ↔ ∀ j : {k // k ≠ i}, x j = y j := by
  constructor
  · intro h j
    simpa only [Function.update_of_ne j.property] using congrFun h j.val
  · intro h
    funext j
    by_cases hj : j = i
    · subst j
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne hj]
      exact h ⟨j, hj⟩

theorem liftSite_apply_spectators {σ : Type*} [Fintype σ] [DecidableEq σ]
    {ι : σ → Type*} [∀ j, DecidableEq (ι j)] (i : σ)
    (H : Matrix (ι i) (ι i) ℂ) (x y : ∀ j, ι j) :
    liftSite i H x y = if ∀ j : {k // k ≠ i}, x j = y j then H (x i) (y i) else 0 := by
  change (∏ j, Function.update (fun j => (1 : Matrix (ι j) (ι j) ℂ)) i H j (x j) (y j)) = _
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, Function.update_self]
  have h (j : {k // k ≠ i}) :
      Function.update (fun j => (1 : Matrix (ι j) (ι j) ℂ)) i H j.val = 1 :=
    Function.update_of_ne j.property _ _
  simp only [h, Matrix.one_apply, Fintype.prod_ite_zero, Finset.prod_const_one, mul_ite, mul_one, mul_zero]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
private theorem pathLiftToClusters_liftSite_apply {n : ℕ} (hn : 2 ≤ n) (i : Fin n)
    (H : Matrix (pathSitePort i).Index (pathSitePort i).Index ℂ) (x y : PathClusterCoordinates n) :
    pathLiftToClusters hn (liftSite i H) x y =
      if replacePathSite hn i (((pathClusterEquiv hn).symm y).1 i) x = y
      then H (((pathClusterEquiv hn).symm x).1 i) (((pathClusterEquiv hn).symm y).1 i) else 0 := by
  let p := (pathClusterEquiv hn).symm x
  let q := (pathClusterEquiv hn).symm y
  change liftSite i H p.1 q.1 * (1 : Matrix (PathMediatorRungs n) (PathMediatorRungs n) ℂ) p.2 q.2 =
    (if pathClusterEquiv hn (Function.update p.1 i (q.1 i), p.2) = y then H (p.1 i) (q.1 i) else 0)
  have he : pathClusterEquiv hn (Function.update p.1 i (q.1 i), p.2) = y ↔
      (∀ j : {j // j ≠ i}, p.1 j = q.1 j) ∧ p.2 = q.2 := by
    rw [← (pathClusterEquiv hn).apply_symm_apply y, Equiv.apply_eq_iff_eq]
    change (Function.update p.1 i (q.1 i), p.2) = (q.1, q.2) ↔ _
    rw [Prod.mk.injEq, update_eq_iff_spectators]
  rw [liftSite_apply_spectators, Matrix.one_apply]
  by_cases hr : p.2 = q.2
  · have hEq : pathClusterEquiv hn (Function.update p.1 i (q.1 i), p.2) = y ↔
        ∀ j : {j // j ≠ i}, p.1 j = q.1 j :=
      he.trans (and_iff_left hr)
    by_cases h : ∀ j : {j // j ≠ i}, p.1 j = q.1 j
    · rw [ite_eq_left hr, mul_one, ite_eq_left h, ite_eq_left (hEq.mpr h)]
    · rw [ite_eq_left hr, mul_one, ite_eq_right h, ite_eq_right (hEq.not.mpr h)]
  · have hnEq : pathClusterEquiv hn (Function.update p.1 i (q.1 i), p.2) ≠ y :=
      fun h => hr (he.mp h).2
    rw [ite_eq_right hr, mul_zero, ite_eq_right hnEq]

abbrev PathIncidentConfig {n : ℕ} (i : Fin n) :=
  ∀ j : {j // pathIncidentSupport i j}, MediatorFiber (SpinConfig 8 n) (medD * (medD + 1)) j.val

private def extendPathIncident {n : ℕ} (i : Fin n) (u : PathIncidentConfig i) : PathClusterCoordinates n :=
  fun j => if h : pathIncidentSupport i j then u ⟨j, h⟩ else Classical.choice inferInstance

private theorem extendPathIncident_on {n : ℕ} (i : Fin n) (u : PathIncidentConfig i)
    (j : {j // pathIncidentSupport i j}) : extendPathIncident i u j.val = u j := by
  rw [extendPathIncident, dite_eq_left j.property]

/-- The matrix of a site operator on the data register and its incident clusters. -/
def pathIncidentMatrix {n : ℕ} (hn : 2 ≤ n) (i : Fin n)
    (H : Matrix (pathSitePort i).Index (pathSitePort i).Index ℂ) :
    Matrix (PathIncidentConfig i) (PathIncidentConfig i) ℂ :=
  (pathLiftToClusters hn (liftSite i H)).submatrix (extendPathIncident i) (extendPathIncident i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem pathLiftToClusters_liftSite {n : ℕ} (hn : 2 ≤ n) (i : Fin n)
    (H : Matrix (pathSitePort i).Index (pathSitePort i).Index ℂ) :
    pathLiftToClusters hn (liftSite i H) = liftSiteSupport (pathIncidentSupport i) (pathIncidentMatrix hn i H) := by
  classical
  ext x y
  let x' := extendPathIncident i (fun j => x j.val)
  let y' := extendPathIncident i (fun j => y j.val)
  have hx (j : {j // pathIncidentSupport i j}) : x' j.val = x j.val :=
    extendPathIncident_on i _ j
  have hy (j : {j // pathIncidentSupport i j}) : y' j.val = y j.val :=
    extendPathIncident_on i _ j
  have ha := pathClusterEquiv_symm_site_eq_of_support hn i y' y hy
  have hb := pathClusterEquiv_symm_site_eq_of_support hn i x' x hx
  let a := ((pathClusterEquiv hn).symm y).1 i
  have hLocal (j : {j // pathIncidentSupport i j}) :
      replacePathSite hn i a x' j.val = replacePathSite hn i a x j.val :=
    replacePathSite_congr_at hn i a x' x j.val (hx j)
  rw [liftSiteSupport_apply, pathLiftToClusters_liftSite_apply]
  by_cases h : ∀ j : {j // ¬ pathIncidentSupport i j}, x j = y j
  · rw [ite_eq_left h]
    change _ = pathLiftToClusters hn (liftSite i H) x' y'
    rw [pathLiftToClusters_liftSite_apply, ha, hb]
    have heq : replacePathSite hn i a x = y ↔ replacePathSite hn i a x' = y' := by
      simp only [funext_iff]
      constructor <;> intro he j <;> by_cases hj : pathIncidentSupport i j
      · exact (hLocal ⟨j, hj⟩).trans ((he j).trans (hy ⟨j, hj⟩).symm)
      · rw [replacePathSite_off_support hn i a x' j hj]
        simp only [x', y', extendPathIncident, dite_eq_right hj]
      · exact (hLocal ⟨j, hj⟩).symm.trans ((he j).trans (hy ⟨j, hj⟩))
      · rw [replacePathSite_off_support hn i a x j hj]
        exact h ⟨j, hj⟩
    by_cases hEq : replacePathSite hn i a x = y
    · rw [ite_eq_left hEq, ite_eq_left (heq.mp hEq)]
    · rw [ite_eq_right hEq, ite_eq_right (heq.not.mp hEq)]
  · have hnEq : replacePathSite hn i a x ≠ y := by
      intro he
      apply h
      intro j
      rw [← replacePathSite_off_support hn i a x j j.property, he]
    rw [ite_eq_right h, ite_eq_right hnEq]

theorem pathLiftToClusters_sum {n : ℕ} (hn : 2 ≤ n)
    (R : Fin n → Matrix (PathSiteConfig n) (PathSiteConfig n) ℂ) :
    pathLiftToClusters hn (∑ i, R i) = ∑ i, pathLiftToClusters hn (R i) := by
  ext x y
  let p := (pathClusterEquiv hn).symm x
  let q := (pathClusterEquiv hn).symm y
  change (∑ i, R i) p.1 q.1 * (1 : Matrix (PathMediatorRungs n) _ ℂ) p.2 q.2 = _
  rw [Matrix.sum_apply, Finset.sum_mul, Matrix.sum_apply]
  rfl

theorem pathLiftToClusters_norm_le {n : ℕ} (hn : 2 ≤ n) (R : Matrix (PathSiteConfig n) (PathSiteConfig n) ℂ) :
    opNorm (pathLiftToClusters hn R) ≤ opNorm R := by
  rw [pathLiftToClusters, operatorNorm_reindex]
  exact operatorNorm_kronecker_one_le R

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem pathIncidentMatrix_norm_le {n : ℕ} (hn : 2 ≤ n) (i : Fin n)
    (H : Matrix (pathSitePort i).Index (pathSitePort i).Index ℂ) :
    opNorm (pathIncidentMatrix hn i H) ≤ opNorm H := by
  have hf : Function.Injective (extendPathIncident i) := by
    intro x y he
    funext j
    have h := congrFun he j.val
    simpa only [extendPathIncident_on i x j, extendPathIncident_on i y j] using h
  have hsub := operatorNorm_submatrix_embedding_le (ι := PathClusterCoordinates n) (κ := PathIncidentConfig i)
    (extendPathIncident i) hf (pathLiftToClusters hn (liftSite i H))
  have hlift := liftSite_norm_le (ι := fun j : Fin n => (pathSitePort j).Index) i H
  exact hsub.trans ((pathLiftToClusters_norm_le hn (liftSite i H)).trans hlift)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
/-- The back-action bound for a sum of site operators on the original open path. -/
theorem pathLiftToClusters_compression_sub_norm_le {n : ℕ} (hn : 2 ≤ n)
    (H : ∀ i : Fin n, Matrix (pathSitePort i).Index (pathSitePort i).Index ℂ)
    (τ : ℝ) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) :
    let R := ∑ i, liftSite i (H i)
    let W := mediatorProductCode (Data := SpinConfig 8 n) (E := Fin (n - 1)) τ
    opNorm (matrixPullback W (pathLiftToClusters hn R) -
      Matrix.reindex (pathGroupedSiteEquiv hn) (pathGroupedSiteEquiv hn) R) ≤
      (6 * Real.sqrt (centralVacuumFactor medD (centralLadder medD) 18) * τ) * ∑ i, opNorm (H i) := by
  intro R W
  rw [← pathVacuum_compression hn R]
  change opNorm (matrixPullback W (pathLiftToClusters hn R) -
    matrixPullback (mediatorProductVacuum (Data := SpinConfig 8 n) (E := Fin (n - 1)))
      (pathLiftToClusters hn R)) ≤ _
  have hR : pathLiftToClusters hn R =
      ∑ i, liftSiteSupport (pathIncidentSupport i) (pathIncidentMatrix hn i (H i)) := by
    dsimp only [R]
    rw [pathLiftToClusters_sum]
    simp only [pathLiftToClusters_liftSite]
  rw [hR]
  refine (mediator_local_compression_sub_norm_le (Data := SpinConfig 8 n) Finset.univ
    pathIncidentSupport (fun i _ => pathIncidentSupport_card_le i)
    (fun i => pathIncidentMatrix hn i (H i)) τ hτ hτ₁).trans ?_
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => pathIncidentMatrix_norm_le hn i (H i)))
    (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hτ)

set_option maxRecDepth 8192 in
/-- The back-action estimate specialized to the path's weighted site-square penalty. -/
theorem pathSitePenalty_mediator_back_action {n : ℕ} (hn : 2 ≤ n) (t s τ : ℝ)
    (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) :
    let R := pathSitePenalty n t s
    let W := mediatorProductCode (Data := SpinConfig 8 n) (E := Fin (n - 1)) τ
    opNorm (matrixPullback W (pathLiftToClusters hn R) -
      Matrix.reindex (pathGroupedSiteEquiv hn) (pathGroupedSiteEquiv hn) R) ≤
      (6 * Real.sqrt (centralVacuumFactor medD (centralLadder medD) 18) * τ) *
        ∑ i : Fin n, opNorm (pathWeightedSiteSquare t s i) := by
  dsimp only
  rw [pathSitePenalty_eq_sum_liftSite]
  exact pathLiftToClusters_compression_sub_norm_le hn _ τ hτ hτ₁


set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
/-- The programmed readout cancels exactly in the comparison with the full site Hamiltonian. -/
theorem pathMediatorPerturbation_compression_sub_norm_le {n : ℕ} (hn : 2 ≤ n) (t s τ : ℝ)
    (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (g : Fin (n - 1) → Fin 64 × Fin 64 → ℝ)
    (A : Matrix (PathClusterCoordinates n) (PathClusterCoordinates n) ℂ) :
    let W := mediatorProductCode (Data := SpinConfig 8 n) (E := Fin (n - 1)) τ
    matrixPullback W A = Matrix.reindex (pathGroupedSiteEquiv hn) (pathGroupedSiteEquiv hn) (pathBondOperator g) →
    opNorm (matrixPullback W (pathLiftToClusters hn (pathSitePenalty n t s) + A) -
      Matrix.reindex (pathGroupedSiteEquiv hn) (pathGroupedSiteEquiv hn) (pathSiteHamiltonian t s g)) ≤
      (6 * Real.sqrt (centralVacuumFactor medD (centralLadder medD) 18) * τ) *
        ∑ i : Fin n, opNorm (pathWeightedSiteSquare t s i) := by
  intro W hA
  rw [map_add, hA]
  change opNorm (matrixPullback W (pathLiftToClusters hn (pathSitePenalty n t s)) +
      Matrix.reindex (pathGroupedSiteEquiv hn) (pathGroupedSiteEquiv hn) (pathBondOperator g) -
    (Matrix.reindex (pathGroupedSiteEquiv hn) (pathGroupedSiteEquiv hn) (pathSitePenalty n t s) +
      Matrix.reindex (pathGroupedSiteEquiv hn) (pathGroupedSiteEquiv hn) (pathBondOperator g))) ≤ _
  rw [add_sub_add_right_eq_sub]
  exact pathSitePenalty_mediator_back_action hn t s τ hτ hτ₁

end
end QMA1D

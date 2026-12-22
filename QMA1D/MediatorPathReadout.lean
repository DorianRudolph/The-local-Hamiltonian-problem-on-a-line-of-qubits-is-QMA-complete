import QMA1D.MediatorPathCoordinates
import QMA1D.MediatorAssembly

/-! The programmed mediator readout reproduces the open-path bond operator. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

/-- Convert a table in odd-even order to the physical sector order of its edge. -/
def pathMediatorReadout {n : ℕ} (g : Fin (n - 1) → Fin 64 × Fin 64 → ℝ)
    (e : Fin (n - 1)) (k : Fin medD) : ℝ :=
  let a := (finProdFinEquiv : Fin 64 × Fin 64 ≃ Fin medD).symm k
  g e (if pathSiteIsOdd (bondLeft e) then a else a.swap)

private theorem pathMediatorReadout_sector {n : ℕ} (g : Fin (n - 1) → Fin 64 × Fin 64 → ℝ)
    (x : PathSiteConfig n) (e : Fin (n - 1)) :
    pathMediatorReadout g e (pathEdgeSector x e) =
      g e ((pathSitePort (pathBondOdd e)).coordinateAux (pathSiteIsOdd (bondLeft e)) (x (pathBondOdd e)),
        (pathSitePort (pathBondEven e)).coordinateAux (!pathSiteIsOdd (bondLeft e)) (x (pathBondEven e))) := by
  unfold pathBondOdd pathBondEven pathMediatorReadout
  cases pathSiteIsOdd (bondLeft e) <;> simp [pathEdgeSector, pathEdgeLabels]

private theorem reindex_diagonal_matrix {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (d : α → ℂ) :
    Matrix.reindex e e (Matrix.diagonal d) = Matrix.diagonal (d ∘ e.symm) :=
  Matrix.submatrix_diagonal_equiv d e.symm

private theorem liftSiteSupport_diagonal {σ : Type*} {ι : σ → Type*} [Fintype σ]
    [∀ j, DecidableEq (ι j)] (p : σ → Prop) [DecidablePred p]
    (d : (∀ j : {i // p i}, ι j) → ℂ) :
    liftSiteSupport p (Matrix.diagonal d) = Matrix.diagonal (fun x => d (fun j => x j)) := by
  rw [liftSiteSupport, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal, reindex_diagonal_matrix]
  congr 1
  funext x
  exact mul_one _

private theorem liftSitePair_diagonal {σ : Type*} {ι : σ → Type*} [Fintype σ] [DecidableEq σ]
    [∀ j, DecidableEq (ι j)] (a b : σ) (hab : a ≠ b) (d : ι a × ι b → ℂ) :
    liftSitePair a b hab (Matrix.diagonal d) = Matrix.diagonal (fun x => d (x a, x b)) := by
  rw [liftSitePair, reindex_diagonal_matrix, liftSiteSupport_diagonal]
  rfl

private theorem liftSite_diagonal {σ : Type*} {ι : σ → Type*} [Fintype σ] [DecidableEq σ]
    [∀ j, DecidableEq (ι j)] (j : σ) (d : ι j → ℂ) :
    liftSite j (Matrix.diagonal d) = Matrix.diagonal (fun x => d (x j)) := by
  rw [liftSite_eq_reindex, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal, reindex_diagonal_matrix]
  congr 1
  funext x
  exact mul_one _

private theorem pathBondLift_diagonal {n : ℕ} (g : Fin (n - 1) → Fin 64 × Fin 64 → ℝ)
    (e : Fin (n - 1)) :
    liftSitePair (pathBondOdd e) (pathBondEven e) (pathBondOdd_ne_even e) (pathBondLookup e (g e)) =
      Matrix.diagonal (fun x : PathSiteConfig n => (pathMediatorReadout g e (pathEdgeSector x e) : ℂ)) := by
  rw [pathBondLookup, siteBondLookup, reindex_diagonal_matrix, liftSitePair_diagonal]
  congr 1
  funext x
  rw [pathMediatorReadout_sector]
  change (g e ((pathOddPort e).label
      ((pathSidePortEquiv (pathBondOdd e) (pathSiteIsOdd (bondLeft e))).symm (x (pathBondOdd e))),
      (pathEvenPort e).label
        ((pathSidePortEquiv (pathBondEven e) (!pathSiteIsOdd (bondLeft e))).symm (x (pathBondEven e)))) : ℂ) = _
  rw [pathSidePort_label_coordinate, pathSidePort_label_coordinate]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
/-- The diagonal interaction in cluster coordinates is precisely the path bond operator. -/
theorem pathBondOperator_reindex_mediatorLifts {n : ℕ} (hn : 2 ≤ n)
    (g : Fin (n - 1) → Fin 64 × Fin 64 → ℝ) :
    Matrix.reindex (pathGroupedSiteEquiv hn) (pathGroupedSiteEquiv hn) (pathBondOperator g) =
      mediatorLifts (Data := SpinConfig 8 n) (fun e => Matrix.diagonal (fun k => (pathMediatorReadout g e k : ℂ))) := by
  ext x y
  change pathBondOperator g ((pathGroupedSiteEquiv hn).symm x) ((pathGroupedSiteEquiv hn).symm y) = _
  simp only [pathBondOperator, pathBondLift_diagonal, mediatorLifts, liftSite_diagonal, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : x = y
  · subst y
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, ← pathGroupedSiteEquiv_some hn,
      Equiv.apply_symm_apply]
  · rw [Matrix.diagonal_apply_ne _ ((pathGroupedSiteEquiv hn).symm.injective.ne h),
      Matrix.diagonal_apply_ne _ h]

set_option maxRecDepth 8192 in
theorem pathMediatorReadout_tableSup_le {n : ℕ} {t s G : ℝ} (ht : 0 < t) (htt : t ≤ 1)
    (hs : 0 < s) (hss : s ≤ 1) (hG : 0 ≤ G) (g : Fin (n - 1) → Fin 64 × Fin 64 → ℝ)
    (hg : ∀ e a, |g e a| ≤ G / (t ^ (2 * a.1.val) * s ^ (2 * a.2.val))) (e : Fin (n - 1)) :
    tableSup (pathMediatorReadout g e) ≤ G / (t ^ 126 * s ^ 126) := by
  have h a : |g e a| ≤ G / (t ^ 126 * s ^ 126) := by
    refine (hg e a).trans (div_le_div_of_nonneg_left hG (mul_pos (pow_pos ht _) (pow_pos hs _)) ?_)
    apply mul_le_mul
    · exact pow_le_pow_of_le_one ht.le htt (by have := a.1.isLt; omega)
    · exact pow_le_pow_of_le_one hs.le hss (by have := a.2.isLt; omega)
    · exact pow_nonneg hs.le _
    · exact pow_nonneg ht.le _
  exact tableSup_le _ (fun k => h _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
/-- Uniform physical readout synthesis for the bond tables of a finite path. -/
theorem pathMediatorLifts_synthesis_with_readout :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (hn : 2 ≤ n) {τ t s G : ℝ},
      0 < τ → τ ^ 2 ≤ mediatorReadoutRadius → 0 < t → t ≤ 1 → 0 < s → s ≤ 1 → 0 ≤ G →
      ∀ g : Fin (n - 1) → Fin 64 × Fin 64 → ℝ,
      (∀ e a, |g e a| ≤ G / (t ^ (2 * a.1.val) * s ^ (2 * a.2.val))) →
        ∃ u : Fin (n - 1) → Fin medD → ℝ,
          let B := C * (G / (t ^ 126 * s ^ 126))
          (∀ e, centralExpectedTable (centralLadder medD) mediatorRatio (mediatorDrive τ) (τ^2) (u e)=
            pathMediatorReadout g e) ∧
          (∀ e, tableSup (u e)≤mediatorReadoutNormFactor*tableSup (pathMediatorReadout g e)) ∧
          (∀ e, Matrix.reindex mediatorSectorIndex mediatorSectorIndex
            (mediatorClusterEncodingᴴ * mediatorPhysicalTable τ (u e) * mediatorClusterEncoding) =
              mediatorTableOperator τ (u e)) ∧
          (∀ e, opNorm (mediatorPhysicalTable τ (u e)) ≤ B / τ ^ mStar) ∧
          let A := mediatorLifts (Data := SpinConfig 8 n) (fun e => mediatorTableOperator τ (u e))
          let W := mediatorProductCode (Data := SpinConfig 8 n) (E := Fin (n - 1)) τ
          matrixPullback W A =
            Matrix.reindex (pathGroupedSiteEquiv hn) (pathGroupedSiteEquiv hn) (pathBondOperator g) ∧
          A.IsHermitian ∧ opNorm A ≤ ((n - 1 : ℕ) : ℝ) * (B / τ ^ mStar) ∧
          opNorm (A * W) ≤ ((n - 1 : ℕ) : ℝ) * (B / τ ^ (medD - 1)) := by
  obtain ⟨C, hC, hSyn⟩ := mediatorLifts_table_synthesis_with_readout
  refine ⟨C, hC, fun {n} hn {τ t s G} hτ hsmall ht htt hs hss hG g hg => ?_⟩
  have hB : 0 ≤ G / (t ^ 126 * s ^ 126) :=
    div_nonneg hG (mul_nonneg (pow_nonneg ht.le _) (pow_nonneg hs.le _))
  obtain ⟨u, hEq, hBound, hphys, hphysNorm, hComp, hHerm, hNorm, hAct⟩ :=
    hSyn (Data := SpinConfig 8 n) τ _ hτ hsmall hB (pathMediatorReadout g)
      (pathMediatorReadout_tableSup_le ht htt hs hss hG g hg)
  refine ⟨u, hEq, hBound, hphys, hphysNorm, ?_, hHerm, ?_, ?_⟩
  · rw [pathBondOperator_reindex_mediatorLifts hn]
    exact hComp
  · simpa only [Fintype.card_fin] using hNorm
  · simpa only [Fintype.card_fin] using hAct

theorem pathMediatorLifts_synthesis :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (hn : 2 ≤ n) {τ t s G : ℝ},
      0 < τ → τ ^ 2 ≤ mediatorReadoutRadius → 0 < t → t ≤ 1 → 0 < s → s ≤ 1 → 0 ≤ G →
      ∀ g : Fin (n - 1) → Fin 64 × Fin 64 → ℝ,
      (∀ e a, |g e a| ≤ G / (t ^ (2 * a.1.val) * s ^ (2 * a.2.val))) →
        ∃ u : Fin (n - 1) → Fin medD → ℝ,
          let B := C * (G / (t ^ 126 * s ^ 126))
          (∀ e, Matrix.reindex mediatorSectorIndex mediatorSectorIndex
            (mediatorClusterEncodingᴴ * mediatorPhysicalTable τ (u e) * mediatorClusterEncoding) =
              mediatorTableOperator τ (u e)) ∧
          (∀ e, opNorm (mediatorPhysicalTable τ (u e)) ≤ B / τ ^ mStar) ∧
          let A := mediatorLifts (Data := SpinConfig 8 n) (fun e => mediatorTableOperator τ (u e))
          let W := mediatorProductCode (Data := SpinConfig 8 n) (E := Fin (n - 1)) τ
          matrixPullback W A =
            Matrix.reindex (pathGroupedSiteEquiv hn) (pathGroupedSiteEquiv hn) (pathBondOperator g) ∧
          A.IsHermitian ∧ opNorm A ≤ ((n - 1 : ℕ) : ℝ) * (B / τ ^ mStar) ∧
          opNorm (A * W) ≤ ((n - 1 : ℕ) : ℝ) * (B / τ ^ (medD - 1)) := by
  obtain ⟨C,hC,h⟩ := pathMediatorLifts_synthesis_with_readout
  refine ⟨C,hC,?_⟩
  intro n hn τ t s G hτ hsmall ht htt hs hss hG g hg
  obtain ⟨u,_,_,hu⟩ := h hn hτ hsmall ht htt hs hss hG g hg
  exact ⟨u,hu⟩

end
end QMA1D

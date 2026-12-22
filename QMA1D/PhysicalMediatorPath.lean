import QMA1D.PathParentBlocks
import QMA1D.MediatorPathEnergy

/-! Physical mediator cluster lifts and their exact compression on the open path. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

set_option exponentiation.threshold 8192

abbrev PhysicalMediatorCluster := (Fin (2 ^ 63) × Fin (2 ^ 63)) × Fin (2 ^ medD)

abbrev PhysicalMediatorFiber (n : ℕ) : Option (Fin (n - 1)) → Type
  | none => SpinConfig 128 n
  | some _ => PhysicalMediatorCluster

instance {n : ℕ} (j : Option (Fin (n - 1))) : Fintype (PhysicalMediatorFiber n j) := by
  cases j <;> infer_instance
instance {n : ℕ} (j : Option (Fin (n - 1))) : DecidableEq (PhysicalMediatorFiber n j) := by
  cases j <;> infer_instance
instance {n : ℕ} (j : Option (Fin (n - 1))) : Nonempty (PhysicalMediatorFiber n j) := by
  cases j <;> infer_instance

abbrev PhysicalMediatorConfig (n : ℕ) := ∀ j : Option (Fin (n - 1)), PhysicalMediatorFiber n j

/-- Group each physical mediator with its two auxiliary blocks. -/
def pathPhysicalToClusters (n : ℕ) : PathPhysicalConfig n ≃ PhysicalMediatorConfig n where
  toFun x
    | none => fun i => x (.inl i)
    | some e => ((x (.inr (.inr (e, false))), x (.inr (.inr (e, true)))), x (.inr (.inl e)))
  invFun y
    | .inl i => y none i
    | .inr (.inl e) => (y (some e)).2
    | .inr (.inr (e, false)) => (y (some e)).1.1
    | .inr (.inr (e, true)) => (y (some e)).1.2
  left_inv x := by
    funext j
    rcases j with i | e | ⟨e, _ | _⟩ <;> rfl
  right_inv y := by
    funext j
    cases j <;> rfl

abbrev PathEncodedMediatorFiber (n : ℕ) :=
  MediatorFiber (SpinConfig 8 n) (medD * (medD + 1)) (E := Fin (n - 1))

private def pathGroupedParentFactor (n : ℕ) :
    (j : Option (Fin (n - 1))) → Matrix (PhysicalMediatorFiber n j) (PathEncodedMediatorFiber n j) ℂ
  | none => siteTensor (fun _ : Fin n => W_data.mat)
  | some _ => Matrix.reindex (Equiv.refl _) mediatorSectorIndex mediatorClusterEncoding

attribute [local irreducible] W_aux W_data

set_option maxRecDepth 8192 in
private theorem pathGroupedParentFactor_isometry (n : ℕ) (j : Option (Fin (n - 1))) :
    (pathGroupedParentFactor n j)ᴴ * pathGroupedParentFactor n j = 1 := by
  cases j
  · exact siteTensor_isometry _ (fun _ : Fin n => W_data.is_iso)
  · change (Matrix.reindex (Equiv.refl _) mediatorSectorIndex mediatorClusterEncoding)ᴴ *
      Matrix.reindex (Equiv.refl _) mediatorSectorIndex mediatorClusterEncoding = _
    rw [Matrix.conjTranspose_reindex]
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, mediatorClusterEncoding_isometry,
      Matrix.submatrix_one_equiv]

private theorem regroup_parent_entry {n : ℕ} (p : PathPhysicalConfig n) (q : PathParentConfig n) :
    (∏ b : PathParentBlock n, (pathParentBlockCode b).mat (p b) (q b)) =
      (∏ j : Fin n, W_data.mat (p (.inl j)) (q (.inl j))) *
        ∏ e : Fin (n - 1),
          ((W_aux auxWeights auxWeights_pos).mat (p (.inr (.inr (e, false)))) (q (.inr (.inr (e, false)))) *
            (W_aux auxWeights auxWeights_pos).mat (p (.inr (.inr (e, true)))) (q (.inr (.inr (e, true))))) *
          (W_aux medWeights medWeights_spec.1).mat (p (.inr (.inl e))) (q (.inr (.inl e))) := by
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_prod_type]
  congr 1
  rw [mul_comm, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  simp only [Fintype.prod_bool, pathParentBlockCode]
  ac_rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
private theorem pathGroupedParentEncoding_eq (n : ℕ) :
    Matrix.reindex (pathPhysicalToClusters n) (pathParentToClusters n) (pathParentEncoding n) =
      siteTensor (pathGroupedParentFactor n) := by
  ext x y
  let p := (pathPhysicalToClusters n).symm x
  let q := (pathParentToClusters n).symm y
  change (∏ b : PathParentBlock n, (pathParentBlockCode b).mat (p b) (q b)) =
    ∏ j, pathGroupedParentFactor n j (x j) (y j)
  rw [regroup_parent_entry, Fintype.prod_option]
  congr 1

/-- Insert each physical edge operator and identity on the other physical blocks. -/
def pathPhysicalMediatorLifts {n : ℕ} (A : Fin (n - 1) → Matrix PhysicalMediatorCluster PhysicalMediatorCluster ℂ) :
    Matrix (PathPhysicalConfig n) (PathPhysicalConfig n) ℂ :=
  Matrix.reindex (pathPhysicalToClusters n).symm (pathPhysicalToClusters n).symm
    (∑ e, liftSite (ι := PhysicalMediatorFiber n) (some e) (A e))

set_option maxRecDepth 8192 in
theorem pathPhysicalMediatorLifts_isHermitian {n : ℕ}
    (A : Fin (n - 1) → Matrix PhysicalMediatorCluster PhysicalMediatorCluster ℂ)
    (hA : ∀ e, (A e).IsHermitian) : (pathPhysicalMediatorLifts A).IsHermitian := by
  unfold pathPhysicalMediatorLifts
  apply Matrix.IsHermitian.reindex
  apply isSelfAdjoint_sum
  intro e _
  exact liftSite_isHermitian (some e) (hA e)

set_option maxRecDepth 8192 in
theorem pathPhysicalMediatorLifts_norm_le {n : ℕ}
    (A : Fin (n - 1) → Matrix PhysicalMediatorCluster PhysicalMediatorCluster ℂ) {b : ℝ}
    (hA : ∀ e, opNorm (A e) ≤ b) : opNorm (pathPhysicalMediatorLifts A) ≤ ((n - 1 : ℕ) : ℝ) * b := by
  rw [pathPhysicalMediatorLifts, operatorNorm_reindex]
  refine (operatorNorm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin (n - 1), b := Finset.sum_le_sum fun e _ =>
      (liftSite_norm_le (ι := PhysicalMediatorFiber n) (some e) (A e)).trans (hA e)
    _ = _ := by simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem pathPhysicalMediatorLifts_compression {n : ℕ}
    (A : Fin (n - 1) → Matrix PhysicalMediatorCluster PhysicalMediatorCluster ℂ) :
    Matrix.reindex (pathParentToClusters n) (pathParentToClusters n)
      (matrixPullback (pathParentEncoding n) (pathPhysicalMediatorLifts A)) =
    mediatorLifts (Data := SpinConfig 8 n) (fun e => Matrix.reindex mediatorSectorIndex mediatorSectorIndex
      (matrixPullback mediatorClusterEncoding (A e))) := by
  have hLift : Matrix.reindex (pathPhysicalToClusters n) (pathPhysicalToClusters n)
      (pathPhysicalMediatorLifts A) = ∑ e, liftSite (ι := PhysicalMediatorFiber n) (some e) (A e) := by
    ext x y
    simp [pathPhysicalMediatorLifts, Matrix.reindex_apply]
  rw [← matrixPullback_reindex (pathPhysicalToClusters n) (pathParentToClusters n),
    pathGroupedParentEncoding_eq, hLift, map_sum, mediatorLifts]
  apply Finset.sum_congr rfl
  intro e _
  rw [matrixPullback_liftSite _ (pathGroupedParentFactor_isometry n)]
  have hc := matrixPullback_reindex (Equiv.refl PhysicalMediatorCluster) mediatorSectorIndex
    mediatorClusterEncoding (A e)
  exact congrArg (liftSite (ι := PathEncodedMediatorFiber n) (some e)) hc

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
/-- Fixed physical mediator square fields realize the full parent-compressed square sum. -/
theorem exists_pathPhysicalMediatorSquares :
    ∃ (B : ℝ) (left right : ℝ × (Fin 63 → ℝ)) (center : ℝ × (Fin medD → ℝ)), 0 < B ∧
      ∀ (n : ℕ) (τ : ℝ), 0 ≤ τ → τ ≤ 1 →
        let S := pathPhysicalMediatorLifts (n := n)
          (fun _ => mediatorClusterOperator τ (τ ^ 2 • left) (τ ^ 2 • right) center)
        Matrix.reindex (pathParentToClusters n) (pathParentToClusters n)
          (matrixPullback (pathParentEncoding n) S) = pathMediatorSquareSum n τ ∧
        S.IsHermitian ∧ opNorm S ≤ ((n - 1 : ℕ) : ℝ) * B := by
  obtain ⟨B, left, right, center, hB, h⟩ := mediatorSquare_cluster_realization_uniform
  refine ⟨B, left, right, center, hB, fun n τ hτ hτ₁ => ?_⟩
  obtain ⟨hc, hh, hn⟩ := h τ hτ hτ₁
  refine ⟨?_, pathPhysicalMediatorLifts_isHermitian _ (fun _ => hh),
    pathPhysicalMediatorLifts_norm_le _ (fun _ => hn)⟩
  rw [pathPhysicalMediatorLifts_compression, pathMediatorSquareSum]
  simp only [matrixPullback_eq_mul, hc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
/-- The programmed physical fields lift to the full path with exact parent compression. -/
theorem pathPhysicalMediatorReadout_compression {n : ℕ} (τ : ℝ) (u : Fin (n - 1) → Fin medD → ℝ) :
    let O := pathPhysicalMediatorLifts (fun e => mediatorPhysicalTable τ (u e))
    Matrix.reindex (pathParentToClusters n) (pathParentToClusters n)
      (matrixPullback (pathParentEncoding n) O) = pathMediatorReadoutSum τ u ∧ O.IsHermitian := by
  intro O
  refine ⟨?_, pathPhysicalMediatorLifts_isHermitian _ (fun e => mediatorPhysicalTable_isHermitian τ (u e))⟩
  dsimp only [O]
  rw [pathPhysicalMediatorLifts_compression, pathMediatorReadoutSum]
  simp only [matrixPullback_eq_mul, mediatorPhysicalTable_parent_compression]

end
end QMA1D

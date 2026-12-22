import QMA1D.MediatorPathCoordinates

/-! Vacuum compression in the regrouped path coordinates. -/

namespace QMA1D

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

private def pathVacuumConfig {n : ℕ} (y : PathGroupedSiteCoordinates n) : PathClusterCoordinates n
  | none => y none
  | some e => finProdFinEquiv ((y (some e) : Fin medD), (0 : Fin (medD + 1)))

set_option maxRecDepth 8192 in
private theorem mediatorVacuum_apply (i : Fin (medD * (medD + 1))) (j : Fin medD) :
    mediatorVacuum.mat i j = if i = finProdFinEquiv (j, (0 : Fin (medD + 1))) then 1 else 0 := by
  let p : Fin medD × Fin (medD + 1) := finProdFinEquiv.symm i
  change (if p.1 = j then centralVacuum medD p.2 else 0) = _
  have heq : i = finProdFinEquiv (j, (0 : Fin (medD + 1))) ↔ p = (j, 0) := by
    change i = finProdFinEquiv (j, (0 : Fin (medD + 1))) ↔ finProdFinEquiv.symm i = (j, 0)
    rw [Equiv.symm_apply_eq]
  by_cases hs : p.1 = j <;> by_cases hr : p.2 = 0 <;>
    simp [heq, Prod.ext_iff, hs, hr, centralVacuum]

set_option maxRecDepth 8192 in
private theorem mediatorProductVacuum_path_apply {n : ℕ} (x : PathClusterCoordinates n)
    (y : PathGroupedSiteCoordinates n) :
    mediatorProductVacuum (Data := SpinConfig 8 n) (E := Fin (n - 1)) x y =
      if x = pathVacuumConfig y then 1 else 0 := by
  classical
  have hf (j : Option (Fin (n - 1))) :
      mediatorFactorVacuum (Data := SpinConfig 8 n) j (x j) (y j) =
        if x j = pathVacuumConfig y j then 1 else 0 := by
    cases j
    · exact Matrix.one_apply
    · exact mediatorVacuum_apply _ _
  change (∏ j, mediatorFactorVacuum j (x j) (y j)) = _
  simp only [hf, Fintype.prod_ite_zero, Finset.prod_const_one, funext_iff]

set_option maxRecDepth 8192 in
private theorem pathVacuumConfig_eq {n : ℕ} (hn : 2 ≤ n) (y : PathGroupedSiteCoordinates n) :
    pathVacuumConfig y = pathClusterEquiv hn ((pathGroupedSiteEquiv hn).symm y, 0) := by
  let x := (pathGroupedSiteEquiv hn).symm y
  have h : pathGroupedSiteEquiv hn x = y := Equiv.apply_symm_apply _ _
  funext j
  cases j with
  | none => rw [pathClusterEquiv_none, h]; rfl
  | some e =>
    rw [pathClusterEquiv_some]
    change finProdFinEquiv ((y (some e) : Fin medD), (0 : Fin (medD + 1))) =
      finProdFinEquiv (pathEdgeSector x e, (0 : Fin (medD + 1)))
    rw [← pathGroupedSiteEquiv_some hn, h]

private theorem matrixPullback_of_basis_columns {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι κ ℂ) (f : κ → ι) (hW : ∀ i j, W i j = if i = f j then 1 else 0)
    (A : Matrix ι ι ℂ) : matrixPullback W A = A.submatrix f f := by
  ext i j
  change (Wᴴ * A * W) i j = A (f i) (f j)
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hW, apply_ite, ite_mul]

/-- Restricting to a collection of distinct basis vectors contracts the operator norm. -/
theorem operatorNorm_submatrix_embedding_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (f : κ → ι) (hf : Function.Injective f) (A : Matrix ι ι ℂ) :
    opNorm (A.submatrix f f) ≤ opNorm A := by
  let W : Matrix ι κ ℂ := Matrix.of fun i j => if i = f j then 1 else 0
  have hiso : Wᴴ * W = 1 := by
    ext i j
    by_cases h : i = j <;>
      simp [W, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, apply_ite, hf.eq_iff, h, eq_comm]
  have hW := operatorNorm_isometry_le_one W hiso
  have hAdj : opNorm Wᴴ ≤ 1 := by
    rw [operatorNorm_eq_l2, Matrix.l2_opNorm_conjTranspose, ← operatorNorm_eq_l2]
    exact hW
  rw [← matrixPullback_of_basis_columns W f (fun _ _ => rfl)]
  change opNorm (Wᴴ * A * W) ≤ opNorm A
  calc
    _ ≤ opNorm (Wᴴ * A) := (operatorNorm_mul_le _ _).trans
      (mul_le_of_le_one_right (operatorNorm_nonneg _) hW)
    _ ≤ opNorm A := (operatorNorm_mul_le _ _).trans
      (mul_le_of_le_one_left (operatorNorm_nonneg _) hAdj)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
/-- Adding vacuum mediator rungs and regrouping preserves the entire path operator under compression. -/
theorem pathVacuum_compression {n : ℕ} (hn : 2 ≤ n) (R : Matrix (PathSiteConfig n) (PathSiteConfig n) ℂ) :
    matrixPullback (mediatorProductVacuum (Data := SpinConfig 8 n) (E := Fin (n - 1)))
      (Matrix.reindex (pathClusterEquiv hn) (pathClusterEquiv hn)
        (R ⊗ₖ (1 : Matrix (PathMediatorRungs n) (PathMediatorRungs n) ℂ))) =
      Matrix.reindex (pathGroupedSiteEquiv hn) (pathGroupedSiteEquiv hn) R := by
  rw [matrixPullback_of_basis_columns _ pathVacuumConfig mediatorProductVacuum_path_apply]
  ext i j
  rw [Matrix.submatrix_apply, pathVacuumConfig_eq hn, pathVacuumConfig_eq hn]
  simp [Matrix.reindex_apply]

end
end QMA1D

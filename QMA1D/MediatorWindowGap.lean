import QMA1D.MediatorGapCertificate
import QMA1D.MediatorVacuumFrames
import QMA1D.PartialSiteCompression
import QMA1D.SitePair

/-! Transport of the exact gap bound to the two physical mediator windows. -/

namespace QMA1D

open Matrix Complex
open scoped Kronecker ComplexOrder

noncomputable section

/-- The order of the three pairs in the left window. -/
def mediatorLeftAxes : Fin 3 → PauliAxis := ![.Z, .X, .Y]

/-- At each site of a six-spin window, use the orientation of its pair. -/
def mediatorWindowAxis (a : Fin 3 → PauliAxis) (q : Fin 6) : PauliAxis :=
  a ⟨q.val / 2, by have := q.isLt; omega⟩

/-- The Hamiltonian on three consecutive pairs and the two intervening turns. -/
def referenceMediatorWindow (a : Fin 3 → PauliAxis) : Matrix (SpinConfig 2 6) (SpinConfig 2 6) ℂ :=
  embedBond 0 referencePairPenalty + embedBond 1 (referencePinnedTurn (a 0) (a 1)) +
    embedBond 2 referencePairPenalty + embedBond 3 (referencePinnedTurn (a 1) (a 2)) +
    embedBond 4 referencePairPenalty

/-- The product vacuum projector for three oriented pairs. -/
def referenceMediatorWindowVacuum (a : Fin 3 → PauliAxis) :
    Matrix (SpinConfig 2 6) (SpinConfig 2 6) ℂ :=
  siteTensor fun q => referencePlus (mediatorWindowAxis a q)

private theorem mediatorPairTable_eq :
    mediatorLocalComplex mediatorPairTable = referencePairPenalty := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [mediatorLocalComplex, mediatorPairTable, mediatorPairIndex, GaussianInt.toComplex_def₂,
      referencePairPenalty, coreIsotropicBond, Matrix.kronecker_apply, Matrix.one_apply,
      pauliX, pauliY, pauliZ, Complex.I_sq] <;> apply Complex.ext <;> norm_num

private theorem mediatorIsotropicFrame (W : Matrix (Fin 2) (Fin 2) ℂ) (hW : Wᴴ * W = 1) :
    matrixPullback (W ⊗ₖ W) referencePairPenalty = referencePairPenalty := by
  have hOne : matrixPullback (W ⊗ₖ W) (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = 1 := by
    change (W ⊗ₖ W)ᴴ * 1 * (W ⊗ₖ W) = 1
    rw [Matrix.mul_one, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hW,
      Matrix.one_kronecker_one]
  rw [referencePairPenalty, map_add, hOne, coreIsotropicBond_invariant W hW]

private theorem mediatorTurn_frame (a b : PauliAxis) :
    matrixPullback (mediatorAxisFrame a ⊗ₖ mediatorAxisFrame b) (referencePinnedTurn a b) =
      (4 : ℝ) •
        (((1 / 2 : ℂ) • (1 + mediatorFramePauli a b)) ⊗ₖ ((1 / 2 : ℂ) • (1 - pauliZ))) +
      (4 : ℝ) •
        (((1 / 2 : ℂ) • (1 - pauliZ)) ⊗ₖ ((1 / 2 : ℂ) • (1 + mediatorFramePauli b a))) := by
  simp [referencePinnedTurn_eq, RCLike.real_smul_eq_coe_smul (K := ℂ),
    matrixPullback_kronecker, mediatorAxisFrame_projector, mediatorAxisFrame_sameAxis, sub_eq_add_neg]

set_option maxHeartbeats 600000 in
private theorem mediatorZXTable_eq :
    matrixPullback (mediatorAxisFrame .Z ⊗ₖ mediatorAxisFrame .X) (referencePinnedTurn .Z .X) =
      mediatorLocalComplex mediatorZXTable := by
  rw [mediatorTurn_frame]
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [mediatorLocalComplex, mediatorZXTable, mediatorPairIndex, GaussianInt.toComplex_def₂,
      mediatorFramePauli, pauliMat, pauliX, pauliZ, Matrix.kronecker_apply, Matrix.one_apply,
      Matrix.smul_apply, Complex.real_smul] <;> apply Complex.ext <;> norm_num

set_option maxHeartbeats 600000 in
private theorem mediatorXYTable_eq :
    matrixPullback (mediatorAxisFrame .X ⊗ₖ mediatorAxisFrame .Y) (referencePinnedTurn .X .Y) =
      mediatorLocalComplex mediatorXYTable := by
  rw [mediatorTurn_frame]
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [mediatorLocalComplex, mediatorXYTable, mediatorPairIndex, GaussianInt.toComplex_def₂,
      mediatorFramePauli, pauliY, pauliZ, Matrix.kronecker_apply, Matrix.one_apply,
      Matrix.smul_apply, Complex.real_smul] <;> apply Complex.ext <;>
    norm_num [Complex.mul_re, Complex.mul_im]

private theorem mediatorPullback_embedBond {n : ℕ} (e : Fin (n - 1))
    (W : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (hW : ∀ q, (W q)ᴴ * W q = 1)
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    matrixPullback (siteTensor W) (embedBond e A) =
      embedBond e (matrixPullback (W (bondLeft e) ⊗ₖ W (bondRight e)) A) := by
  have hab : bondLeft e ≠ bondRight e := by
    intro h
    have hh := congrArg Fin.val h
    change e.val = e.val + 1 at hh
    omega
  rw [← liftSitePair_embedBond e hab, liftSitePair_compression _ _ hab A W hW,
    liftSitePair_embedBond]

private theorem mediatorPosSemidef_of_unitary_pullback {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U A : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (h : (matrixPullback U A).PosSemidef) :
    A.PosSemidef := by
  have hU' := mul_eq_one_comm.mp hU
  have hr := h.mul_mul_conjTranspose_same U
  have hEq : U * (Uᴴ * A * U) * Uᴴ = (U * Uᴴ) * A * (U * Uᴴ) := by
    simp only [Matrix.mul_assoc]
  change (U * (Uᴴ * A * U) * Uᴴ).PosSemidef at hr
  rwa [hEq, hU', Matrix.one_mul, Matrix.mul_one] at hr

private theorem mediatorPullback_comparison {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U A P : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (g : ℝ) :
    matrixPullback U (A - g • (1 - P)) =
      matrixPullback U A - g • (1 - matrixPullback U P) := by
  have hOne : matrixPullback U (1 : Matrix ι ι ℂ) = 1 := by
    change Uᴴ * 1 * U = 1
    rw [Matrix.mul_one, hU]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), map_sub, map_smul, hOne]

private theorem mediatorWindowVacuumBasis_eq :
    (matrixPullback (siteTensor fun q => mediatorAxisFrame (mediatorWindowAxis mediatorLeftAxes q))
      (referenceMediatorWindow mediatorLeftAxes)).submatrix sixBitBasis sixBitBasis =
        mediatorWindowVacuumBasis := by
  let W := fun q => mediatorAxisFrame (mediatorWindowAxis mediatorLeftAxes q)
  have hW (q) : (W q)ᴴ * W q = 1 := mediatorAxisFrame_adjoint_mul _
  change (matrixPullback (siteTensor W) (referenceMediatorWindow mediatorLeftAxes)).submatrix
    sixBitBasis sixBitBasis = mediatorWindowVacuumBasis
  simp only [referenceMediatorWindow, map_add, mediatorPullback_embedBond _ W hW,
    Matrix.submatrix_add, mediatorWindowVacuumBasis, mediatorWindowTable,
    Matrix.map_add _ GaussianInt.toComplex.map_add, mediatorWindowEmbed_toComplex]
  change ((embedBond 0 (matrixPullback (mediatorAxisFrame .Z ⊗ₖ mediatorAxisFrame .Z) referencePairPenalty)) +
    embedBond 1 (matrixPullback (mediatorAxisFrame .Z ⊗ₖ mediatorAxisFrame .X) (referencePinnedTurn .Z .X)) +
    embedBond 2 (matrixPullback (mediatorAxisFrame .X ⊗ₖ mediatorAxisFrame .X) referencePairPenalty) +
    embedBond 3 (matrixPullback (mediatorAxisFrame .X ⊗ₖ mediatorAxisFrame .Y) (referencePinnedTurn .X .Y)) +
    embedBond 4 (matrixPullback (mediatorAxisFrame .Y ⊗ₖ mediatorAxisFrame .Y) referencePairPenalty)).submatrix
      sixBitBasis sixBitBasis = _
  simp only [mediatorIsotropicFrame _ (mediatorAxisFrame_adjoint_mul _), mediatorPairTable_eq,
    mediatorZXTable_eq, mediatorXYTable_eq, Matrix.submatrix_add]
  rfl

private theorem mediatorWindowVacuumCoordinate_eq :
    (matrixPullback (siteTensor fun q => mediatorAxisFrame (mediatorWindowAxis mediatorLeftAxes q))
        (referenceMediatorWindowVacuum mediatorLeftAxes)).submatrix sixBitBasis sixBitBasis =
      mediatorVacuumCoordinate := by
  have hz : referencePlus .Z = (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [referenceAxisProjector, pauliMat, pauliZ, Matrix.single_apply, Matrix.one_apply]
  have hFrame (a : PauliAxis) :
      matrixPullback (mediatorAxisFrame a) (referencePlus a) = referencePlus .Z := by
    rw [mediatorAxisFrame_projector, mediatorAxisFrame_sameAxis]
    rfl
  have hzero (i : Fin 64) : (∀ q, 0 = sixBitBasis i q) ↔ 0 = i := by
    have h0 (q) : 0 = sixBitBasis 0 q := by
      symm
      change sixBitState 0 q = 0
      apply Fin.ext
      simp [sixBitState]
    exact ⟨fun h => sixBitBasis.injective (funext fun q => (h0 q).symm.trans (h q)),
      fun h => by subst i; exact h0⟩
  ext i j
  simp only [referenceMediatorWindowVacuum, matrixPullback_siteTensor, hFrame, hz, mediatorVacuumCoordinate,
    Matrix.submatrix_apply, siteTensor_apply, Matrix.single_apply, Fintype.prod_ite_zero,
    Finset.prod_const_one, forall_and, hzero]

/-- The physical Z–X–Y window has energy at least 5/32 on its vacuum complement. -/
theorem referenceMediatorLeftWindow_gap :
    (referenceMediatorWindow mediatorLeftAxes -
      (5 / 32 : ℝ) • (1 - referenceMediatorWindowVacuum mediatorLeftAxes)).PosSemidef := by
  let U := siteTensor fun q => mediatorAxisFrame (mediatorWindowAxis mediatorLeftAxes q)
  have hU : Uᴴ * U = 1 := siteTensor_isometry _ (fun _ => mediatorAxisFrame_adjoint_mul _)
  refine mediatorPosSemidef_of_unitary_pullback hU ?_
  apply (Matrix.posSemidef_submatrix_equiv sixBitBasis).1
  rw [mediatorPullback_comparison hU]
  change (((matrixPullback U (referenceMediatorWindow mediatorLeftAxes)).submatrix sixBitBasis sixBitBasis) -
    (5 / 32 : ℝ) •
      ((1 : Matrix (SpinConfig 2 6) (SpinConfig 2 6) ℂ).submatrix sixBitBasis sixBitBasis -
        (matrixPullback U (referenceMediatorWindowVacuum mediatorLeftAxes)).submatrix sixBitBasis sixBitBasis)).PosSemidef
  rw [Matrix.submatrix_one_equiv, show U = _ from rfl, mediatorWindowVacuumBasis_eq,
    mediatorWindowVacuumCoordinate_eq]
  exact mediatorWindowVacuumBasis_gap

/-- The order of the three pairs in the right window. -/
def mediatorRightAxes : Fin 3 → PauliAxis := mediatorCycleAxis ∘ mediatorLeftAxes

/-- The physical Y–Z–X window inherits the gap by a uniform axis rotation. -/
theorem referenceMediatorRightWindow_gap :
    (referenceMediatorWindow mediatorRightAxes -
      (5 / 32 : ℝ) • (1 - referenceMediatorWindowVacuum mediatorRightAxes)).PosSemidef := by
  let W : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ := fun _ => mediatorAxisCycle
  have hW (q) : (W q)ᴴ * W q = 1 := mediatorAxisCycle_adjoint_mul
  have hU := siteTensor_isometry W hW
  have hK : matrixPullback (siteTensor W) (referenceMediatorWindow mediatorRightAxes) =
      referenceMediatorWindow mediatorLeftAxes := by
    simp only [referenceMediatorWindow, map_add, mediatorPullback_embedBond _ W hW, W,
      mediatorRightAxes, Function.comp_apply, mediatorAxisCycle_pinnedTurn,
      mediatorIsotropicFrame _ mediatorAxisCycle_adjoint_mul]
  have hP : matrixPullback (siteTensor W) (referenceMediatorWindowVacuum mediatorRightAxes) =
      referenceMediatorWindowVacuum mediatorLeftAxes := by
    simp only [referenceMediatorWindowVacuum, matrixPullback_siteTensor, W, mediatorWindowAxis,
      mediatorRightAxes, Function.comp_apply, mediatorAxisCycle_projector]
  refine mediatorPosSemidef_of_unitary_pullback hU ?_
  simpa only [mediatorPullback_comparison hU, hK, hP] using referenceMediatorLeftWindow_gap

end
end QMA1D

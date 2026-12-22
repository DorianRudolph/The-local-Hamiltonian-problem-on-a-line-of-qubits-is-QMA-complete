import QMA1D.CoreGroundSpace
import QMA1D.ReferenceMediator

/-! The XYZ coefficients of the ten-qubit interior mediator and the boundary contacts. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

/-- An XYZ matrix indexed by spin configurations. -/
def referenceSpinMatrix {N : ℕ} (H : XYZChain N) :
    Matrix (SpinConfig 2 N) (SpinConfig 2 N) ℂ :=
  (H.scalar : ℂ) • 1 +
    (∑ e : Fin (N - 1), ∑ a : PauliAxis,
      (H.exchange e a : ℂ) • embedBond e (pauliMat a ⊗ₖ pauliMat a)) +
    (∑ j : Fin N, ∑ a : PauliAxis, (H.field j a : ℂ) • embedSite j (pauliMat a))

theorem referenceSpinMatrix_eq_submatrix {N : ℕ} (H : XYZChain N) :
    referenceSpinMatrix H = H.toMatrix.submatrix (spinBasis 2 N) (spinBasis 2 N) := by
  ext x y
  simp [referenceSpinMatrix, XYZChain.toMatrix, Matrix.reindex_apply, Matrix.submatrix_apply]

private theorem bondEndpoints_ne {N : ℕ} (e : Fin (N - 1)) : bondLeft e ≠ bondRight e := by
  intro h
  have hh := congrArg Fin.val h
  change e.val = e.val + 1 at hh
  omega

private def referenceBondLinear {N : ℕ} (e : Fin (N - 1)) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ →ₗ[ℂ]
      Matrix (SpinConfig 2 N) (SpinConfig 2 N) ℂ :=
  liftSitePairLinear (ι := fun _ => Fin 2) (bondLeft e) (bondRight e) (bondEndpoints_ne e)

@[simp] private theorem referenceBondLinear_apply {N : ℕ} (e : Fin (N - 1))
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : referenceBondLinear e A = embedBond e A :=
  liftSitePair_embedBond e _ A

private theorem referenceBondLinear_one {N : ℕ} (e : Fin (N - 1)) :
    referenceBondLinear e 1 = 1 := by
  calc
    _ = referenceBondLinear e ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1) := by
      rw [Matrix.one_kronecker_one]
    _ = liftSite (ι := fun _ => Fin 2) (bondLeft e) 1 :=
      liftSitePair_tensor_one (ι := fun _ => Fin 2) _ _ (bondEndpoints_ne e) _
    _ = 1 := liftSite_one _

private theorem referenceBondLinear_left {N : ℕ} (e : Fin (N - 1))
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    referenceBondLinear e (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = embedSite (bondLeft e) A := by
  exact (liftSitePair_tensor_one (ι := fun _ => Fin 2) (bondLeft e) (bondRight e)
    (bondEndpoints_ne e) A).trans (liftSite_eq_embedSite _ _)

private theorem referenceBondLinear_right {N : ℕ} (e : Fin (N - 1))
    (B : Matrix (Fin 2) (Fin 2) ℂ) :
    referenceBondLinear e ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ B) = embedSite (bondRight e) B := by
  exact (liftSitePair_one_tensor (ι := fun _ => Fin 2) (bondLeft e) (bondRight e)
    (bondEndpoints_ne e) B).trans (liftSite_eq_embedSite _ _)

private theorem referencePairPenalty_spin {N : ℕ} (e : Fin (N - 1)) :
    embedBond e referencePairPenalty =
      1 - embedBond e (pauliX ⊗ₖ pauliX) - embedBond e (pauliY ⊗ₖ pauliY) -
        embedBond e (pauliZ ⊗ₖ pauliZ) := by
  rw [← referenceBondLinear_apply]
  simp only [referencePairPenalty, coreIsotropicBond, map_add, map_neg, referenceBondLinear_one]
  simp only [referenceBondLinear_apply]
  abel

private theorem referencePinnedTurn_spin {N : ℕ} (e : Fin (N - 1)) (a b : PauliAxis) :
    embedBond e (referencePinnedTurn a b) =
      (2 : ℂ) • 1 - embedBond e (pauliMat a ⊗ₖ pauliMat a) - embedBond e (pauliMat b ⊗ₖ pauliMat b) +
        embedSite (bondLeft e) (pauliMat b) - embedSite (bondLeft e) (pauliMat a) +
        embedSite (bondRight e) (pauliMat a) - embedSite (bondRight e) (pauliMat b) := by
  have hL : (1 - pauliMat a) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 - (pauliMat a ⊗ₖ 1) := by
    rw [← Matrix.one_kronecker_one (m := Fin 2) (n := Fin 2)]
    ext x y
    simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, sub_mul]
  have hR : (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 - pauliMat b) = 1 - (1 ⊗ₖ pauliMat b) := by
    rw [← Matrix.one_kronecker_one (m := Fin 2) (n := Fin 2)]
    ext x y
    simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, mul_sub]
  rw [← referenceBondLinear_apply]
  simp only [referencePinnedTurn, referenceTurn, hL, hR, map_add, map_sub, map_neg,
    referenceBondLinear_one, referenceBondLinear_left, referenceBondLinear_right]
  simp only [referenceBondLinear_apply]
  module

private def referenceOtherAxis (q : Fin 10) : PauliAxis :=
  ![.Z, .X, .Z, .Y, .X, .Z, .Y, .X, .Z, .X] q

/-- The mediator Hamiltonian with the two exterior pins omitted. -/
def referenceInteriorXYZ : XYZChain 10 where
  scalar := 13
  exchange e a :=
    if e.val % 2 = 0 ∨ a = referenceSiteAxis (bondLeft e) ∨ a = referenceSiteAxis (bondRight e)
    then -1 else 0
  field q a :=
    if q = 0 ∨ q = 9 then 0 else
      (if a = referenceOtherAxis q then 1 else 0) - (if a = referenceSiteAxis q then 1 else 0)

private theorem referenceMediatorE_expanded :
    referenceMediatorE =
      (embedBond (0 : Fin 9) referencePairPenalty +
        (embedBond (2 : Fin 9) referencePairPenalty +
          (embedBond (4 : Fin 9) referencePairPenalty +
            (embedBond (6 : Fin 9) referencePairPenalty + embedBond (8 : Fin 9) referencePairPenalty)))) +
      (embedBond (1 : Fin 9) (referencePinnedTurn .Z .X) +
        (embedBond (3 : Fin 9) (referencePinnedTurn .X .Y) +
          (embedBond (5 : Fin 9) (referencePinnedTurn .Y .Z) +
            embedBond (7 : Fin 9) (referencePinnedTurn .Z .X)))) := by
  simp only [referenceMediatorE, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

set_option maxHeartbeats 1500000 in
theorem referenceMediatorE_eq_spinMatrix : referenceMediatorE = referenceSpinMatrix referenceInteriorXYZ := by
  rw [referenceMediatorE_expanded]
  simp only [referencePairPenalty_spin, referencePinnedTurn_spin, referenceSpinMatrix,
    Fin.sum_univ_succ, Fin.sum_univ_zero, coreSumPauliAxes, add_zero]
  norm_num [referenceInteriorXYZ, referenceOtherAxis, referenceSiteAxis, referencePairAxis,
    bondLeft, bondRight, pauliMat, Fin.succ, Fin.val_zero]
  module

theorem referenceInteriorXYZ_exchange_unit (e : Fin 9) (a : PauliAxis) :
    referenceInteriorXYZ.exchange e a = -1 ∨ referenceInteriorXYZ.exchange e a = 0 := by
  by_cases h : e.val % 2 = 0 ∨ a = referenceSiteAxis (bondLeft (n := 10) e) ∨
      a = referenceSiteAxis (bondRight (n := 10) e) <;> simp [referenceInteriorXYZ, h]

theorem referenceInteriorXYZ_field_unit (q : Fin 10) (a : PauliAxis) :
    referenceInteriorXYZ.field q a = -1 ∨ referenceInteriorXYZ.field q a = 0 ∨
      referenceInteriorXYZ.field q a = 1 := by
  fin_cases q <;> cases a <;> norm_num
    [referenceInteriorXYZ, referenceOtherAxis, referenceSiteAxis, referencePairAxis]

/-- Two endpoint Pauli projectors produce a constant, two fields, and one bond term. -/
theorem referenceAxisProjectors_bond_expansion {N : ℕ} (e : Fin (N - 1))
    (a : PauliAxis) (l r : Bool) :
    (4 : ℂ) • embedBond e (referenceAxisProjector a l ⊗ₖ referenceAxisProjector a r) =
      1 + (if l then (1 : ℂ) else -1) • embedSite (bondLeft e) (pauliMat a) +
        (if r then (1 : ℂ) else -1) • embedSite (bondRight e) (pauliMat a) +
        ((if l then (1 : ℂ) else -1) * (if r then (1 : ℂ) else -1)) •
          embedBond e (pauliMat a ⊗ₖ pauliMat a) := by
  have h :
      (4 : ℂ) • (referenceAxisProjector a l ⊗ₖ referenceAxisProjector a r) =
        1 + (if l then (1 : ℂ) else -1) • (pauliMat a ⊗ₖ 1) +
          (if r then (1 : ℂ) else -1) • (1 ⊗ₖ pauliMat a) +
          ((if l then (1 : ℂ) else -1) * (if r then (1 : ℂ) else -1)) •
            (pauliMat a ⊗ₖ pauliMat a) := by
    ext x y
    have hOne : (1 : Matrix (Fin 2) (Fin 2) ℂ) x.1 y.1 * (1 : Matrix (Fin 2) (Fin 2) ℂ) x.2 y.2 =
        (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) x y :=
      congrArg (fun A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ => A x y)
        Matrix.one_kronecker_one
    cases l <;> cases r <;>
      norm_num [referenceAxisProjector, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul] <;>
      rw [← hOne] <;> ring
  rw [← referenceBondLinear_apply, ← map_smul, h]
  simp only [map_add, map_smul, referenceBondLinear_one, referenceBondLinear_left,
    referenceBondLinear_right]
  simp only [referenceBondLinear_apply]

end
end QMA1D

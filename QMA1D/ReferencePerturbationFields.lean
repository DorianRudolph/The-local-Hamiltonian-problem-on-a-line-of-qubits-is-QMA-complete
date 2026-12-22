import QMA1D.ResponseChainPerturbation
import QMA1D.ReferenceCoreCounterfields
import QMA1D.ReferenceChainXYZ
import QMA1D.PhysicalFixedExchangeGauge

/-! Assemble the two physical perturbations entirely from single-spin field coefficients. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

abbrev ReferencePhysicalFields (m : ℕ) := Fin (referenceChainLength m) → PauliAxis → ℝ

def fieldCoefficientAt {m : ℕ} (q : Fin (referenceChainLength m)) (a : PauliAxis) (c : ℝ) :
    ReferencePhysicalFields m :=
  fun j b => if j = q ∧ b = a then c else 0

/-- Turn single-spin coefficients into the field part of the ordered Hamiltonian. -/
def referenceFieldMatrix (m : ℕ) : ReferencePhysicalFields m →ₗ[ℝ]
    Matrix (SpinConfig 2 (referenceChainLength m)) (SpinConfig 2 (referenceChainLength m)) ℂ where
  toFun h := ∑ q, ∑ a, h q a • embedSite q (pauliMat a)
  map_add' h k := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c h := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_smul, Finset.smul_sum]

private theorem referenceFieldMatrix_single {m : ℕ} (q : Fin (referenceChainLength m))
    (a : PauliAxis) (c : ℝ) :
    referenceFieldMatrix m (fieldCoefficientAt q a c) = (c : ℂ) • embedSite q (pauliMat a) := by
  change (∑ j, ∑ b, (if j = q ∧ b = a then c else 0) • embedSite j (pauliMat b)) = _
  rw [Finset.sum_eq_single q]
  · rw [Finset.sum_eq_single a]
    · simp only [true_and, ite_true, RCLike.real_smul_eq_coe_smul (K := ℂ)] <;> rfl
    · intro b _ hb
      simp [hb]
    · simp
  · intro j _ hj
    simp [hj]
  · simp

private def orderedBlockFieldLift {m : ℕ} (b : ReferenceBlock m) :
    Matrix (ReferenceBlockState b) (ReferenceBlockState b) ℂ →ₗ[ℂ]
      Matrix (SpinConfig 2 (referenceChainLength m)) (SpinConfig 2 (referenceChainLength m)) ℂ where
  toFun A := referenceOrderMatrix m (liftSite b A)
  map_add' A B := by
    have h : liftSite b (A + B) = liftSite b A + liftSite b B := by
      ext x y : 1
      simp only [liftSite_apply_spectators, Matrix.add_apply]
      split_ifs <;> simp
    rw [h, map_add]
  map_smul' c A := by simp only [liftSite_smul, map_smul, RingHom.id_apply]

private theorem orderedBlockFieldLift_site {m : ℕ} (b : ReferenceBlock m)
    (q : Fin (referenceBlockLength b)) (a : PauliAxis) :
    orderedBlockFieldLift b (embedSite q (pauliMat a)) = embedSite (referencePhysicalPosition b q) (pauliMat a) :=
  referenceOrder_liftSite_embedSite b q (pauliMat a)

private theorem responseImagSign_ofReal (j : Fin 6) :
    ((responseImagSign j).re : ℂ) = responseImagSign j := by
  fin_cases j <;> simp [responseImagSign]

/-- Collect the twelve transverse coefficients of every mediator on their physical spin sites. -/
def referenceMediatorDriveCoefficients {m : ℕ} (x : Fin m → Fin 6 → ℂ) : ReferencePhysicalFields m :=
  ∑ e : Fin m, ∑ j : Fin 6,
    let q := referencePhysicalPosition (.inr e) (responseActiveSite j)
    fieldCoefficientAt q (responseRealAxis j) (x e j).re +
      fieldCoefficientAt q (responseImagAxis j) ((x e j).im * (responseImagSign j).re)

theorem referenceMediatorDriveCoefficients_matrix {m : ℕ} (x : Fin m → Fin 6 → ℂ) :
    referenceFieldMatrix m (referenceMediatorDriveCoefficients x) =
      referenceOrderMatrix m (referenceMediatorPerturbation x) := by
  simp only [referenceMediatorDriveCoefficients, referenceMediatorPerturbation, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  change (∑ j : Fin 6, (referenceFieldMatrix m)
      (fieldCoefficientAt (referencePhysicalPosition (.inr e) (responseActiveSite j))
        (responseRealAxis j) (x e j).re +
        fieldCoefficientAt (referencePhysicalPosition (.inr e) (responseActiveSite j))
          (responseImagAxis j) ((x e j).im * (responseImagSign j).re))) =
    orderedBlockFieldLift (Sum.inr e) (responseMediatorFields (x e))
  simp only [responseMediatorFields, map_sum, map_add, map_smul, referenceFieldMatrix_single,
    liftSite_eq_embedSite, Complex.ofReal_mul, responseImagSign_ofReal, smul_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h (a : PauliAxis) := orderedBlockFieldLift_site (Sum.inr e) (responseActiveSite j) a
  have hScale :
      embedSite (n := 10) (responseActiveSite j) (responseImagSign j • pauliMat (responseImagAxis j)) =
        responseImagSign j • embedSite (responseActiveSite j) (pauliMat (responseImagAxis j)) := by
    rw [← liftSite_eq_embedSite, liftSite_smul, liftSite_eq_embedSite]
  rw [h (responseRealAxis j), hScale, map_smul, h (responseImagAxis j), smul_smul]

private theorem referenceCoreControl_embed (a : PauliAxis) :
    referenceCoreControl a = embedSite (d := 2) (n := 3) (if coreControlRight a then 2 else 0) (pauliMat a) := by
  let c := spinBasis 2 3
  change Matrix.reindex c.symm c.symm (Matrix.reindex c c (embedSite _ (pauliMat a))) = _
  exact (Matrix.reindex c c).symm_apply_apply _

/-- Collect the three physical control fields of a single core. -/
def referenceCoreControlCoefficients {m : ℕ} (c : Fin (m + 1)) (f : PauliAxis → ℝ) :
    ReferencePhysicalFields m :=
  ∑ a : PauliAxis,
    fieldCoefficientAt (referencePhysicalPosition (.inl c) (if coreControlRight a then 2 else 0)) a (f a)

theorem referenceCoreControlCoefficients_matrix {m : ℕ} (c : Fin (m + 1)) (f : PauliAxis → ℝ) :
    referenceFieldMatrix m (referenceCoreControlCoefficients c f) =
      referenceOrderMatrix m (liftSite (Sum.inl c) (∑ a : PauliAxis, (f a : ℂ) • referenceCoreControl a)) := by
  change referenceFieldMatrix m (referenceCoreControlCoefficients c f) =
    orderedBlockFieldLift (Sum.inl c) (∑ a : PauliAxis, (f a : ℂ) • referenceCoreControl a)
  simp only [referenceCoreControlCoefficients, map_sum, map_smul, referenceFieldMatrix_single,
    referenceCoreControl_embed]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact congrArg ((f a : ℂ) • ·)
    (orderedBlockFieldLift_site (Sum.inl c) (if coreControlRight a then 2 else 0) a).symm

/-- Add single-spin fields and apply the gauge. The shifted parent contributes only its scalar shift. -/
theorem referencePerturbationFields_gauged (m : ℕ) (h : ReferencePhysicalFields m) :
    matrixPullback (fixedSpinGauge (referenceChainLength m))
      (referenceOrderedH0 m + referenceFieldMatrix m h) =
      (referenceUnitShift m : ℂ) • 1 +
        referenceSpinMatrix (referenceGaugedXYZ m (fun q a => (referenceUnitXYZ m).field q a + h q a)) := by
  have hSum : referenceOrderedH0 m + referenceFieldMatrix m h =
      (referenceUnitShift m : ℂ) • 1 + (referenceSpinMatrix (referenceUnitXYZ m) + referenceFieldMatrix m h) := by
    rw [referenceOrderedH0_eq_referenceUnit]
    abel
  have hOne : matrixPullback (fixedSpinGauge (referenceChainLength m)) 1 = 1 := by
    rw [matrixPullback_eq_mul, Matrix.mul_one, fixedSpinGauge_isometry]
  let J := referenceUnitXYZ m
  let f (q : Fin (referenceChainLength m)) (a : PauliAxis) := J.field q a + h q a
  have hFields : referenceSpinMatrix J + referenceFieldMatrix m h =
      referenceSpinMatrix { J with field := f } := by
    let B := ∑ e, ∑ a, (J.exchange e a : ℂ) • embedBond e (pauliMat a ⊗ₖ pauliMat a)
    let F (z : ReferencePhysicalFields m) :=
      ∑ q, ∑ a, (z q a : ℂ) • embedSite q (pauliMat a)
    change ((0 : ℂ) • 1 + B + F J.field) + referenceFieldMatrix m h = (0 : ℂ) • 1 + B + F f
    have hF : referenceFieldMatrix m h = F h := by
      change (∑ q, ∑ a, h q a • embedSite q (pauliMat a)) = _
      simp only [F, RCLike.real_smul_eq_coe_smul (K := ℂ)] <;> rfl
    rw [hF, zero_smul, zero_add, add_assoc]
    simp only [F, f, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
  have hFields' : referenceSpinMatrix (referenceUnitXYZ m) + referenceFieldMatrix m h =
      referenceSpinMatrix { referenceUnitXYZ m with field := f } := hFields
  rw [hSum, map_add, map_smul, hOne, hFields', referenceGaugedXYZ_matrix]

end

end QMA1D

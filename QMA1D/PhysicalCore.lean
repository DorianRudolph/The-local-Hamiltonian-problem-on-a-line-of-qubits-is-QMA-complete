import QMA1D.CoreFrames
import QMA1D.CoreSpectrum
import QMA1D.PathClifford
import QMA1D.OrderedSiteContact

/-! The physical three-qubit core and its unitary equivalence to the sector model. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

/-- The three-qubit core with its boundary field shifts included. -/
def physicalCoreXYZ : XYZChain 3 where
  scalar := 0
  exchange _ a := if a = .Z then -1 else 1
  field q _ := if q = 0 then 1 else if q = 2 then -1 else 0

/-- The coordinate change from the rotated basis to the physical basis at a site. -/
def coreSiteFrame (q : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  (if q = 1 then pauliZ else 1) * coreUniformRotationᴴ

private theorem coreSiteFrame_isometry (q : Fin 3) : (coreSiteFrame q)ᴴ * coreSiteFrame q = 1 := by
  by_cases h : q = 1
  · rw [coreSiteFrame, if_pos h, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc coreUniformRotation, ← Matrix.mul_assoc pauliZᴴ,
      coreZGauge_unitary, Matrix.one_mul, coreUniformRotation_mul_adjoint]
  · simp [coreSiteFrame, h, coreUniformRotation_mul_adjoint]

private theorem coreBond_endpoints_ne (e : Fin (3 - 1)) : bondLeft e ≠ bondRight e := by
  intro h
  have he := congrArg Fin.val h
  change e.val = e.val + 1 at he
  omega

private def coreBondEmbed (e : Fin (3 - 1)) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ →ₗ[ℂ] Matrix (SpinConfig 2 3) (SpinConfig 2 3) ℂ :=
  liftSitePairLinear (ι := fun _ => Fin 2) (bondLeft e) (bondRight e) (coreBond_endpoints_ne e)

private theorem coreBondEmbed_apply (e : Fin (3 - 1)) (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    coreBondEmbed e A = embedBond e A :=
  liftSitePair_embedBond e (coreBond_endpoints_ne e) A

/-- Linear insertion of a one-qubit field in the three-qubit core. -/
def coreFieldEmbed (q : Fin 3) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (SpinConfig 2 3) (SpinConfig 2 3) ℂ where
  toFun := embedSite q
  map_add' A B := by
    ext x y
    simp only [embedSite, localMatrix, Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c A := by
    ext x y
    simp only [embedSite, localMatrix, Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply,
      smul_ite, smul_zero]

theorem coreFieldEmbed_apply (q : Fin 3) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    coreFieldEmbed q A = embedSite q A := rfl

private def coreSpinHamiltonian (B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (F : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (SpinConfig 2 3) (SpinConfig 2 3) ℂ :=
  coreBondEmbed 0 B + coreBondEmbed 1 B + coreFieldEmbed 0 F - coreFieldEmbed 2 F

theorem coreSumPauliAxes {A : Type*} [AddCommMonoid A] (f : PauliAxis → A) :
    (∑ a, f a) = f .X + (f .Y + f .Z) := by
  change (∑ a ∈ ({.X, .Y, .Z} : Finset PauliAxis), f a) = _
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]

private theorem coreSumBonds {A : Type*} [AddCommMonoid A] (f : Fin (3 - 1) → A) :
    (∑ e, f e) = f 0 + f 1 := Fin.sum_univ_two f

set_option maxHeartbeats 600000 in
private theorem coreXYZ_toMatrix (H : XYZChain 3) (J F : PauliAxis → ℝ)
    (hc : H.scalar = 0) (hJ : ∀ e a, H.exchange e a = J a)
    (hF : ∀ q a, H.field q a = if q = 0 then F a else if q = 2 then -F a else 0) :
    H.toMatrix = Matrix.reindex (spinBasis 2 3) (spinBasis 2 3)
      (coreSpinHamiltonian (∑ a, (J a : ℂ) • (pauliMat a ⊗ₖ pauliMat a))
        (∑ a, (F a : ℂ) • pauliMat a)) := by
  simp only [coreSpinHamiltonian, map_sum, map_smul]
  simp only [XYZChain.toMatrix, hc, hJ, hF, Complex.ofReal_zero, zero_smul, zero_add,
    coreBondEmbed_apply, coreFieldEmbed_apply,
    coreSumBonds, Fin.sum_univ_three, coreSumPauliAxes]
  apply congrArg (Matrix.reindex (spinBasis 2 3) (spinBasis 2 3))
  norm_num [Complex.ofReal_neg, neg_smul] <;> abel

private theorem physicalCoreXYZ_toMatrix :
    physicalCoreXYZ.toMatrix = Matrix.reindex (spinBasis 2 3) (spinBasis 2 3)
      (coreSpinHamiltonian coreSignedBond coreEndpointDirection) := by
  rw [coreXYZ_toMatrix physicalCoreXYZ (fun a => if a = .Z then -1 else 1) (fun _ => 1)
    rfl (fun _ _ => rfl) (fun _ _ => rfl)]
  simp [coreSumPauliAxes, coreSignedBond, coreEndpointDirection, pauliMat, sub_eq_add_neg, add_assoc]

private theorem rotatedCoreXYZ_toMatrix :
    rotatedCoreXYZ.toMatrix = Matrix.reindex (spinBasis 2 3) (spinBasis 2 3)
      (coreSpinHamiltonian coreIsotropicBond ((Real.sqrt 3 : ℂ) • pauliZ)) := by
  rw [coreXYZ_toMatrix rotatedCoreXYZ (fun _ => -1) (fun a => if a = .Z then Real.sqrt 3 else 0)
    rfl (fun _ _ => rfl) (by intro q a; cases a <;> simp [rotatedCoreXYZ])]
  simp [coreSumPauliAxes, coreIsotropicBond, pauliMat, neg_add_rev, add_comm, add_left_comm, add_assoc]

private theorem coreSiteFrame_bond (e : Fin (3 - 1)) :
    matrixPullback (coreSiteFrame (bondLeft e) ⊗ₖ coreSiteFrame (bondRight e)) coreSignedBond =
      coreIsotropicBond := by
  have h (G H : Matrix (Fin 2) (Fin 2) ℂ) :
      (G * coreUniformRotationᴴ) ⊗ₖ (H * coreUniformRotationᴴ) =
        (G ⊗ₖ H) * (coreUniformRotationᴴ ⊗ₖ coreUniformRotationᴴ) :=
    Matrix.mul_kronecker_mul _ _ _ _
  fin_cases e
  · change matrixPullback ((1 * coreUniformRotationᴴ) ⊗ₖ (pauliZ * coreUniformRotationᴴ)) _ = _
    rw [h, ← matrixPullback_comp, coreZGauge_bond_right,
      coreIsotropicBond_invariant _ (by rw [Matrix.conjTranspose_conjTranspose, coreUniformRotation_mul_adjoint])]
  · change matrixPullback ((pauliZ * coreUniformRotationᴴ) ⊗ₖ (1 * coreUniformRotationᴴ)) _ = _
    rw [h, ← matrixPullback_comp, coreZGauge_bond_left,
      coreIsotropicBond_invariant _ (by rw [Matrix.conjTranspose_conjTranspose, coreUniformRotation_mul_adjoint])]

private theorem coreSiteFrame_endpoint (right : Bool) :
    matrixPullback (coreSiteFrame (if right then 2 else 0)) coreEndpointDirection =
      (Real.sqrt 3 : ℂ) • pauliZ := by
  cases right <;>
    change matrixPullback (1 * coreUniformRotationᴴ) coreEndpointDirection = _ <;>
    rw [Matrix.one_mul, matrixPullback_eq_mul, Matrix.conjTranspose_conjTranspose,
      coreUniformRotation_conjugates]

private theorem coreSpin_conjugates :
    matrixPullback (siteTensor coreSiteFrame) (coreSpinHamiltonian coreSignedBond coreEndpointDirection) =
      coreSpinHamiltonian coreIsotropicBond ((Real.sqrt 3 : ℂ) • pauliZ) := by
  have hBond (e : Fin (3 - 1)) :
      matrixPullback (siteTensor coreSiteFrame) (coreBondEmbed e coreSignedBond) =
        coreBondEmbed e coreIsotropicBond := by
    change matrixPullback (siteTensor coreSiteFrame)
      (liftSitePair (bondLeft e) (bondRight e) (coreBond_endpoints_ne e) coreSignedBond) = _
    rw [liftSitePair_compression _ _ _ _ _ coreSiteFrame_isometry, coreSiteFrame_bond]
    rfl
  have hField (right : Bool) :
      matrixPullback (siteTensor coreSiteFrame) (coreFieldEmbed (if right then 2 else 0) coreEndpointDirection) =
        coreFieldEmbed (if right then 2 else 0) ((Real.sqrt 3 : ℂ) • pauliZ) := by
    simp only [coreFieldEmbed_apply, ← liftSite_eq_embedSite]
    rw [matrixPullback_liftSite _ coreSiteFrame_isometry, coreSiteFrame_endpoint]
  have hl := hField false
  have hr := hField true
  change matrixPullback (siteTensor coreSiteFrame) (coreFieldEmbed 0 coreEndpointDirection) =
    coreFieldEmbed 0 ((Real.sqrt 3 : ℂ) • pauliZ) at hl
  change matrixPullback (siteTensor coreSiteFrame) (coreFieldEmbed 2 coreEndpointDirection) =
    coreFieldEmbed 2 ((Real.sqrt 3 : ℂ) • pauliZ) at hr
  simp only [coreSpinHamiltonian, map_add, map_sub, hBond, hl, hr]

/-- The eight-dimensional unitary whose columns express the rotated coordinates in the physical basis. -/
def corePhysicalFrame : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℂ :=
  Matrix.reindex (spinBasis 2 3) (spinBasis 2 3) (siteTensor coreSiteFrame)

theorem corePhysicalFrame_isometry : corePhysicalFrameᴴ * corePhysicalFrame = 1 := by
  rw [corePhysicalFrame, Matrix.conjTranspose_reindex]
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    siteTensor_isometry coreSiteFrame coreSiteFrame_isometry, Matrix.submatrix_one_equiv]

/-- The physical XYZ core is exactly unitarily equivalent to the rotated sector model. -/
theorem physicalCoreXYZ_conjugates :
    matrixPullback corePhysicalFrame physicalCoreXYZ.toMatrix = rotatedCoreXYZ.toMatrix := by
  rw [physicalCoreXYZ_toMatrix, rotatedCoreXYZ_toMatrix, corePhysicalFrame,
    matrixPullback_reindex, coreSpin_conjugates]

theorem physicalCoreXYZ_charpoly :
    physicalCoreXYZ.toMatrix.charpoly = rotatedCoreXYZ.toMatrix.charpoly := by
  rw [← physicalCoreXYZ_conjugates, matrixPullback_eq_mul, Matrix.mul_assoc, Matrix.charpoly_mul_comm,
    Matrix.mul_assoc, mul_eq_one_comm.mp corePhysicalFrame_isometry, Matrix.mul_one]

/-- A single-qubit operator on the chosen physical endpoint, in computational coordinates. -/
def physicalCoreEndpoint (right : Bool) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℂ :=
  Matrix.reindex (spinBasis 2 3) (spinBasis 2 3) (embedSite (if right then 2 else 0) A)

/-- The middle-site gauge leaves the same one-qubit rotation at either endpoint. -/
theorem physicalCoreEndpoint_pullback (right : Bool) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    matrixPullback corePhysicalFrame (physicalCoreEndpoint right A) =
      physicalCoreEndpoint right (matrixPullback coreUniformRotationᴴ A) := by
  have h : coreSiteFrame (if right then 2 else 0) = coreUniformRotationᴴ := by
    cases right <;> norm_num [coreSiteFrame]
  simp only [physicalCoreEndpoint, corePhysicalFrame, matrixPullback_reindex, ← liftSite_eq_embedSite]
  rw [matrixPullback_liftSite _ coreSiteFrame_isometry, h]

theorem physicalCoreXYZ_groundDoublet :
    ∃ a ∈ Set.Ioo (-5 : ℝ) (-4), coreCubic a = 0 ∧
      (Finset.univ.val.map physicalCoreXYZ.toMatrix_isHermitian.eigenvalues).count a = 2 ∧
      ∀ x ∈ Finset.univ.val.map physicalCoreXYZ.toMatrix_isHermitian.eigenvalues, x = a ∨ 2 < x - a := by
  have h := (physicalCoreXYZ.toMatrix_isHermitian.eigenvalues_eq_eigenvalues_iff
    rotatedCoreXYZ.toMatrix_isHermitian).2 physicalCoreXYZ_charpoly
  rw [h]
  exact rotatedCore_groundDoublet

end
end QMA1D

import QMA1D.ResponseOrderedOperator
import QMA1D.ResponseSparseData
import QMA1D.ResponseCalibration

/-! Identification of the integer local blocks and dyadic scalar of the response witness. -/

namespace QMA1D

open Matrix
open scoped Kronecker

set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem response_raw_field (q : Fin 16) (a : PauliAxis) :
    (responseRawFieldCoeff q (responsePauliIndex a) : ℝ) = (referenceUnitXYZ 1).field q a := by
  fin_cases q <;> cases a <;> norm_num [responseRawFieldCoeff, responsePauliIndex,
    referenceUnitXYZ, referenceInteriorXYZ, referenceSiteAxis, referencePairAxis] <;>
    first | decide +kernel | (change (-1 : ℝ) = 0 - 1; norm_num)

private theorem response_raw_bond (q : Fin 15) (a : PauliAxis) :
    (responseRawBondCoeff q (responsePauliIndex a) : ℝ) = (referenceUnitXYZ 1).exchange q a := by
  fin_cases q <;> cases a <;> norm_num [responseRawBondCoeff, responsePauliIndex,
    referenceUnitXYZ, referenceInteriorXYZ, referenceSiteAxis, referencePairAxis, bondLeft, bondRight]

private def responseGaussianPauli : PauliAxis → Matrix (Fin 2) (Fin 2) GaussianInt
  | .X => !![0, 1; 1, 0]
  | .Y => !![0, ⟨0, -1⟩; ⟨0, 1⟩, 0]
  | .Z => !![1, 0; 0, -1]

private def responseGaussianFramePauli (axis : PauliAxis) (a : PauliAxis) :
    Matrix (Fin 2) (Fin 2) GaussianInt :=
  match axis, a with
  | .Z, b => responseGaussianPauli b
  | .X, .X => responseGaussianPauli .Z
  | .X, .Y => -responseGaussianPauli .Y
  | .X, .Z => responseGaussianPauli .X
  | .Y, .X => responseGaussianPauli .Y
  | .Y, .Y => responseGaussianPauli .Z
  | .Y, .Z => responseGaussianPauli .X

private theorem response_gaussian_pauli_map (axis a : PauliAxis) (i j : Fin 2) :
    ((responseGaussianFramePauli axis a i j : GaussianInt) : ℂ) = mediatorFramePauli axis a i j := by
  cases axis <;> cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [responseGaussianFramePauli, responseGaussianPauli, mediatorFramePauli,
      pauliMat, pauliX, pauliY, pauliZ, GaussianInt.toComplex_def']

private def responseGaussianFieldEntry (q : Fin 16) (i j : Fin 2) : GaussianInt :=
  ∑ a : PauliAxis, (responseRawFieldCoeff q (responsePauliIndex a) : GaussianInt) *
    responseGaussianFramePauli (responseOrderedAxis q) a i j

private def responseGaussianBondEntry (q : Fin 15) (i j : Fin 2 × Fin 2) : GaussianInt :=
  ∑ a : PauliAxis, (responseRawBondCoeff q (responsePauliIndex a) : GaussianInt) *
    (responseGaussianFramePauli (responseOrderedAxis (bondLeft q)) a i.1 j.1 *
      responseGaussianFramePauli (responseOrderedAxis (bondRight q)) a i.2 j.2)

/-- The integer one-site blocks from the certificate agree entrywise with the rotated fields. -/
theorem responseCertificateField_verified :
    ∀ (q : Fin 16) (i j : Fin 2), responseCertificateField q i j = responseGaussianFieldEntry q i j := by
  intro q i j
  fin_cases q <;> fin_cases i <;> fin_cases j <;> decide +kernel

/-- The integer bond blocks from the certificate agree entrywise with the rotated exchanges. -/
theorem responseCertificateBond_verified :
    ∀ q (i j : Fin 2 × Fin 2), responseCertificateBond q (finProdFinEquiv i) (finProdFinEquiv j) =
      responseGaussianBondEntry q i j := by
  decide +kernel

noncomputable section

private theorem response_cast_field (q : Fin 16) (a : PauliAxis) :
    ((responseRawFieldCoeff q (responsePauliIndex a) : GaussianInt) : ℂ) =
      ((referenceUnitXYZ 1).field q a : ℂ) := by
  rw [map_intCast]
  exact_mod_cast response_raw_field q a

private theorem response_cast_bond (q : Fin 15) (a : PauliAxis) :
    ((responseRawBondCoeff q (responsePauliIndex a) : GaussianInt) : ℂ) =
      ((referenceUnitXYZ 1).exchange q a : ℂ) := by
  rw [map_intCast]
  exact_mod_cast response_raw_bond q a

private theorem response_field_matrix (q : Fin 16) :
    (responseCertificateField q).map GaussianInt.toComplex =
      ∑ a : PauliAxis, ((referenceUnitXYZ 1).field q a : ℂ) • responseRotatedPauli q a := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply, responseCertificateField_verified, responseGaussianFieldEntry,
    map_sum, map_mul, response_cast_field, response_gaussian_pauli_map, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, responseRotatedPauli]

/-- View the 4-by-4 bond block as a matrix on its two ordered bits. -/
def responseCertificateBondPair (q : Fin 15) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) GaussianInt :=
  (responseCertificateBond q).submatrix finProdFinEquiv finProdFinEquiv

private theorem response_bond_matrix (q : Fin 15) :
    (responseCertificateBondPair q).map GaussianInt.toComplex =
      ∑ a : PauliAxis, ((referenceUnitXYZ 1).exchange q a : ℂ) •
        (responseRotatedPauli (bondLeft q) a ⊗ₖ responseRotatedPauli (bondRight q) a) := by
  apply Matrix.ext
  intro i j
  simp only [responseCertificateBondPair, Matrix.map_apply, Matrix.submatrix_apply,
    responseCertificateBond_verified, responseGaussianBondEntry, map_sum, map_mul,
    response_cast_bond, response_gaussian_pauli_map, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, smul_eq_mul, responseRotatedPauli]

private theorem response_localMatrix_weighted_sum {n d : ℕ} {ι κ : Type*} [Fintype κ]
    (s : Finset (Fin n)) (restrict : SpinConfig d n → ι)
    (c : κ → ℂ) (A : κ → Matrix ι ι ℂ) :
    (∑ k, c k • localMatrix s restrict (A k)) = localMatrix s restrict (∑ k, c k • A k) := by
  apply Matrix.ext
  intro x y
  by_cases h : ∀ j ∉ s, x j = y j <;>
    simp [localMatrix, Matrix.sum_apply, h]

private theorem response_shift_integer :
    responseCertificateShiftNum = 15 * (2 : ℤ)^256 - 2 * responseCalibrationEnergyNum := by
  norm_num [responseCertificateShiftNum, responseCalibrationEnergyNum]

theorem responseCertificateShift_exact :
    (responseCertificateShiftNum : ℂ) / 2 ^ 256 =
      ((15 - 2 * responseCalibrationEnergy : ℝ) : ℂ) := by
  rw [response_shift_integer, responseCalibrationEnergy]
  push_cast
  ring

/-- The certificate assembled as a matrix in the physical, big-endian qubit order. -/
def responseCertificateSpinOperator :
    Matrix (SpinConfig 2 (referenceChainLength 1)) (SpinConfig 2 (referenceChainLength 1)) ℂ :=
  ((responseCertificateShiftNum : ℂ) / 2 ^ 256) • 1 +
    (∑ q : Fin (referenceChainLength 1 - 1),
      embedBond q ((responseCertificateBondPair q).map GaussianInt.toComplex)) +
    (∑ q : Fin (referenceChainLength 1),
      embedSite q ((responseCertificateField q).map GaussianInt.toComplex))

theorem responseOrderedOperator_eq_certificate :
    responseOrderedOperator responseCalibrationEnergy = responseCertificateSpinOperator := by
  have hBonds :
      (∑ q : Fin (referenceChainLength 1 - 1), ∑ a : PauliAxis,
        ((referenceUnitXYZ 1).exchange q a : ℂ) • embedBond q
          (responseRotatedPauli (bondLeft q) a ⊗ₖ responseRotatedPauli (bondRight q) a)) =
      ∑ q : Fin (referenceChainLength 1 - 1),
        embedBond q ((responseCertificateBondPair q).map GaussianInt.toComplex) := by
    refine Finset.sum_congr rfl fun q _ => ?_
    calc
      _ = embedBond q (∑ a : PauliAxis, ((referenceUnitXYZ 1).exchange q a : ℂ) •
          (responseRotatedPauli (bondLeft q) a ⊗ₖ responseRotatedPauli (bondRight q) a)) :=
        response_localMatrix_weighted_sum _ _ _ _
      _ = _ := congrArg (embedBond q) (response_bond_matrix q).symm
  have hFields :
      (∑ q : Fin (referenceChainLength 1), ∑ a : PauliAxis,
        ((referenceUnitXYZ 1).field q a : ℂ) • embedSite q (responseRotatedPauli q a)) =
      ∑ q : Fin (referenceChainLength 1),
        embedSite q ((responseCertificateField q).map GaussianInt.toComplex) := by
    refine Finset.sum_congr rfl fun q _ => ?_
    calc
      _ = embedSite q (∑ a : PauliAxis, ((referenceUnitXYZ 1).field q a : ℂ) • responseRotatedPauli q a) :=
        response_localMatrix_weighted_sum _ _ _ _
      _ = _ := congrArg (embedSite q) (response_field_matrix q).symm
  rw [responseOrderedOperator, responseCertificateSpinOperator, responseCertificateShift_exact, hBonds, hFields]

/-- The certificate's local matrix blocks assemble exactly to the dyadic operator on
the non-vacuum sector used by the physical chart theorem. -/
theorem responseDyadicHamiltonian_eq_certificate :
    responseDyadicHamiltonian responseCalibrationEnergy =
      responseCertificateSpinOperator.submatrix responseExcitedCoordinates responseExcitedCoordinates := by
  rw [responseDyadicHamiltonian_in_physical_order, responseOrderedOperator_eq_certificate]

end

end QMA1D

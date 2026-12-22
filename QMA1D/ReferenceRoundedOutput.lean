import QMA1D.ReferencePerturbationFields
import QMA1D.ReferenceOutputBand
import QMA1D.FixedExchangeRounding
import QMA1D.EncodedBlockCoordinates
import QMA1D.PartIIScale

/-! Energy and eigenvalue multiplicities of the physical fixed-exchange output. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- Add the prescribed fields in block coordinates, then express the output in physical order. -/
def referenceOutputXYZ (m : ℕ) (h : ReferencePhysicalFields m) : XYZChain (referenceChainLength m) :=
  referenceGaugedXYZ m (fun q a => (referenceUnitXYZ m).field q a + h q a)

private theorem referenceOutputXYZ_matrix {m : ℕ} (h : ReferencePhysicalFields m)
    (V : Matrix (ReferenceChainState m) (ReferenceChainState m) ℂ)
    (hV : referenceFieldMatrix m h = referenceOrderMatrix m V) :
    referenceSpinMatrix (referenceOutputXYZ m h) =
      matrixPullback (fixedSpinGauge (referenceChainLength m))
        (referenceOrderMatrix m (referenceChainH0 m + V)) + ((-referenceUnitShift m : ℝ) : ℂ) • 1 := by
  have hg := referencePerturbationFields_gauged m h
  change matrixPullback (fixedSpinGauge (referenceChainLength m))
      (referenceOrderMatrix m (referenceChainH0 m) + referenceFieldMatrix m h) =
    (referenceUnitShift m : ℂ) • 1 + referenceSpinMatrix (referenceOutputXYZ m h) at hg
  rw [hV, ← map_add] at hg
  rw [hg, Complex.ofReal_neg, neg_smul]
  abel

/-- Physical ordering and the exchange gauge preserve the minimum up to the reference scalar. -/
theorem referenceOutputXYZ_energy {m : ℕ} (h : ReferencePhysicalFields m)
    (V : Matrix (ReferenceChainState m) (ReferenceChainState m) ℂ)
    (hV : referenceFieldMatrix m h = referenceOrderMatrix m V) :
    Emin (referenceOutputXYZ m h).toMatrix = Emin (referenceChainH0 m + V) - referenceUnitShift m := by
  let e := (spinBasis 2 (referenceChainLength m)).symm
  let U := fixedSpinGauge (referenceChainLength m)
  let H := referenceChainH0 m + V
  have hU : Uᴴ * U = 1 := fixedSpinGauge_isometry _
  have hSpin : Emin (referenceSpinMatrix (referenceOutputXYZ m h)) =
      Emin (referenceOutputXYZ m h).toMatrix := by
    rw [referenceSpinMatrix_eq_submatrix]
    exact emin_reindex e _
  rw [← hSpin, referenceOutputXYZ_matrix h V hV]
  have ha := emin_affine (matrixPullback U (referenceOrderMatrix m H))
    (show (0 : ℝ) ≤ 1 by norm_num) (-referenceUnitShift m)
  simp only [Complex.ofReal_one, one_smul, one_mul] at ha
  rw [ha, emin_isometric_coordinates U _ hU (mul_eq_one_comm.mp hU)]
  change Emin (Matrix.reindex (referenceBlockConfig m).symm (referenceBlockConfig m).symm H) +
    -referenceUnitShift m = _
  rw [emin_reindex, sub_eq_add_neg]

/-- The isolated spectral band persists for any nearby physical output. -/
theorem referenceOutputXYZ_near_band {m : ℕ} (h : ReferencePhysicalFields m)
    (V : Matrix (ReferenceChainState m) (ReferenceChainState m) ℂ) (hV : V.IsHermitian)
    (hField : referenceFieldMatrix m h = referenceOrderMatrix m V) (R : XYZChain (referenceChainLength m))
    {v : ℝ} (hNorm : ‖V‖ + opNorm (R.toMatrix-(referenceOutputXYZ m h).toMatrix) ≤ v)
    (hGap : v < referenceChainGap / 2) :
    eigenvalueMultiset_band (realEigenvalueMultiset R.toMatrix_isHermitian)
      (2^(m+1)) (v - referenceUnitShift m) (referenceChainGap - v - referenceUnitShift m) := by
  let O := referenceOutputXYZ m h
  let N := referenceChainLength m
  let e := (referenceBlockConfig m).symm
  let U := fixedSpinGauge N
  let Δ := referenceSpinMatrix R - referenceSpinMatrix O
  let D := (referenceOrderMatrix m).symm (matrixPullback Uᴴ Δ)
  have hU : Uᴴ * U = 1 := fixedSpinGauge_isometry N
  have hUU : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hUadj : (Uᴴ)ᴴ * Uᴴ = 1 := by simpa only [Matrix.conjTranspose_conjTranspose] using hUU
  have hUadj' : Uᴴ * (Uᴴ)ᴴ = 1 := by simpa only [Matrix.conjTranspose_conjTranspose] using hU
  have hR : (referenceSpinMatrix R).IsHermitian := by
    rw [referenceSpinMatrix_eq_submatrix]
    exact R.toMatrix_isHermitian.submatrix _
  have hO : (referenceSpinMatrix O).IsHermitian := by
    rw [referenceSpinMatrix_eq_submatrix]
    exact O.toMatrix_isHermitian.submatrix _
  have hD : D.IsHermitian :=
    (matrixPullback_isHermitian Uᴴ (hR.sub hO)).submatrix e
  have hΔ : ‖Δ‖ ≤ opNorm (R.toMatrix-O.toMatrix) := by
    let b := (spinBasis 2 N).symm
    have heq : Δ = Matrix.reindex b b (R.toMatrix - O.toMatrix) := by
      dsimp only [Δ]
      rw [referenceSpinMatrix_eq_submatrix, referenceSpinMatrix_eq_submatrix]
      rfl
    rw [← operatorNorm_eq_l2, heq, operatorNorm_reindex b b]
  have hDnorm : ‖D‖ ≤ ‖Δ‖ := by
    change ‖Matrix.reindex e.symm e.symm (matrixPullback Uᴴ Δ)‖ ≤ _
    rw [← operatorNorm_eq_l2, operatorNorm_reindex e.symm e.symm, operatorNorm_eq_l2]
    exact matrixPullback_norm_le_of_unitary Uᴴ Δ hUadj hUadj'
  have hND : opNorm (V + D) ≤ v := by
    rw [operatorNorm_eq_l2]
    calc
      ‖V + D‖ ≤ ‖V‖ + ‖D‖ := norm_add_le V D
      _ ≤ ‖V‖ + opNorm (R.toMatrix-O.toMatrix) :=
        add_le_add (le_refl _) (hDnorm.trans hΔ)
      _ ≤ v := hNorm
  have hUndo : matrixPullback U (referenceOrderMatrix m D) = Δ := by
    change matrixPullback U (referenceOrderMatrix m ((referenceOrderMatrix m).symm (matrixPullback Uᴴ Δ))) = _
    rw [LinearEquiv.apply_symm_apply, matrixPullback_comp, hU, matrixPullback_eq_mul,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have hRe : referenceSpinMatrix R =
      matrixPullback U (Matrix.reindex e e (referenceChainH0 m + (V + D))) +
        ((-referenceUnitShift m : ℝ) : ℂ) • 1 := by
    change referenceSpinMatrix R =
      matrixPullback U (referenceOrderMatrix m (referenceChainH0 m + (V + D))) +
        ((-referenceUnitShift m : ℝ) : ℂ) • 1
    rw [← add_assoc, map_add, map_add, hUndo]
    have hg := referenceOutputXYZ_matrix h V hField
    change referenceSpinMatrix O =
      matrixPullback U (referenceOrderMatrix m (referenceChainH0 m + V)) +
        ((-referenceUnitShift m : ℝ) : ℂ) • 1 at hg
    rw [add_right_comm, ← hg]
    dsimp only [Δ]
    abel
  have hBand := referenceChain_output_band m (V + D) (hV.add hD)
    e U hUU (-referenceUnitShift m) v hND hGap hR hRe
  have hMat : referenceSpinMatrix R = Matrix.reindex (spinBasis 2 N).symm (spinBasis 2 N).symm R.toMatrix :=
    referenceSpinMatrix_eq_submatrix R
  have hSpec : realEigenvalueMultiset hR = realEigenvalueMultiset R.toMatrix_isHermitian := by
    rw [← realEigenvalueMultiset_roots hR, hMat, Matrix.charpoly_reindex, realEigenvalueMultiset_roots]
  rw [hSpec] at hBand
  simpa only [sub_eq_add_neg] using hBand

/-- Transport dyadic field rounding back to the reference coordinates before applying the
spectral band bound. The multiplicities refer to the scalarless output matrix. -/
theorem referenceOutputXYZ_rounded_band {m : ℕ} (h : ReferencePhysicalFields m)
    (V : Matrix (ReferenceChainState m) (ReferenceChainState m) ℂ) (hV : V.IsHermitian)
    (hField : referenceFieldMatrix m h = referenceOrderMatrix m V) (bits : ℕ) {v : ℝ}
    (hNorm : ‖V‖ + 3 * (referenceChainLength m : ℝ) / (2 : ℝ)^bits ≤ v)
    (hGap : v < referenceChainGap / 2) :
    eigenvalueMultiset_band
      (realEigenvalueMultiset (xyzRoundFields bits (referenceOutputXYZ m h)).toMatrix_isHermitian)
      (2^(m+1)) (v - referenceUnitShift m) (referenceChainGap - v - referenceUnitShift m) :=
  referenceOutputXYZ_near_band h V hV hField _
    ((add_le_add (le_refl ‖V‖) (xyzRoundFields_opNorm_error bits _)).trans hNorm) hGap

end

end QMA1D

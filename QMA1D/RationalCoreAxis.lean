import QMA1D.RationalTwoLevelAxis
import QMA1D.ReferenceRationalCounterfieldError
import QMA1D.ReferenceLongitudinalControl

/-! Compute the rotation and the longitudinal strength from the rational polar basis. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def referenceCanonicalZRat (p : ℕ) : Matrix (Fin 2) (Fin 2) GaussianRat :=
  referenceRationalControlCompression (responseRationalCoreBasis p) .Z

def referenceCoreZScalarRat (p : ℕ) : ℚ :=
  ((referenceCanonicalZRat p 0 0).re+(referenceCanonicalZRat p 1 1).re)/2

def referenceCoreZX (p : ℕ) : ℚ := (referenceCanonicalZRat p 0 1).re
def referenceCoreZY (p : ℕ) : ℚ := -(referenceCanonicalZRat p 0 1).im
def referenceCoreZZ (p : ℕ) : ℚ := ((referenceCanonicalZRat p 0 0).re-(referenceCanonicalZRat p 1 1).re)/2

def referenceCoreZRotationRat (b : Bool) (p : ℕ) : Matrix (Fin 2) (Fin 2) GaussianRat :=
  twoLevelAxisBasisRat b p (referenceCoreZX p) (referenceCoreZY p) (referenceCoreZZ p)

def referenceCoreZSplittingRat (p : ℕ) : ℚ :=
  twoLevelRadiusRat p (referenceCoreZX p) (referenceCoreZY p) (referenceCoreZZ p)

noncomputable section

def referenceCanonicalZ : Matrix (Fin 2) (Fin 2) ℂ :=
  matrixPullback referenceCanonicalCore (referenceCoreControl .Z)

theorem referenceCanonicalZ_isHermitian : referenceCanonicalZ.IsHermitian := by
  apply matrixPullback_isHermitian
  let e := spinBasis 2 3
  have h : referenceCoreControl .Z=embedSite (d := 2) (n := 3) 0 pauliZ := by
    change (Matrix.reindex e.symm e.symm) ((Matrix.reindex e e) (embedSite (d := 2) (n := 3) 0 pauliZ)) = _
    exact (Matrix.reindex e e).symm_apply_apply _
  rw [h,← liftSite_eq_embedSite]
  exact liftSite_isHermitian _ (pauliMat_isHermitian .Z)

theorem referenceCanonicalZ_nonscalar (z : ℂ) : referenceCanonicalZ≠z • 1 := by
  intro h
  let U := referenceCanonicalBasisChange
  let A := referenceCoreControl .Z
  let R := referenceCalibratedCore
  have hU : U*Uᴴ=1 := mul_eq_one_comm.mp referenceCanonicalBasisChange_isometry
  have hEq : matrixPullback U (matrixPullback R A)=referenceCanonicalZ := by
    rw [matrixPullback_comp,referenceCanonicalBasisChange_encoding]
    rfl
  apply referenceCore_z_nonscalar z
  calc
    _ = matrixPullback Uᴴ (matrixPullback U (matrixPullback R A)) := by
      rw [matrixPullback_comp,hU]
      change matrixPullback R A=(1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ*matrixPullback R A*1
      rw [Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
    _ = _ := by
      rw [hEq,h,map_smul,matrixPullback_eq_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_one,hU]

theorem referenceCanonicalZRat_error (p : ℕ) :
    ‖(referenceCanonicalZRat p).map gaussianRatComplex-referenceCanonicalZ‖≤3/(2 : ℝ)^p := by
  let R := responseSourceBasisReindex ((responseRationalCoreBasis p).map gaussianRatComplex)
  let S := referenceCanonicalCore
  have hN : ‖S‖≤1 := (operatorNorm_eq_l2 S).symm.trans_le
    (operatorNorm_isometry_le_one S referenceCanonicalCore_isometry)
  have hE := referenceRationalBasis_norm_difference p
  have hR : ‖R‖≤2 := by
    have h := norm_add_le (R-S) S
    rw [sub_add_cancel] at h
    exact h.trans ((add_le_add (hE.trans (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)))
      hN).trans_eq (by norm_num))
  rw [referenceCanonicalZRat,referenceRationalControlCompression_exact,referenceCanonicalZ]
  exact (referenceCoreCompression_difference R S hR hN .Z).trans
    ((mul_le_mul_of_nonneg_left hE (by norm_num)).trans_eq (by ring))

private theorem referenceCanonicalZRat_entry_converges (i j : Fin 2) :
    GaussianRationalConvergence (fun p => referenceCanonicalZRat p i j) (referenceCanonicalZ i j) := by
  have h (p : ℕ) : ‖((referenceCanonicalZRat p).map gaussianRatComplex-referenceCanonicalZ) i j‖≤3/(2 : ℝ)^p := by
    refine (matrix_entry_norm_le_operatorNorm _ _ _).trans ?_
    rw [operatorNorm_eq_l2]
    exact referenceCanonicalZRat_error p
  refine ⟨⟨3,0,by norm_num,fun p _ => ?_⟩,⟨3,0,by norm_num,fun p _ => ?_⟩⟩
  · simpa only [Matrix.sub_apply,Matrix.map_apply,Complex.sub_re,gaussianRatComplex_re] using
      (Complex.abs_re_le_norm _).trans (h p)
  · simpa only [Matrix.sub_apply,Matrix.map_apply,Complex.sub_im,gaussianRatComplex_im] using
      (Complex.abs_im_le_norm _).trans (h p)

theorem referenceCoreZRat_converges :
    ∃ (b : Bool) (U : Matrix (Fin 2) (Fin 2) ℂ) (μ κ : ℝ), 0<κ ∧ Uᴴ*U=1 ∧
      referenceCanonicalZ=(μ : ℂ) • 1+(κ : ℂ) • rotatedLogicalPauli U .Z ∧
      (∀ i j, GaussianRationalConvergence (fun p => referenceCoreZRotationRat b p i j) (U i j)) ∧
      RationalConvergence referenceCoreZScalarRat μ ∧ RationalConvergence referenceCoreZSplittingRat κ := by
  let A := referenceCanonicalZ
  let x := twoLevelX A
  let y := twoLevelY A
  let z := twoLevelZ A
  let b := decide (0≤z)
  let U := twoLevelRotation A
  let μ := twoLevelScalar A
  let κ := twoLevelSplitting A
  obtain ⟨hκ,hU,hAxis⟩ := twoLevelRotation_decomposition A referenceCanonicalZ_isHermitian referenceCanonicalZ_nonscalar
  have hp : 0<x^2+y^2+z^2 := Real.sqrt_pos.mp hκ
  have hb : if b then 0≤z else z≤0 := by
    by_cases h : 0≤z
    · simp [b,h]
    · simp [b,h,le_of_not_ge h]
  have hX : RationalConvergence referenceCoreZX x := (referenceCanonicalZRat_entry_converges 0 1).1
  have hY : RationalConvergence referenceCoreZY y := (referenceCanonicalZRat_entry_converges 0 1).2.neg
  have h₀ := (referenceCanonicalZRat_entry_converges 0 0).1
  have h₁ := (referenceCanonicalZRat_entry_converges 1 1).1
  have hHalf : RationalConvergence (fun _ => (1/2 : ℚ)) (1/2 : ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using RationalConvergence.constant (1/2 : ℚ)
  have hZ : RationalConvergence referenceCoreZZ z := by
    unfold referenceCoreZZ z twoLevelZ
    simpa only [A,div_eq_mul_inv,one_mul] using (h₀.sub h₁).mul hHalf
  have hμ : RationalConvergence referenceCoreZScalarRat μ := by
    unfold referenceCoreZScalarRat μ twoLevelScalar
    simpa only [A,div_eq_mul_inv,one_mul] using (h₀.add h₁).mul hHalf
  refine ⟨b,U,μ,κ,hκ,hU,hAxis,twoLevelAxisBasisRat_convergence b hX hY hZ hp hb,hμ,?_⟩
  exact (((hX.square.add hY.square).add hZ.square).sqrt hp)

theorem referenceCoreZ_calibrated_axis (U : Matrix (Fin 2) (Fin 2) ℂ) (μ κ : ℝ) (hκ : κ≠0)
    (h : referenceCanonicalZ=(μ : ℂ) • 1+(κ : ℂ) • rotatedLogicalPauli U .Z) (t : ℝ) :
    matrixPullback referenceCalibratedCore (((t/κ : ℝ) : ℂ) • referenceCoreControl .Z)=
      ((t*μ/κ : ℝ) : ℂ) • 1+(t : ℂ) • rotatedLogicalPauli (referenceCanonicalBasisChange*U) .Z := by
  let V := referenceCanonicalBasisChange
  let A := referenceCoreControl .Z
  let R := referenceCalibratedCore
  have hV : V*Vᴴ=1 := mul_eq_one_comm.mp referenceCanonicalBasisChange_isometry
  have hEq : matrixPullback V (matrixPullback R A)=referenceCanonicalZ := by
    rw [matrixPullback_comp,referenceCanonicalBasisChange_encoding]
    rfl
  have hBack : matrixPullback R A=matrixPullback Vᴴ referenceCanonicalZ := by
    rw [← hEq,matrixPullback_comp,hV]
    change matrixPullback R A=(1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ*matrixPullback R A*1
    rw [Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  have hI : matrixPullback Vᴴ (1 : Matrix (Fin 2) (Fin 2) ℂ)=1 := by
    rw [matrixPullback_eq_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_one,hV]
  have hP : matrixPullback Vᴴ (rotatedLogicalPauli U .Z)=rotatedLogicalPauli (V*U) .Z := by
    rw [matrixPullback_eq_mul,Matrix.conjTranspose_conjTranspose,rotatedLogicalPauli,rotatedLogicalPauli,
      Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  change matrixPullback R (((t/κ : ℝ) : ℂ) • A)=_
  rw [map_smul,hBack,h,map_add,map_smul,map_smul,hI,hP,smul_add,smul_smul,smul_smul,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,div_mul_cancel₀ _ hκ]
  congr 2
  ring

end
end QMA1D

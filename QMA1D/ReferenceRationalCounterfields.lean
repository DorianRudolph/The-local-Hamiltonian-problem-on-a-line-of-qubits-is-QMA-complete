import QMA1D.ReferenceCanonicalGround
import QMA1D.ResponseRationalCoreBasis
import QMA1D.RationalLinearSolveBits

/-! The three physical core fields are calibrated by a rational three-dimensional solve. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def gaussianRatPauli : PauliAxis → Matrix (Fin 2) (Fin 2) GaussianRat
  | .X => !![0,1;1,0]
  | .Y => !![0,⟨0,-1⟩;⟨0,1⟩,0]
  | .Z => !![1,0;0,-1]

theorem gaussianRatPauli_exact (a : PauliAxis) : (gaussianRatPauli a).map gaussianRatComplex=pauliMat a := by
  ext i j : 1
  cases a <;> fin_cases i <;> fin_cases j <;>
    simp [gaussianRatPauli,pauliMat,pauliX,pauliY,pauliZ,Complex.ext_iff]

def referenceRationalCoreControl (a : PauliAxis) : Matrix (Fin 8) (Fin 8) GaussianRat :=
  let q : Fin 3 := if coreControlRight a then 2 else 0
  Matrix.of fun i j =>
    if ∀ s : Fin 3, s≠q → responseCoreBits i s=responseCoreBits j s then
      gaussianRatPauli a (responseCoreBits i q) (responseCoreBits j q) else 0

def referenceRationalControlCompression (W : Matrix (Fin 8) (Fin 2) GaussianRat) (a : PauliAxis) :
    Matrix (Fin 2) (Fin 2) GaussianRat :=
  Wᴴ*referenceRationalCoreControl a*W

def referenceRationalFieldMatrix (W : Matrix (Fin 8) (Fin 2) GaussianRat) :
    Matrix PauliAxis PauliAxis ℚ :=
  Matrix.of fun a b => (gaussianRatPauli a * referenceRationalControlCompression W b).trace.re / 2

def corePauliDeterminant {R : Type*} [CommRing R] (M : Matrix PauliAxis PauliAxis R) : R :=
  M .X .X * M .Y .Y * M .Z .Z - M .X .X * M .Y .Z * M .Z .Y
    - M .X .Y * M .Y .X * M .Z .Z + M .X .Y * M .Y .Z * M .Z .X
    + M .X .Z * M .Y .X * M .Z .Y - M .X .Z * M .Y .Y * M .Z .X

private def corePauliAxisEquiv : Fin 3 ≃ PauliAxis where
  toFun := ![.X,.Y,.Z]
  invFun | .X => 0 | .Y => 1 | .Z => 2
  left_inv := by decide
  right_inv := by decide

theorem corePauliDeterminant_exact {R : Type*} [CommRing R] (M : Matrix PauliAxis PauliAxis R) :
    corePauliDeterminant M = M.det := by
  rw [← Matrix.det_submatrix_equiv_self corePauliAxisEquiv M, Matrix.det_fin_three]
  rfl

def referenceRationalFieldSolve (W : Matrix (Fin 8) (Fin 2) GaussianRat) (k : PauliAxis → ℚ) :
    PauliAxis → ℚ :=
  let M := referenceRationalFieldMatrix W
  let d := corePauliDeterminant M
  fun a => corePauliDeterminant (M.updateCol a k) / d

theorem referenceRationalFieldSolve_exact (W : Matrix (Fin 8) (Fin 2) GaussianRat) (k : PauliAxis → ℚ)
    (h : IsUnit (referenceRationalFieldMatrix W).det) :
    referenceRationalFieldSolve W k=(referenceRationalFieldMatrix W)⁻¹.mulVec k := by
  funext a
  change corePauliDeterminant ((referenceRationalFieldMatrix W).updateCol a k) /
    corePauliDeterminant (referenceRationalFieldMatrix W) = _
  rw [corePauliDeterminant_exact,corePauliDeterminant_exact,← Matrix.cramer_apply,
    ← Matrix.det_smul_inv_mulVec_eq_cramer _ _ h, Pi.smul_apply,smul_eq_mul]
  have hD := isUnit_iff_ne_zero.mp h
  field_simp

noncomputable section

theorem referenceRationalCoreControl_exact (a : PauliAxis) :
    (referenceRationalCoreControl a).map gaussianRatComplex =
      (referenceCoreControl a).submatrix responseCoreBasis responseCoreBasis := by
  let e := spinBasis 2 3
  let q : Fin 3 := if coreControlRight a then 2 else 0
  have h : referenceCoreControl a = embedSite q (pauliMat a) := by
    change Matrix.reindex e.symm e.symm (Matrix.reindex e e (embedSite q (pauliMat a)))=_
    exact (Matrix.reindex e e).symm_apply_apply _
  rw [h,← gaussianRatPauli_exact a]
  ext i j : 1
  simp only [Matrix.map_apply,Matrix.submatrix_apply,referenceRationalCoreControl,Matrix.of_apply,
    embedSite,localMatrix,Finset.mem_singleton,responseCoreBasis_apply]
  change gaussianRatComplex (if ∀ s : Fin 3, s≠q → responseCoreBits i s=responseCoreBits j s then
    gaussianRatPauli a (responseCoreBits i q) (responseCoreBits j q) else 0) =
    (if ∀ s : Fin 3, s≠q → responseCoreBits i s=responseCoreBits j s then
      gaussianRatComplex (gaussianRatPauli a (responseCoreBits i q) (responseCoreBits j q)) else 0)
  split_ifs <;> simp_all

theorem referenceRationalControlCompression_exact (W : Matrix (Fin 8) (Fin 2) GaussianRat) (a : PauliAxis) :
    (referenceRationalControlCompression W a).map gaussianRatComplex =
      matrixPullback (responseSourceBasisReindex (W.map gaussianRatComplex)) (referenceCoreControl a) := by
  rw [referenceRationalControlCompression,Matrix.map_mul,Matrix.map_mul,
    Matrix.conjTranspose_map _ gaussianRatComplex_star,referenceRationalCoreControl_exact]
  let e := responseCoreBasis
  let f := Equiv.refl (Fin 2)
  let A := referenceCoreControl a
  let M := W.map gaussianRatComplex
  have h := matrixPullback_reindex e f M (A.submatrix e e)
  have he : Matrix.reindex e e (A.submatrix e e)=A := (Matrix.reindex e.symm e.symm).symm_apply_apply A
  rw [he] at h
  exact h.symm

theorem referenceRationalFieldMatrix_exact (W : Matrix (Fin 8) (Fin 2) GaussianRat) (a b : PauliAxis) :
    (referenceRationalFieldMatrix W a b : ℝ)=
      (corePauliCoordinate a
        (matrixPullback (responseSourceBasisReindex (W.map gaussianRatComplex)) (referenceCoreControl b))).re := by
  simp only [referenceRationalFieldMatrix,Matrix.of_apply,Rat.cast_div,Rat.cast_ofNat]
  change ((gaussianRatComplex (gaussianRatPauli a * referenceRationalControlCompression W b).trace).re)/2=_
  have hTrace (M : Matrix (Fin 2) (Fin 2) GaussianRat) :
      gaussianRatComplex M.trace=(M.map gaussianRatComplex).trace := by
    simp only [Matrix.trace,Matrix.diag,Matrix.map_apply,map_sum]
  rw [hTrace,Matrix.map_mul,gaussianRatPauli_exact,referenceRationalControlCompression_exact]
  change _ = (((pauliMat a *
    matrixPullback (responseSourceBasisReindex (W.map gaussianRatComplex)) (referenceCoreControl b)).trace)/2).re
  simp only [Complex.div_ofNat_re]

def referenceCanonicalFieldMatrix : Matrix PauliAxis PauliAxis ℝ :=
  Matrix.of fun a b => (corePauliCoordinate a (matrixPullback referenceCanonicalCore (referenceCoreControl b))).re

private theorem corePauliCoordinate_basis (a b : PauliAxis) :
    corePauliCoordinate a (pauliMat b) = if a=b then 1 else 0 := by
  cases a <;> cases b <;>
    norm_num [corePauliCoordinate,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,
      pauliMat,pauliX,pauliY,pauliZ,Complex.I_sq]

private theorem corePauliCoordinate_identity (a : PauliAxis) :
    corePauliCoordinate a (1 : Matrix (Fin 2) (Fin 2) ℂ)=0 := by
  change (pauliMat a * 1).trace / 2=0
  rw [Matrix.mul_one]
  cases a <;> norm_num [pauliMat,pauliX,pauliY,pauliZ,Matrix.trace,Fin.sum_univ_two]

private theorem referenceCanonicalFieldMatrix_apply (k : PauliAxis → ℝ) (a : PauliAxis) :
    referenceCanonicalFieldMatrix.mulVec k a =
      (corePauliCoordinate a (matrixPullback referenceCanonicalCore
        (∑ b, (k b : ℂ) • referenceCoreControl b))).re := by
  simp only [Matrix.mulVec,dotProduct,referenceCanonicalFieldMatrix,Matrix.of_apply,map_sum,map_smul,
    Complex.re_sum,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

theorem referenceCanonicalFieldMatrix_isUnit : IsUnit referenceCanonicalFieldMatrix := by
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro k
  let K : Matrix (Fin 2) (Fin 2) ℂ := ∑ b, (k b : ℂ) • pauliMat b
  have hK : K.IsHermitian := by
    unfold K
    rw [Matrix.IsHermitian,Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun a _ => by
      rw [Matrix.conjTranspose_smul,(pauliMat_isHermitian a).eq,Complex.star_def,Complex.conj_ofReal]
  obtain ⟨f,ν,hF⟩ := referenceCanonicalCore_synthesize hK
  refine ⟨f,funext fun a => ?_⟩
  rw [referenceCanonicalFieldMatrix_apply,hF]
  simp only [K,map_add,map_smul,map_sum,corePauliCoordinate_identity,smul_zero,add_zero,corePauliCoordinate_basis,
    smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Complex.ofReal_re,eq_comm]

def referenceCanonicalFieldSolve (k : PauliAxis → ℝ) : PauliAxis → ℝ :=
  referenceCanonicalFieldMatrix⁻¹.mulVec k

theorem referenceCanonicalFieldSolve_exact (k : PauliAxis → ℝ) (a : PauliAxis) :
    (corePauliCoordinate a (matrixPullback referenceCanonicalCore
      (∑ b, (referenceCanonicalFieldSolve k b : ℂ) • referenceCoreControl b))).re = k a := by
  rw [← referenceCanonicalFieldMatrix_apply, referenceCanonicalFieldSolve,Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det (A := referenceCanonicalFieldMatrix)).mp referenceCanonicalFieldMatrix_isUnit),
    Matrix.one_mulVec]

end
end QMA1D

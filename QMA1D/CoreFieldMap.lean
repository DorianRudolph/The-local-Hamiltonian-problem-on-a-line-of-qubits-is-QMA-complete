import QMA1D.PhysicalCore
import QMA1D.CoreEncoding
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The three physical control fields generate all traceless logical core fields. -/

namespace QMA1D

open Matrix Complex
open scoped ComplexConjugate

noncomputable section

/-- The traceless coordinate along one Pauli axis. -/
def corePauliCoordinate (a : PauliAxis) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ where
  toFun A := (pauliMat a * A).trace / 2
  map_add' A B := by rw [Matrix.mul_add, Matrix.trace_add, add_div]
  map_smul' c A := by
    simp only [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply, smul_eq_mul, mul_div_assoc]

private theorem corePauli_expansion (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (A.trace / 2) • 1 + ∑ a, corePauliCoordinate a A • pauliMat a = A := by
  rw [coreSumPauliAxes]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [corePauliCoordinate, Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, pauliMat, pauliX, pauliY, pauliZ, smul_eq_mul] <;>
    (try ring_nf) <;>
    (try rw [Complex.I_sq]) <;> ring

private theorem corePauliCoordinate_pauli (a b : PauliAxis) :
    corePauliCoordinate a (pauliMat b) = if a = b then 1 else 0 := by
  cases a <;> cases b <;>
    norm_num [corePauliCoordinate, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
      pauliMat, pauliX, pauliY, pauliZ, Complex.I_sq]

private theorem corePauliCoordinate_ofReal (a : PauliAxis) {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) : ((corePauliCoordinate a A).re : ℂ) = corePauliCoordinate a A := by
  have ht : conj (pauliMat a * A).trace = (pauliMat a * A).trace := by
    change star (pauliMat a * A).trace = _
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq,
      (pauliMat_isHermitian a).eq, Matrix.trace_mul_comm]
  have h : conj (corePauliCoordinate a A) = corePauliCoordinate a A := by
    change conj ((pauliMat a * A).trace / 2) = _
    simp only [corePauliCoordinate, LinearMap.coe_mk, AddHom.coe_mk, map_div₀, ht, map_ofNat]
  apply Complex.ext
  · simp
  · simpa only [Complex.ofReal_im] using (Complex.conj_eq_iff_im.mp h).symm

private theorem corePauli_trace_zero (a : PauliAxis) : (pauliMat a).trace = 0 := by
  cases a <;> norm_num [pauliMat, pauliX, pauliY, pauliZ, Matrix.trace, Fin.sum_univ_two]

private theorem core_ofReal_sum {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    ((∑ i, f i : ℝ) : ℂ) = ∑ i, (f i : ℂ) := map_sum Complex.ofRealHom _ _

private def coreEndpointInSectors (right : Bool) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix RotatedCoreSector RotatedCoreSector ℂ :=
  (Matrix.reindexLinearEquiv ℂ ℂ rotatedCoreBasis.symm rotatedCoreBasis.symm).toLinearMap.comp
    (coreFieldEmbed (if right then 2 else 0))

private theorem coreEndpointInSectors_apply (right : Bool) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    coreEndpointInSectors right A =
      Matrix.reindex rotatedCoreBasis.symm rotatedCoreBasis.symm (embedSite (if right then 2 else 0) A) :=
  rfl

private theorem coreDoublet_endpoint_general (v : Fin 3 → ℝ) (hv : ∑ q, v q ^ 2 = 1)
    (right : Bool) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    matrixPullback (coreDoubletEmbedding v) (coreEndpointInSectors right A) =
      (A.trace / 2 + ∑ a, corePauliCoordinate a A * (coreEndpointShift v right a : ℂ)) • 1 +
        ∑ a, (corePauliCoordinate a A * (coreEndpointGain v a : ℂ)) • pauliMat a := by
  let L := (matrixPullback (coreDoubletEmbedding v)).comp (coreEndpointInSectors right)
  have hOne : L 1 = 1 := by
    change matrixPullback (coreDoubletEmbedding v) (coreEndpointInSectors right 1) = _
    rw [coreEndpointInSectors_apply, ← liftSite_eq_embedSite, liftSite_one]
    rw [Matrix.reindex_apply, Matrix.submatrix_one_equiv, matrixPullback_eq_mul, Matrix.mul_one,
      coreDoubletEmbedding_isometry v hv]
  have hPauli (a) : L (pauliMat a) =
      (coreEndpointShift v right a : ℂ) • 1 + (coreEndpointGain v a : ℂ) • pauliMat a :=
    rotatedCoreEndpoint_compress v right a
  change L A = _
  calc
    _ = L ((A.trace / 2) • 1 + ∑ a, corePauliCoordinate a A • pauliMat a) :=
      congrArg L (corePauli_expansion A).symm
    _ = _ := by
      simp only [map_add, map_smul, map_sum, hOne, hPauli, smul_add, smul_smul, Finset.sum_add_distrib,
        Finset.sum_smul, add_smul, add_assoc]

/-- Rotate a physical one-qubit field to the common frame of the two endpoints. -/
def coreRotateField : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  matrixPullback coreUniformRotationᴴ

private theorem coreRotateField_apply (A : Matrix (Fin 2) (Fin 2) ℂ) :
    coreRotateField A = coreUniformRotation * A * coreUniformRotationᴴ := by
  simp only [coreRotateField, matrixPullback_eq_mul, Matrix.conjTranspose_conjTranspose]

private theorem coreRotateField_isHermitian {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    (coreRotateField A).IsHermitian := by
  rw [Matrix.IsHermitian, coreRotateField_apply, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]

private theorem coreRotateField_trace (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (coreRotateField A).trace = A.trace := by
  rw [coreRotateField_apply, Matrix.trace_mul_cycle, coreUniformRotation_adjoint_mul, Matrix.one_mul]

/-- The three physical control fields use the right endpoint for X and the left endpoint for Y and Z. -/
def coreControlRight (a : PauliAxis) : Bool := decide (a = .X)

/-- Columns of the logical traceless field map in the canonical core basis. -/
def physicalCoreFieldMatrix (x : ℝ) : Matrix PauliAxis PauliAxis ℝ :=
  fun a b => coreEndpointGain (coreNormalizedExcitation x) a *
    (corePauliCoordinate a (coreRotateField (pauliMat b))).re

private def coreFieldMix (f : PauliAxis → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ a, (f a : ℂ) • pauliMat a

private theorem coreFieldMix_isHermitian (f : PauliAxis → ℝ) : (coreFieldMix f).IsHermitian := by
  rw [Matrix.IsHermitian, coreFieldMix, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (pauliMat_isHermitian a).eq]

private theorem physicalCoreFieldMatrix_mulVec (x : ℝ) (f : PauliAxis → ℝ) (a : PauliAxis) :
    ((physicalCoreFieldMatrix x).mulVec f) a =
      coreEndpointGain (coreNormalizedExcitation x) a *
        (corePauliCoordinate a (coreRotateField (coreFieldMix f))).re := by
  simp only [Matrix.mulVec, dotProduct, physicalCoreFieldMatrix, coreFieldMix, map_sum, map_smul,
    smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The physical mixed-endpoint controls have a nonsingular real traceless field map. -/
theorem physicalCoreFieldMatrix_isUnit {x : ℝ} (hx : x < -4) : IsUnit (physicalCoreFieldMatrix x) := by
  have hKer (f : PauliAxis → ℝ) (hf : (physicalCoreFieldMatrix x).mulVec f = 0) : f = 0 := by
    let T := coreRotateField (coreFieldMix f)
    have hT := coreRotateField_isHermitian (coreFieldMix_isHermitian f)
    have ht : T.trace = 0 := by
      simp [T, coreRotateField_trace, coreFieldMix, Matrix.trace_sum, Matrix.trace_smul, corePauli_trace_zero]
    have hZero (a : PauliAxis) : corePauliCoordinate a T = 0 := by
      have h := congrFun hf a
      rw [physicalCoreFieldMatrix_mulVec] at h
      have hre := (mul_eq_zero.mp h).resolve_left (coreEndpointGain_pos hx a).ne'
      rw [← corePauliCoordinate_ofReal a hT, hre, Complex.ofReal_zero]
    have hT0 : T = 0 := by
      rw [← corePauli_expansion T]
      simp [ht, hZero]
    have hM : coreFieldMix f = 0 := by
      have h := congrArg (matrixPullback coreUniformRotation) hT0
      rw [map_zero] at h
      change matrixPullback coreUniformRotation (matrixPullback coreUniformRotationᴴ (coreFieldMix f)) = 0 at h
      rwa [matrixPullback_comp, coreUniformRotation_adjoint_mul, matrixPullback_eq_mul,
        Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at h
    funext a
    have hc := congrArg (corePauliCoordinate a) hM
    simp only [coreFieldMix, map_sum, map_smul, corePauliCoordinate_pauli, map_zero, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hc
    exact_mod_cast hc
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro f g h
  apply sub_eq_zero.mp
  exact hKer (f - g) (by rw [Matrix.mulVec_sub, h, sub_self])

private abbrev coreSectorIndex := rotatedCoreBasis.trans (spinBasis 2 3)

/-- The computational-basis encoding of the normalized doublet in the physical core. -/
def physicalCoreEncoding (x : ℝ) : Matrix (Fin (2 ^ 3)) (Fin 2) ℂ :=
  corePhysicalFrame *
    Matrix.reindex coreSectorIndex (Equiv.refl _) (coreDoubletEmbedding (coreNormalizedExcitation x))

theorem physicalCoreEncoding_isometry (x : ℝ) : (physicalCoreEncoding x)ᴴ * physicalCoreEncoding x = 1 := by
  let W := Matrix.reindex coreSectorIndex (Equiv.refl _) (coreDoubletEmbedding (coreNormalizedExcitation x))
  have hW : Wᴴ * W = 1 := by
    dsimp only [W]
    rw [Matrix.conjTranspose_reindex]
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      coreDoubletEmbedding_isometry _ (coreNormalizedExcitation_unit x), Matrix.submatrix_one_equiv]
  change (corePhysicalFrame * W)ᴴ * (corePhysicalFrame * W) = 1
  calc
    _ = Wᴴ * (corePhysicalFrameᴴ * corePhysicalFrame) * W := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [corePhysicalFrame_isometry, Matrix.mul_one, hW]

theorem physicalCoreEncoding_eigen {x : ℝ} (hx : x < -4) (hp : coreCubic x = 0) :
    physicalCoreXYZ.toMatrix * physicalCoreEncoding x = (x : ℂ) • physicalCoreEncoding x := by
  let W := Matrix.reindex coreSectorIndex (Equiv.refl _) (coreDoubletEmbedding (coreNormalizedExcitation x))
  have hRe : Matrix.reindex coreSectorIndex coreSectorIndex rotatedCoreBlocks = rotatedCoreXYZ.toMatrix := by
    rw [← rotatedCoreXYZ_sector_blocks]
    ext i j
    simp only [coreSectorIndex, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Equiv.apply_symm_apply]
  have hRot : rotatedCoreXYZ.toMatrix * W = (x : ℂ) • W := by
    rw [← hRe]
    simp only [W, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, rotatedCoreBlocks_mul_doublet hx hp] <;> rfl
  have hInter : physicalCoreXYZ.toMatrix * corePhysicalFrame = corePhysicalFrame * rotatedCoreXYZ.toMatrix := by
    rw [← physicalCoreXYZ_conjugates, matrixPullback_eq_mul, ← Matrix.mul_assoc corePhysicalFrame,
      ← Matrix.mul_assoc corePhysicalFrame, mul_eq_one_comm.mp corePhysicalFrame_isometry, Matrix.one_mul]
  change physicalCoreXYZ.toMatrix * (corePhysicalFrame * W) = (x : ℂ) • (corePhysicalFrame * W)
  rw [← Matrix.mul_assoc, hInter, Matrix.mul_assoc, hRot, Matrix.mul_smul]

private theorem physicalCoreEncoding_endpoint (x : ℝ) (right : Bool) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    matrixPullback (physicalCoreEncoding x) (physicalCoreEndpoint right A) =
      matrixPullback (coreDoubletEmbedding (coreNormalizedExcitation x))
        (coreEndpointInSectors right (coreRotateField A)) := by
  have he (B : Matrix (Fin 2) (Fin 2) ℂ) :
      physicalCoreEndpoint right B =
        Matrix.reindex coreSectorIndex coreSectorIndex (coreEndpointInSectors right B) := by
    ext i j
    simp only [physicalCoreEndpoint, coreEndpointInSectors_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  rw [physicalCoreEncoding, ← matrixPullback_comp, physicalCoreEndpoint_pullback, he,
    matrixPullback_reindex, Matrix.reindex_refl_refl]
  rfl

set_option maxHeartbeats 600000 in
/-- The nonsingular real field matrix gives the actual Pauli coefficients of the compressed controls. -/
theorem physicalCoreControl_compress (x : ℝ) (a : PauliAxis) :
    ∃ ν : ℝ,
      matrixPullback (physicalCoreEncoding x) (physicalCoreEndpoint (coreControlRight a) (pauliMat a)) =
        (ν : ℂ) • 1 + ∑ b, (physicalCoreFieldMatrix x b a : ℂ) • pauliMat b := by
  let v := coreNormalizedExcitation x
  let T := coreRotateField (pauliMat a)
  have hReal (b) : ((corePauliCoordinate b T).re : ℂ) = corePauliCoordinate b T :=
    corePauliCoordinate_ofReal b (coreRotateField_isHermitian (pauliMat_isHermitian a))
  have hTrace : T.trace = 0 := (coreRotateField_trace _).trans (corePauli_trace_zero a)
  have hScalar : (∑ b, corePauliCoordinate b T * (coreEndpointShift v (coreControlRight a) b : ℂ)) =
      ((∑ b, (corePauliCoordinate b T).re * coreEndpointShift v (coreControlRight a) b : ℝ) : ℂ) := by
    simp only [core_ofReal_sum, Complex.ofReal_mul, hReal]
  have hField (b) : corePauliCoordinate b T * (coreEndpointGain v b : ℂ) = (physicalCoreFieldMatrix x b a : ℂ) := by
    change _ = ((coreEndpointGain v b * (corePauliCoordinate b T).re : ℝ) : ℂ)
    rw [Complex.ofReal_mul, hReal b, mul_comm]
  refine ⟨∑ b, (corePauliCoordinate b T).re * coreEndpointShift v (coreControlRight a) b, ?_⟩
  rw [physicalCoreEncoding_endpoint, coreDoublet_endpoint_general _ (coreNormalizedExcitation_unit x)]
  change (T.trace / 2 + ∑ b, corePauliCoordinate b T * (coreEndpointShift v (coreControlRight a) b : ℂ)) • 1 +
      (∑ b, (corePauliCoordinate b T * (coreEndpointGain v b : ℂ)) • pauliMat b) = _
  simp only [hTrace, zero_div, zero_add, hScalar, hField]

end
end QMA1D

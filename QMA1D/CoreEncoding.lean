import QMA1D.RotatedCore
import QMA1D.CoreEigenvector

/-! The two core eigenvectors and the compression of the single-qubit endpoint fields. -/

namespace QMA1D

open Matrix

noncomputable section

private def coreExcitationNorm (x : ℝ) : ℝ :=
  Real.sqrt (∑ i, coreExcitationVector x i ^ 2)

private theorem coreExcitationNorm_pos (x : ℝ) : 0 < coreExcitationNorm x := by
  apply Real.sqrt_pos.2
  simp only [Fin.sum_univ_three]
  change 0 < (coreExcitationVector x 0) ^ 2 + (1 : ℝ) ^ 2 + (coreExcitationVector x 2) ^ 2
  positivity

/-- Normalize the eigenvector with its middle component positive. -/
def coreNormalizedExcitation (x : ℝ) : Fin 3 → ℝ :=
  (coreExcitationNorm x)⁻¹ • coreExcitationVector x

theorem coreNormalizedExcitation_pos {x : ℝ} (hx : x < -4) (q : Fin 3) :
    0 < coreNormalizedExcitation x q :=
  mul_pos (inv_pos.mpr (coreExcitationNorm_pos x)) (coreExcitationVector_pos hx q)

theorem coreNormalizedExcitation_unit (x : ℝ) :
    ∑ i, coreNormalizedExcitation x i ^ 2 = 1 := by
  simp only [coreNormalizedExcitation, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  have h : 0 < ∑ i, coreExcitationVector x i ^ 2 := Real.sqrt_pos.mp (coreExcitationNorm_pos x)
  rw [inv_pow, coreExcitationNorm, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

theorem rotatedCoreBlock_mulVec_normalized {x : ℝ} (hx : x < -4) (hp : coreCubic x = 0) :
    rotatedCoreBlock.mulVec (coreNormalizedExcitation x) = x • coreNormalizedExcitation x := by
  rw [coreNormalizedExcitation, Matrix.mulVec_smul, rotatedCoreBlock_mulVec_excitation hx hp,
    smul_smul, smul_smul, mul_comm]

/-- Insert the same excitation vector in the one-down and reverse-and-flip sectors. -/
def coreDoubletEmbedding (v : Fin 3 → ℝ) : Matrix RotatedCoreSector (Fin 2) ℂ :=
  fun i j =>
    match i with
    | .inl _ => 0
    | .inr (.inl q) => if j = 0 then (v q : ℂ) else 0
    | .inr (.inr q) => if j = 1 then (v q : ℂ) else 0

theorem coreDoubletEmbedding_isometry (v : Fin 3 → ℝ) (hv : ∑ j, v j ^ 2 = 1) :
    (coreDoubletEmbedding v)ᴴ * coreDoubletEmbedding v = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [coreDoubletEmbedding, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_sum_type, Fin.sum_univ_three, Matrix.one_apply,
    Complex.star_def] <;>
    exact_mod_cast (by simpa only [Fin.sum_univ_three, pow_two] using hv)

theorem rotatedCoreBlocks_mul_doublet {x : ℝ} (hx : x < -4) (hp : coreCubic x = 0) :
    rotatedCoreBlocks * coreDoubletEmbedding (coreNormalizedExcitation x) =
      (x : ℂ) • coreDoubletEmbedding (coreNormalizedExcitation x) := by
  let v := coreNormalizedExcitation x
  have hv := rotatedCoreBlock_mulVec_normalized hx hp
  have hv' (q : Fin 3) :
      ∑ i, (rotatedCoreBlock q i : ℂ) * (v i : ℂ) = (x : ℂ) * (v q : ℂ) := by
    have hq : (∑ i, rotatedCoreBlock q i * v i) = x * v q := congrFun hv q
    simp only [← Complex.ofReal_mul]
    change (∑ i, Complex.ofRealHom (rotatedCoreBlock q i * v i)) = Complex.ofRealHom (x * v q)
    rw [← map_sum, hq]
  ext z r
  rcases z with z | z | z <;> fin_cases r <;>
    simp [rotatedCoreBlocks, coreDoubletEmbedding, Matrix.mul_apply, Fintype.sum_sum_type, smul_eq_mul]
  all_goals exact hv' z

/-- Write the endpoint Pauli in sector coordinates. -/
def rotatedCoreEndpoint (right : Bool) (a : PauliAxis) : Matrix RotatedCoreSector RotatedCoreSector ℂ :=
  Matrix.reindex rotatedCoreBasis.symm rotatedCoreBasis.symm (embedSite (if right then 2 else 0) (pauliMat a))

/-- The traceless response at either endpoint has the same two positive gains. -/
def coreEndpointGain (v : Fin 3 → ℝ) : PauliAxis → ℝ
  | .X | .Y => v 1 * (v 0 + v 2)
  | .Z => v 1 ^ 2

/-- The endpoints have opposite scalar shifts for the Z field. -/
def coreEndpointShift (v : Fin 3 → ℝ) (right : Bool) : PauliAxis → ℝ
  | .X | .Y => 0
  | .Z => if right then v 0 ^ 2 - v 2 ^ 2 else v 2 ^ 2 - v 0 ^ 2

set_option maxHeartbeats 1500000 in
/-- Compression gives the exact common Pauli response and the scalar endpoint shift. -/
theorem rotatedCoreEndpoint_compress (v : Fin 3 → ℝ) (right : Bool) (a : PauliAxis) :
    (coreDoubletEmbedding v)ᴴ * rotatedCoreEndpoint right a * coreDoubletEmbedding v =
      (coreEndpointShift v right a : ℂ) • 1 + (coreEndpointGain v a : ℂ) • pauliMat a := by
  ext i j
  cases right <;> cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [rotatedCoreEndpoint, coreDoubletEmbedding, coreEndpointGain, coreEndpointShift,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type, Fin.sum_univ_three,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply,
      rotatedCoreBasis, rotatedCoreConfig, pauliMat, pauliX, pauliY, pauliZ, embedSite, localMatrix,
      Matrix.of_apply, Finset.mem_singleton, Fin.forall_fin_succ, Fin.rev, smul_eq_mul, Complex.star_def] <;> ring

theorem coreEndpointGain_pos {x : ℝ} (hx : x < -4) (a : PauliAxis) :
    0 < coreEndpointGain (coreNormalizedExcitation x) a := by
  have hv := coreNormalizedExcitation_pos hx
  cases a
  · exact mul_pos (hv 1) (add_pos (hv 0) (hv 2))
  · exact mul_pos (hv 1) (add_pos (hv 0) (hv 2))
  · exact pow_pos (hv 1) 2

end
end QMA1D

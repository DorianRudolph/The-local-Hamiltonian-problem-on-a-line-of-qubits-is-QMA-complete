import QMA1D.ResponseRationalInverseBound
import QMA1D.ResponseRationalSource

/-! Evaluation of the canonical response Gram matrix to a prescribed precision. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def responseRationalGram (b p : ℕ) : Matrix (Fin 24) (Fin 24) GaussianRat :=
  let bits := p+13
  let V := responseRationalSource bits
  Vᴴ * responseRationalInverse bits b (responseInverseSteps b bits) * V

private theorem inverse_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : κ ≃ ι) (D : Matrix ι ι ℂ) (hD : IsUnit D) :
    (D.submatrix e e)⁻¹ = D⁻¹.submatrix e e := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.submatrix_mul_equiv, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hD),
    Matrix.submatrix_one_equiv]

theorem responseRationalInverse_physical_error (bits b : ℕ) (hBits : 7 ≤ bits)
    (hb : 1 ≤ b) (hNorm : ‖responseDyadicStencil bits‖ ≤ (b : ℝ)) :
    ‖responseExcitedHamiltonian⁻¹.submatrix responseCertificateRowEquiv.symm responseCertificateRowEquiv.symm -
      (responseRationalInverse bits b (responseInverseSteps b bits)).map gaussianRatComplex‖ ≤
      411*(1/(2 : ℝ)^bits) := by
  let e := responseCertificateRowEquiv
  let D := responseDyadicHamiltonian (coreGroundDyadic bits : ℝ)
  obtain ⟨hD,hInv⟩ := responseDyadicInverse_error bits hBits
  have hOrder : (responseDyadicStencil bits)⁻¹ = D⁻¹.submatrix e.symm e.symm := by
    rw [responseDyadicStencil_exact, inverse_submatrix_equiv _ _ hD]
  have hDiff : ‖responseExcitedHamiltonian⁻¹.submatrix e.symm e.symm -
      (responseDyadicStencil bits)⁻¹‖ ≤ (2048/5 : ℝ)*(1/(2 : ℝ)^bits) := by
    rw [hOrder]
    change ‖Matrix.reindex e e (responseExcitedHamiltonian⁻¹-D⁻¹)‖ ≤ _
    rwa [← operatorNorm_eq_l2, operatorNorm_reindex, operatorNorm_eq_l2]
  have hA := responseRationalInverse_dyadic_error bits b bits hBits hb hNorm
  refine (norm_sub_le_norm_sub_add_norm_sub _ (responseDyadicStencil bits)⁻¹ _).trans
    ((add_le_add hDiff hA).trans ?_)
  nlinarith [show 0 ≤ (1 : ℝ)/(2 : ℝ)^bits by positivity]

private theorem response_canonical_reordered_gram :
    let e := responseCertificateRowEquiv.symm
    let W := responseCanonicalSource.submatrix e (fun j => j)
    Wᴴ * (responseExcitedHamiltonian⁻¹.submatrix e e) * W = responseCanonicalGram := by
  dsimp only
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  change (responseCanonicalSourceᴴ * responseExcitedHamiltonian⁻¹ *
    responseCanonicalSource).submatrix id id = _
  rw [Matrix.submatrix_id_id, responseCanonicalGram]

private theorem response_canonical_reordered_source_norm :
    ‖responseCanonicalSource.submatrix responseCertificateRowEquiv.symm (fun j => j)‖ = 1 := by
  let W := responseCanonicalSource.submatrix responseCertificateRowEquiv.symm (fun j => j)
  have hBase : responseCanonicalSourceᴴ*responseCanonicalSource = 1 := by
    apply responseSource_isometry
    rw [responseSourceBasisReindex, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      responseCanonicalCoreBasis_spec.1, Matrix.submatrix_one_equiv]
  have hW : Wᴴ*W = 1 := by
    dsimp only [W]
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hBase]
    rfl
  have h := Matrix.l2_opNorm_conjTranspose_mul_self W
  rw [hW,norm_one] at h
  nlinarith [norm_nonneg W]

private theorem responseGramDirectDifference {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (W V : Matrix ι κ ℂ) (E F : Matrix ι ι ℂ) :
    ‖Wᴴ*E*W - Vᴴ*F*V‖ ≤
      (‖W‖+‖V‖)*‖E‖*‖W-V‖ + ‖V‖^2*‖E-F‖ := by
  have hDiff : Wᴴ*E*W-Vᴴ*F*V =
      ((W-V)ᴴ*E*W + Vᴴ*E*(W-V)) + Vᴴ*(E-F)*V := by
    simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have hTriple (X : Matrix κ ι ℂ) (D : Matrix ι ι ℂ) (A : Matrix ι κ ℂ) :
      ‖X*D*A‖ ≤ ‖X‖*‖D‖*‖A‖ :=
    (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
  rw [hDiff]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))).trans
    ((add_le_add (add_le_add (hTriple _ _ _) (hTriple _ _ _)) (hTriple _ _ _)).trans_eq ?_)
  simp only [Matrix.l2_opNorm_conjTranspose]
  ring

theorem responseRationalGram_error (b p : ℕ) (hb : 1 ≤ b)
    (hNorm : ‖responseDyadicStencil (p+13)‖ ≤ (b : ℝ)) :
    ‖responseCanonicalGram-(responseRationalGram b p).map gaussianRatComplex‖ ≤ 1/(2 : ℝ)^p := by
  let bits := p+13
  let e := responseCertificateRowEquiv
  let W := responseCanonicalSource.submatrix e.symm (fun j => j)
  let V := (responseRationalSource bits).map gaussianRatComplex
  let E := responseExcitedHamiltonian⁻¹.submatrix e.symm e.symm
  let F := (responseRationalInverse bits b (responseInverseSteps b bits)).map gaussianRatComplex
  let δ : ℝ := 1/(2 : ℝ)^bits
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have hE : ‖E‖ ≤ 13 := by
    change ‖Matrix.reindex e e responseExcitedHamiltonian⁻¹‖ ≤ _
    rw [← operatorNorm_eq_l2, operatorNorm_reindex, operatorNorm_eq_l2]
    exact responseExcitedHamiltonian_inverse.2.trans (by norm_num)
  have hW : ‖W‖ = 1 := response_canonical_reordered_source_norm
  have hWV : ‖W-V‖ ≤ 3*δ := by
    rw [norm_sub_rev]
    exact responseRationalSource_error bits
  have hV : ‖V‖ ≤ 4 := by
    have h := norm_add_le (V-W) W
    rw [sub_add_cancel,norm_sub_rev,hW] at h
    exact h.trans ((add_le_add hWV (le_refl _)).trans (by linarith))
  have hEF : ‖E-F‖ ≤ 411*δ := responseRationalInverse_physical_error bits b (by omega) hb hNorm
  have hProgram : (responseRationalGram b p).map gaussianRatComplex = Vᴴ*F*V := by
    simp only [responseRationalGram, Matrix.map_mul,
      Matrix.conjTranspose_map gaussianRatComplex gaussianRatComplex_star, V, F, bits]
  rw [← response_canonical_reordered_gram, hProgram]
  change ‖Wᴴ*E*W-Vᴴ*F*V‖ ≤ _
  refine (responseGramDirectDifference W V E F).trans ?_
  calc
    _ ≤ (1+4)*13*(3*δ) + (4 : ℝ)^2*(411*δ) := by rw [hW]; gcongr
    _ ≤ 8192*δ := by linarith
    _ = _ := by dsimp [δ,bits]; rw [pow_add]; norm_num; ring

end QMA1D

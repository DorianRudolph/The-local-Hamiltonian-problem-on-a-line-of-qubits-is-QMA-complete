import QMA1D.ResponseRationalInverse
import QMA1D.XYZRounding

/-! Uniform convergence of the executable inverse approximation for the response stencil. -/

namespace QMA1D

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

private theorem responseCoreGroundDyadic_in_range (bits : ℕ) :
    (-5 : ℝ) ≤ (coreGroundDyadic bits : ℝ) ∧ (coreGroundDyadic bits : ℝ) ≤ -4 := by
  have h := coreBisectionIndex_bracket bits
  have hLower : (-5 : ℝ) ≤ (coreGroundDyadic bits : ℝ) := by
    simpa only [coreGroundDyadic, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat] using h.1
  have hUpper : (coreGroundDyadic bits : ℝ) ≤ coreGroundLevel := by
    simpa only [coreGroundDyadic, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat] using h.2.1
  exact ⟨hLower, hUpper.trans coreGroundLevel_spec.1.2.le⟩

theorem responseDyadicStencil_norm_bound :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ bits, ‖responseDyadicStencil bits‖ ≤ (b : ℝ) := by
  obtain ⟨b,hb⟩ := exists_nat_ge (max 1 (‖responseDyadicStencil 0‖+2))
  refine ⟨b,by exact_mod_cast ((le_max_left _ _).trans hb),fun bits => ?_⟩
  let e : ℝ := coreGroundDyadic bits
  let a : ℝ := coreGroundDyadic 0
  let f := responseCertificateRowEquiv.symm
  have hShift : responseDyadicStencil bits = responseDyadicStencil 0 + ((2*(a-e) : ℝ) : ℂ) • 1 := by
    rw [responseDyadicStencil_exact bits, responseDyadicStencil_exact 0]
    have hD : responseDyadicHamiltonian e = responseDyadicHamiltonian a +
        ((2*(a-e) : ℝ) : ℂ) • 1 := by
      simp only [responseDyadicHamiltonian, Complex.ofReal_mul, Complex.ofReal_sub, sub_smul, mul_sub]
      abel
    change (responseDyadicHamiltonian e).submatrix f f = _
    rw [hD]
    change (responseDyadicHamiltonian a).submatrix f f +
      ((2*(a-e) : ℝ) : ℂ) • (1 : Matrix ResponseExcitedState ResponseExcitedState ℂ).submatrix f f = _
    rw [Matrix.submatrix_one_equiv]
  have ha := responseCoreGroundDyadic_in_range 0
  have he := responseCoreGroundDyadic_in_range bits
  have hDiff : |a-e| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1,he.2], by linarith [ha.2,he.1]⟩
  rw [hShift]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hSum : ‖responseDyadicStencil 0‖ + 2 * |a-e| ≤ ‖responseDyadicStencil 0‖ + 2 := by
    linarith
  exact hSum.trans ((le_max_right _ _).trans hb)

def responseInverseScale : ℕ := 128

private theorem responseReferenceChain_norm_le : opNorm (referenceChainH0 1) ≤ 118 := by
  let H := referenceShiftedXYZ 1
  have hOrder : opNorm (referenceChainH0 1) = opNorm H.toMatrix := by
    calc
      _ = opNorm (referenceOrderedH0 1) := by
        symm
        change opNorm (Matrix.reindex (referenceBlockConfig 1).symm (referenceBlockConfig 1).symm
          (referenceChainH0 1)) = _
        rw [operatorNorm_reindex]
      _ = _ := by
        rw [← referenceShiftedXYZ_eq_ordered]
        exact operatorNorm_reindex (spinBasis 2 (referenceChainLength 1)).symm
          (spinBasis 2 (referenceChainLength 1)).symm H.toMatrix
  have hScalar : |H.scalar| ≤ 25 := by
    change |referenceUnitShift 1| ≤ _
    have hb := coreGroundLevel_spec.1
    rw [referenceUnitShift]
    norm_num
    exact abs_le.mpr ⟨by linarith [hb.2],by linarith [hb.1]⟩
  have hB (e : Fin (referenceChainLength 1-1)) (a : PauliAxis) : |H.exchange e a| ≤ 1 := by
    change |(referenceUnitXYZ 1).exchange e a| ≤ 1
    rcases referenceUnitXYZ_exchange_unit 1 e a with h | h | h <;> norm_num [h]
  have hF (i : Fin (referenceChainLength 1)) (a : PauliAxis) : |H.field i a| ≤ 1 := by
    change |(referenceUnitXYZ 1).field i a| ≤ 1
    rcases referenceUnitXYZ_field_unit 1 i a with h | h | h <;> norm_num [h]
  rw [hOrder]
  refine (xyzChain_opNorm_le_coefficients H).trans ?_
  calc
    _ ≤ 25 + (∑ _ : Fin (referenceChainLength 1-1), ∑ _ : PauliAxis, (1 : ℝ)) +
        (∑ _ : Fin (referenceChainLength 1), ∑ _ : PauliAxis, (1 : ℝ)) :=
      add_le_add (add_le_add hScalar (Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun a _ => hB e a))
        (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => hF i a)
    _ = _ := by
      simp_rw [coreSumPauliAxes]
      rw [show referenceChainLength 1=16 by rfl]
      norm_num [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

private theorem response_pullback_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (W A : Matrix ι ι ℂ) (hW : Wᴴ*W=1) : opNorm (matrixPullback W A) ≤ opNorm A := by
  have h := operatorNorm_isometry_le_one _ hW
  have hAdj : opNorm Wᴴ ≤ 1 := by
    rw [operatorNorm_eq_l2, Matrix.l2_opNorm_conjTranspose, ← operatorNorm_eq_l2]
    exact h
  change opNorm (Wᴴ*A*W) ≤ _
  exact (operatorNorm_mul_le _ _).trans
    ((mul_le_of_le_one_right (operatorNorm_nonneg _) h).trans
      ((operatorNorm_mul_le _ _).trans (mul_le_of_le_one_left (operatorNorm_nonneg _) hAdj)))

theorem responseDyadicStencil_norm_le_scale (p : ℕ) :
    ‖responseDyadicStencil p‖ ≤ (responseInverseScale : ℝ) := by
  have hPair : opNorm responsePairHamiltonian ≤ opNorm (referenceChainH0 1) := by
    rw [responsePairHamiltonian]
    exact response_pullback_norm_le responsePairFrame (referenceChainH0 1) responsePairFrame_isometry
  have hD : ‖responseExcitedHamiltonian‖ ≤ 118 := by
    rw [← operatorNorm_eq_l2]
    exact (operatorNorm_submatrix_embedding_le _ responseExcitedEmbedding.injective _).trans
      (hPair.trans responseReferenceChain_norm_le)
  rw [responseDyadicStencil_exact]
  change ‖Matrix.reindex responseCertificateRowEquiv responseCertificateRowEquiv
    (responseDyadicHamiltonian (coreGroundDyadic p : ℝ))‖ ≤ _
  rw [← operatorNorm_eq_l2, operatorNorm_reindex, operatorNorm_eq_l2, responseDyadicHamiltonian]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_one,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have hE := responseCoreGroundDyadic_in_range p
  have hCore := coreGroundLevel_spec.1
  have hShift : |2*(coreGroundLevel-(coreGroundDyadic p : ℝ))| ≤ 2 :=
    abs_le.mpr ⟨by linarith [hCore.1,hE.2],by linarith [hCore.2,hE.1]⟩
  exact (add_le_add hD hShift).trans (by norm_num [responseInverseScale])

theorem responseDyadicStencil_gap (bits : ℕ) (hp : 7 ≤ bits) :
    (responseDyadicStencil bits - ((1/16 : ℝ) : ℂ) • 1).PosSemidef := by
  have hCore := (coreGroundDyadic_error bits)
  rw [abs_sub_comm] at hCore
  have hNe : |coreGroundLevel - (coreGroundDyadic bits : ℝ)| ≤ 1/128 := by
    refine hCore.trans (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 128) ?_)
    exact (by norm_num : (128 : ℝ) ≤ 2^7).trans (pow_le_pow_right₀ (by norm_num) hp)
  let e : ℝ := coreGroundDyadic bits
  let f := responseCertificateRowEquiv.symm
  have h := (responseDyadicHamiltonian_gap e hNe).submatrix f
  change ((responseDyadicHamiltonian e).submatrix f f - ((1/16 : ℝ) : ℂ) •
    (1 : Matrix ResponseExcitedState ResponseExcitedState ℂ).submatrix f f).PosSemidef at h
  rw [Matrix.submatrix_one_equiv] at h
  rwa [responseDyadicStencil_exact]

theorem responseRationalInverse_geometric_error (bits b steps : ℕ) (hp : 7 ≤ bits)
    (hb : 1 ≤ b) (hNorm : ‖responseDyadicStencil bits‖ ≤ (b : ℝ)) :
    ‖(responseDyadicStencil bits)⁻¹ - (responseRationalInverse bits b steps).map gaussianRatComplex‖ ≤
      (1-1/(16*(b : ℝ)))^steps * 16 := by
  let D := responseDyadicStencil bits
  have hLower := responseDyadicStencil_gap bits hp
  obtain ⟨hD,hInv⟩ := response_inverse_bound_of_gap D (show 0 < (1/16 : ℝ) by norm_num) hLower
  have hHerm : D.IsHermitian := by
    have h := hLower.isHermitian.add
      (Matrix.isHermitian_one.smul (Complex.conj_ofReal (1/16 : ℝ)))
    rwa [sub_add_cancel] at h
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hUpper := hermitian_norm_upper_posSemidef D hHerm hNorm
  have hQ := shiftedMatrix_norm_le D (b := (b : ℝ)) (by exact_mod_cast hb₀)
    (by linarith [show (1 : ℝ) ≤ b by exact_mod_cast hb]) hLower hUpper
  have hCast : (((b : ℝ)⁻¹ : ℝ) : ℂ) = (b : ℂ)⁻¹ := by push_cast; rfl
  have hFraction : (1/16 : ℝ) / b = 1/(16*(b : ℝ)) := by rw [div_div]
  rw [hCast, hFraction] at hQ
  rw [responseRationalInverse_exact bits b steps hb₀]
  refine (inverseNeumann_error D hD (b : ℂ) hQ steps).trans ?_
  have hNN := (norm_nonneg _).trans hQ
  exact mul_le_mul_of_nonneg_left (hInv.trans_eq (by norm_num)) (pow_nonneg hNN _)

def responseInverseSteps (b precision : ℕ) : ℕ := 16*b*(precision+4)

private theorem inverseGeometric_round (m : ℕ) (hm : 1 ≤ m) :
    (1-1/(m : ℝ))^m ≤ 1/2 := by
  have hM : (0 : ℝ) < m := by exact_mod_cast zero_lt_one.trans_le hm
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  let x : ℝ := 1/(m : ℝ)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hxm : (m : ℝ)*x = 1 := by dsimp only [x]; field_simp
  have hB := one_add_mul_le_pow (a := x) (by linarith) m
  rw [hxm] at hB
  have hL : 0 ≤ 1-x := sub_nonneg.mpr (div_le_one_of_le₀ hm₁ hM.le)
  have hP : (1-x) ≤ (1+x)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ (by linarith : 0 < 1+x)).mpr
    nlinarith [sq_nonneg x]
  refine (pow_le_pow_left₀ hL hP _).trans ?_
  rw [inv_pow, one_div]
  exact inv_anti₀ (by norm_num) (by linarith)

theorem responseRationalInverse_dyadic_error (bits b p : ℕ) (hBits : 7 ≤ bits)
    (hb : 1 ≤ b) (hNorm : ‖responseDyadicStencil bits‖ ≤ (b : ℝ)) :
    ‖(responseDyadicStencil bits)⁻¹ -
      (responseRationalInverse bits b (responseInverseSteps b p)).map gaussianRatComplex‖ ≤
      1/(2 : ℝ)^p := by
  let q : ℝ := 1-1/(16*(b : ℝ))
  have hq : 0 ≤ q := by
    apply sub_nonneg.mpr
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hHalf : q^(16*b : ℕ) ≤ 1/2 := by
    simpa only [q, Nat.cast_mul, Nat.cast_ofNat] using
      inverseGeometric_round (16*b) (by omega)
  have h := responseRationalInverse_geometric_error bits b (responseInverseSteps b p) hBits hb hNorm
  refine h.trans ?_
  change q^(16*b*(p+4) : ℕ)*16 ≤ _
  rw [pow_mul]
  calc
    _ ≤ (1/2 : ℝ)^(p+4)*16 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg hq _) hHalf _) (by norm_num)
    _ = _ := by rw [pow_add, _root_.one_div_pow]; norm_num; ring

end QMA1D

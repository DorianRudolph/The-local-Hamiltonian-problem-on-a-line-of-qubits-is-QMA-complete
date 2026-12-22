import QMA1D.RationalPauliRotation
import QMA1D.RationalPartIIXYZ
import QMA1D.ReferenceRationalCounterfieldError

/-! Bounded rational approximations to the rotated fixed source background. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def referenceRotatedInteractionsRat {m : ℕ} (H : RationalXYZChain (m+1))
    (U : Matrix (Fin 2) (Fin 2) GaussianRat) (e : Fin m) (r : Fin 9) : ℚ :=
  let (a,b) := responseAxisPairEquiv.symm r
  max (-1) (min 1 (∑ k : PauliAxis, H.exchange e k*rationalPauliRotation U a k*rationalPauliRotation U b k))

def referenceRotatedLocalTermsRat {m : ℕ} (H : RationalXYZChain (m+1))
    (U : Matrix (Fin 2) (Fin 2) GaussianRat) (i : Fin (m+1)) : Matrix (Fin 2) (Fin 2) GaussianRat :=
  U*referenceXYZLocalTermsRat H i*Uᴴ

noncomputable section

theorem rationalPauliRotation_exact (U : Matrix (Fin 2) (Fin 2) GaussianRat) (a b : PauliAxis) :
    (rationalPauliRotation U a b : ℝ)=logicalPauliRotation (U.map gaussianRatComplex) a b := by
  let A := gaussianRatPauli a*(U*gaussianRatPauli b*Uᴴ)
  have h : (A.map gaussianRatComplex).trace=gaussianRatComplex A.trace := by
    simp only [Matrix.trace,Matrix.diag,Matrix.map_apply,map_sum]
  change ((A.trace.re/2 : ℚ) : ℝ)=_
  simp only [Rat.cast_div,Rat.cast_ofNat]
  rw [← gaussianRatComplex_re,← h]
  have hP : A.map gaussianRatComplex = pauliMat a*rotatedLogicalPauli (U.map gaussianRatComplex) b := by
    simp only [A,Matrix.map_mul,gaussianRatPauli_exact,rotatedLogicalPauli,
      Matrix.conjTranspose_map _ gaussianRatComplex_star]
  rw [hP]
  change _=((pauliMat a*rotatedLogicalPauli (U.map gaussianRatComplex) b).trace/2).re
  rw [Complex.div_ofNat_re]

private theorem boundedRotation_error (U V A : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : ‖U‖≤1) (hV : ‖V‖≤1) : ‖U*A*Uᴴ-V*A*Vᴴ‖≤2*‖A‖*‖U-V‖ := by
  rw [show U*A*Uᴴ-V*A*Vᴴ=(U-V)*A*Uᴴ+V*A*(U-V)ᴴ by
    simp only [Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub]; abel]
  refine (norm_add_le ..).trans ?_
  have h₁ : ‖(U-V)*A*Uᴴ‖≤‖U-V‖*‖A‖ := by
    calc
      _ ≤ ‖(U-V)*A‖*‖Uᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖U-V‖*‖A‖)*1 := by
        rw [Matrix.l2_opNorm_conjTranspose]
        gcongr
        exact Matrix.l2_opNorm_mul _ _
      _ = _ := mul_one _
  have h₂ : ‖V*A*(U-V)ᴴ‖≤‖A‖*‖U-V‖ := by
    calc
      _ ≤ ‖V*A‖*‖(U-V)ᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (1*‖A‖)*‖U-V‖ := by
        rw [Matrix.l2_opNorm_conjTranspose]
        gcongr
        exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hV (norm_nonneg _))
      _ = _ := by rw [one_mul]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

private theorem boundedRotation_coordinate_norm {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : ‖U‖≤1)
    (a b : PauliAxis) : |logicalPauliRotation U a b|≤1 := by
  refine (response_core_pauli_coordinate_bound _ a).trans ?_
  calc
    _ ≤ ‖U*pauliMat b‖*‖Uᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (1*1)*1 := by
      rw [Matrix.l2_opNorm_conjTranspose]
      gcongr
      exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hU (responsePauli_norm_le_one b) (norm_nonneg _) (by norm_num))
    _ = _ := by norm_num

private theorem boundedRotation_coordinate_error {U V : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : ‖U‖≤1) (hV : ‖V‖≤1) (a b : PauliAxis) :
    |logicalPauliRotation U a b-logicalPauliRotation V a b|≤2*‖U-V‖ := by
  change |(corePauliCoordinate a (rotatedLogicalPauli U b)).re-
    (corePauliCoordinate a (rotatedLogicalPauli V b)).re|≤_
  rw [← Complex.sub_re,← map_sub]
  refine (response_core_pauli_coordinate_bound _ a).trans ?_
  exact (boundedRotation_error U V (pauliMat b) hU hV).trans (by
    have h := responsePauli_norm_le_one b
    simpa only [mul_one] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ)≤2))
      (norm_nonneg (U-V)))

private theorem clampUnit_error (x y : ℝ) (hy : |y|≤1) : |max (-1) (min 1 x)-y|≤|x-y| := by
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  rcases le_total x (-1) with hx|hx
  · rw [min_eq_right (hx.trans (by norm_num)),max_eq_left hx,abs_of_nonpos (sub_nonpos.mpr hl),
      abs_of_nonpos (sub_nonpos.mpr (hx.trans hl))]
    linarith
  rcases le_total x 1 with hx'|hx'
  · rw [min_eq_right hx',max_eq_right hx]
  · rw [min_eq_left hx',max_eq_right (by norm_num : (-1 : ℝ)≤1),
      abs_of_nonneg (sub_nonneg.mpr hu),abs_of_nonneg (sub_nonneg.mpr (hu.trans hx'))]
    linarith

theorem referenceRotatedInteractionsRat_bounds {m : ℕ} (H : RationalXYZChain (m+1))
    (R : Matrix (Fin 2) (Fin 2) GaussianRat) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hR : ‖R.map gaussianRatComplex‖≤1) (hU : Uᴴ*U=1) (hJ : ∀ e a, |H.exchange e a|≤1)
    (e : Fin m) :
    ‖fun r => (referenceRotatedInteractionsRat H R e r : ℝ)‖≤1 ∧
    ∀ r, |(referenceRotatedInteractionsRat H R e r : ℝ)-referenceRotatedXYZInteractions H.interpret U e r|≤
      12*‖R.map gaussianRatComplex-U‖ := by
  let V := R.map gaussianRatComplex
  have hU₀ : ‖U‖≤1 := (operatorNorm_eq_l2 U).symm.trans_le (operatorNorm_isometry_le_one U hU)
  have hJ' (i j) : |H.interpret.exchange i j|≤1 := by
    change |(H.exchange i j : ℝ)|≤1
    exact_mod_cast hJ i j
  constructor
  · rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ)≤1)]
    intro r
    rw [Real.norm_eq_abs]
    unfold referenceRotatedInteractionsRat
    rcases responseAxisPairEquiv.symm r with ⟨a,b⟩
    simp only [Rat.cast_max,Rat.cast_min,Rat.cast_neg,Rat.cast_one]
    exact abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  · intro r
    rcases h : responseAxisPairEquiv.symm r with ⟨a,b⟩
    unfold referenceRotatedInteractionsRat referenceRotatedXYZInteractions
    rw [h]
    simp only [Rat.cast_max,Rat.cast_min,Rat.cast_neg,Rat.cast_one,Rat.cast_sum,Rat.cast_mul,rationalPauliRotation_exact]
    refine (clampUnit_error _ _ (logicalPauliRotation_exchange_bound U hU _ (hJ' e) a b)).trans ?_
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hP (k : PauliAxis) : |(H.exchange e k : ℝ)*logicalPauliRotation V a k*logicalPauliRotation V b k-
        (H.exchange e k : ℝ)*logicalPauliRotation U a k*logicalPauliRotation U b k|≤4*‖V-U‖ := by
      let x := logicalPauliRotation V a k
      let y := logicalPauliRotation V b k
      let X := logicalPauliRotation U a k
      let Y := logicalPauliRotation U b k
      change |(H.exchange e k : ℝ)*x*y-(H.exchange e k : ℝ)*X*Y|≤_
      rw [show (H.exchange e k : ℝ)*x*y-(H.exchange e k : ℝ)*X*Y=
        (H.exchange e k : ℝ)*(x*(y-Y)+(x-X)*Y) by ring,abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (hJ' e k)).trans ?_
      refine (abs_add_le ..).trans ?_
      rw [abs_mul,abs_mul]
      have h₁ := (mul_le_of_le_one_left (abs_nonneg (y-Y)) (boundedRotation_coordinate_norm hR a k)).trans
        (boundedRotation_coordinate_error hR hU₀ b k)
      have h₂ := (mul_le_of_le_one_right (abs_nonneg (x-X)) (boundedRotation_coordinate_norm hU₀ b k)).trans
        (boundedRotation_coordinate_error hR hU₀ a k)
      exact (add_le_add h₁ h₂).trans_eq (by ring)
    refine (Finset.sum_le_sum (fun k _ => hP k)).trans_eq ?_
    rw [coreSumPauliAxes]
    ring

theorem referenceRotatedLocalTermsRat_bounds {m : ℕ} (H : RationalXYZChain (m+1))
    (R : Matrix (Fin 2) (Fin 2) GaussianRat) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hR : ‖R.map gaussianRatComplex‖≤1) (hU : Uᴴ*U=1) (hF : ∀ i a, |H.field i a|≤1)
    (i : Fin (m+1)) :
    let K := (referenceRotatedLocalTermsRat H R i).map gaussianRatComplex
    K.IsHermitian ∧ ‖K‖≤3 ∧ ‖K-referenceRotatedXYZLocalTerms H.interpret U i‖≤6*‖R.map gaussianRatComplex-U‖ := by
  intro K
  let V := R.map gaussianRatComplex
  let A := referenceXYZLocalTerms H.interpret i
  have hV : K=V*A*Vᴴ := by
    simp only [K,referenceRotatedLocalTermsRat,Matrix.map_mul,referenceXYZLocalTermsRat_exact,
      Matrix.conjTranspose_map _ gaussianRatComplex_star,V,A]
  have hA : A.IsHermitian := referenceXYZLocalTerms_isHermitian _ _
  have hA₁ : ‖A‖≤3 := referenceXYZLocalTerms_norm_le H.interpret (fun i a => by
    change |(H.field i a : ℝ)|≤1
    exact_mod_cast hF i a) i
  have hU₀ : ‖U‖≤1 := (operatorNorm_eq_l2 U).symm.trans_le (operatorNorm_isometry_le_one U hU)
  rw [hV]
  refine ⟨?_,?_,?_⟩
  · have h := matrixPullback_isHermitian Vᴴ hA
    rw [matrixPullback_eq_mul,Matrix.conjTranspose_conjTranspose] at h
    exact h
  · calc
      _ ≤ ‖V*A‖*‖Vᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (1*3)*1 := by
        rw [Matrix.l2_opNorm_conjTranspose]
        gcongr
        exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hR hA₁ (norm_nonneg _) (by norm_num))
      _ = _ := by norm_num
  · rw [referenceRotatedXYZLocalTerms,matrixPullback_eq_mul,Matrix.conjTranspose_conjTranspose]
    exact (boundedRotation_error V U A hR hU₀).trans (by
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA₁ (by norm_num : (0 : ℝ)≤2))
        (norm_nonneg (V-U))
      norm_num at h
      exact h)

end
end QMA1D

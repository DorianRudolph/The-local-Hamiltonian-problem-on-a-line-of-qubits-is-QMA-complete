import QMA1D.ResponseRationalCoreFilter
import QMA1D.GramNewtonStability

/-! Computing the canonical polar core basis with rational matrix arithmetic. -/

namespace QMA1D

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

theorem gaussianRat_matrix_newton {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι GaussianRat) (k : ℕ) :
    (gramInverseSqrtNewton G k).map gaussianRatComplex =
      gramInverseSqrtNewton (G.map gaussianRatComplex) k := by
  induction k with
  | zero => simp [gramInverseSqrtNewton]
  | succ k ih =>
    simp only [gramInverseSqrtNewton, Matrix.map_smul' gaussianRatComplex _ _ (map_mul _),
      Matrix.map_mul (f := gaussianRatComplex), ih, Matrix.map_sub _ (map_sub _),
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_pow (f := gaussianRatComplex),
      map_inv₀, map_ofNat]

private theorem matrixGram_norm_sub_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A B : Matrix ι κ ℂ) :
    ‖Aᴴ*A-Bᴴ*B‖ ≤ (‖A‖+‖B‖)*‖A-B‖ := by
  rw [show Aᴴ*A-Bᴴ*B = Aᴴ*(A-B) + (A-B)ᴴ*B by
    rw [Matrix.conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul]
    abel]
  calc
    _ ≤ ‖Aᴴ*(A-B)‖ + ‖(A-B)ᴴ*B‖ := norm_add_le _ _
    _ ≤ ‖Aᴴ‖*‖A-B‖ + ‖(A-B)ᴴ‖*‖B‖ :=
      add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
    _ = _ := by simp only [Matrix.l2_opNorm_conjTranspose]; ring

private theorem responseProjectedCalibration_small :
    ‖responseProjectedCalibrationBasis‖ ≤ 2 ∧
      ‖responseProjectedCalibrationBasisᴴ*responseProjectedCalibrationBasis-1‖ ≤ (1/8 : ℝ) := by
  let V := responseProjectedCalibrationBasis
  let W := responseCanonicalCoreBasis
  have hW : ‖W‖ = 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self W
    rw [show Wᴴ*W=1 from responseCanonicalCoreBasis_spec.1, norm_one] at h
    nlinarith [norm_nonneg W]
  have hDist : ‖V-W‖ ≤ 1/32 := by
    rw [show V-W = (V-responseCalibrationBasis) - (W-responseCalibrationBasis) by abel]
    have hV₀ : ‖V-responseCalibrationBasis‖ ≤ 1/(2 : ℝ)^240 := by
      rw [norm_sub_rev]
      exact responseCalibrationProjection_bound.le
    exact (norm_sub_le _ _).trans ((add_le_add hV₀
      responseCanonicalCoreBasis_spec.2.2.le).trans (by norm_num))
  have hV : ‖V‖ ≤ 2 := by
    have h := norm_add_le (V-W) W
    rw [sub_add_cancel,hW] at h
    linarith
  refine ⟨hV, ?_⟩
  rw [← show Wᴴ*W = 1 from responseCanonicalCoreBasis_spec.1]
  exact (matrixGram_norm_sub_le V W).trans
    ((mul_le_mul (add_le_add hV hW.le) hDist (norm_nonneg _) (by norm_num)).trans (by norm_num))

/-- Materialize each fixed-size Newton iterate so each entry is computed once per step. -/
def eagerGramInverseSqrtNewton {K : Type*} [Field K] {n : ℕ} (G : Matrix (Fin n) (Fin n) K) :
    ℕ → Matrix (Fin n) (Fin n) K
  | 0 => 1
  | k+1 =>
    let Y := eagerGramInverseSqrtNewton G k
    eagerFiniteMatrix (((2 : K)⁻¹) • (Y * ((3 : K) • 1-G*Y^2)))

theorem eagerGramInverseSqrtNewton_exact {K : Type*} [Field K] {n : ℕ}
    (G : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    eagerGramInverseSqrtNewton G k=gramInverseSqrtNewton G k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [eagerGramInverseSqrtNewton,gramInverseSqrtNewton,eagerFiniteMatrix_eq,ih]

def responseRationalCoreBasis (p : ℕ) : Matrix (Fin 8) (Fin 2) GaussianRat :=
  let k := (p+4).log2+1
  let V := eagerFiniteMatrix (responseProjectedCalibrationApprox (p+4*k+10))
  V * eagerGramInverseSqrtNewton (eagerFiniteMatrix (Vᴴ*V)) k

/-- Every entry of the normalized, phase-calibrated core basis can be computed to
arbitrary precision by the same rational program. -/
theorem responseRationalCoreBasis_error (p : ℕ) :
    ‖(responseRationalCoreBasis p).map gaussianRatComplex-responseCanonicalCoreBasis‖ ≤
      1/(2 : ℝ)^p := by
  let k := (p+4).log2+1
  let q := p+4*k+10
  let V := responseProjectedCalibrationBasis
  let W := (responseProjectedCalibrationApprox q).map gaussianRatComplex
  let G := Vᴴ*V
  let G' := Wᴴ*W
  let R := (CFC.sqrt G)⁻¹
  let Y := gramInverseSqrtNewton G k
  let Y' := gramInverseSqrtNewton G' k
  let d := 1/(2 : ℝ)^q
  have hD : ‖W-V‖ ≤ d := responseProjectedCalibrationApprox_error q
  have hd : d ≤ 1/32 := by
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 32)
    calc
      _ = (2 : ℝ)^5 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by dsimp only [q]; omega)
  obtain ⟨hV, hG⟩ := responseProjectedCalibration_small
  change ‖V‖ ≤ 2 at hV
  change ‖G-1‖ ≤ (1/8 : ℝ) at hG
  have hW : ‖W‖ ≤ 3 := by
    have h := norm_add_le (W-V) V
    rw [sub_add_cancel] at h
    exact h.trans ((add_le_add (hD.trans hd) hV).trans (by norm_num))
  have hGramDiff : ‖G'-G‖ ≤ 5*d := by
    have hSum : ‖W‖+‖V‖ ≤ 5 := (add_le_add hW hV).trans (by norm_num)
    exact (matrixGram_norm_sub_le W V).trans (mul_le_mul hSum hD (norm_nonneg _) (by norm_num))
  have hNear : ‖G-1‖ ≤ (1/2 : ℝ) := hG.trans (by norm_num)
  have hNear' : ‖G'-1‖ ≤ (1/2 : ℝ) := by
    rw [show G'-1 = (G'-G)+(G-1) by abel]
    exact (norm_add_le _ _).trans ((add_le_add
      (hGramDiff.trans (mul_le_mul_of_nonneg_left hd (by norm_num))) hG).trans (by norm_num))
  have hGp : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self V
  have hGp' : G'.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self W
  have hY' : ‖Y'‖ ≤ 2 := gramInverseSqrtNewton_norm_le_two G' hGp' hNear' k
  have hYerror : ‖Y'-Y‖ ≤ 20*16^k*d :=
    (gramInverseSqrtNewton_input_error G' G hGp' hGp hNear' hNear k).trans
      ((mul_le_mul_of_nonneg_left hGramDiff (by positivity)).trans_eq (by ring))
  have hYexact : ‖Y-R‖ ≤ (1/2 : ℝ)^(p+3) :=
    gramInverseSqrtNewton_error G hGp hNear (p+3)
  have hId : W*Y'-V*R = (W-V)*Y'+V*(Y'-Y)+V*(Y-R) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hErr : ‖W*Y'-V*R‖ ≤ 2*d+40*16^k*d+2*(1/2 : ℝ)^(p+3) := by
    rw [hId]
    have h1 := (Matrix.l2_opNorm_mul (W-V) Y').trans
      (mul_le_mul hD hY' (norm_nonneg _) (by positivity : 0 ≤ d))
    have h2 := (Matrix.l2_opNorm_mul V (Y'-Y)).trans
      (mul_le_mul hV hYerror (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2))
    have h3 := (Matrix.l2_opNorm_mul V (Y-R)).trans
      (mul_le_mul hV hYexact (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2))
    exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3).trans_eq (by ring))
  have hScaled : (16 : ℝ)^k*d = (1/2 : ℝ)^(p+10) := by
    simp only [d,q, ← _root_.one_div_pow]
    rw [show (16 : ℝ) = 2^4 by norm_num, ← pow_mul, pow_add, pow_add]
    have h : (2 : ℝ)^(4*k) * (1/2 : ℝ)^(4*k) = 1 := by
      rw [← mul_pow]; norm_num
    calc
      _ = (2 : ℝ)^(4*k) * (1/2 : ℝ)^(4*k) * ((1/2 : ℝ)^p * (1/2 : ℝ)^10) := by ring
      _ = _ := by rw [h, one_mul, ← pow_add]
  have hSmall : d ≤ (1/2 : ℝ)^(p+10) := by
    rw [← hScaled]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hFinal : ‖W*Y'-V*R‖ ≤ 1/(2 : ℝ)^p := by
    refine hErr.trans ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left hSmall (by norm_num))
        (le_of_eq (show 40*16^k*d = 40*(1/2 : ℝ)^(p+10) by rw [mul_assoc, hScaled])))
      (le_refl _)).trans ?_)
    rw [pow_add (_ : ℝ) p 10, pow_add (_ : ℝ) p 3, ← _root_.one_div_pow]
    norm_num
    nlinarith [show 0 ≤ (1/2 : ℝ)^p by positivity]
  have hEval : responseRationalCoreBasis p = responseProjectedCalibrationApprox q *
      gramInverseSqrtNewton ((responseProjectedCalibrationApprox q)ᴴ * responseProjectedCalibrationApprox q) k := by
    simp only [responseRationalCoreBasis,eagerFiniteMatrix_eq,eagerGramInverseSqrtNewton_exact,k,q]
  rw [hEval]
  change ‖((responseProjectedCalibrationApprox q) *
    gramInverseSqrtNewton ((responseProjectedCalibrationApprox q)ᴴ * responseProjectedCalibrationApprox q) k
    ).map gaussianRatComplex - V*R‖ ≤ _
  rw [Matrix.map_mul, gaussianRat_matrix_newton, Matrix.map_mul,
    Matrix.conjTranspose_map _ gaussianRatComplex_star]
  exact hFinal

end QMA1D

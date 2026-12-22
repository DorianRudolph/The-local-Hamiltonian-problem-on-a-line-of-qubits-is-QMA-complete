import QMA1D.ReferenceLocalXYZ
import QMA1D.MatrixOperatorNorm
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-! Exact dyadic energy and source-basis calibration for the physical three-qubit core. -/

namespace QMA1D

open Matrix Complex
open scoped Kronecker Matrix.Norms.L2Operator

set_option exponentiation.threshold 2048
set_option maxRecDepth 4096

noncomputable section

def responseCalibrationEnergyNum : ℤ := -483114748014243752923650092622825638418385660561905819940277509064578362445739

def responseCalibrationBasisNum : Matrix (Fin 8) (Fin 2) GaussianInt :=
  !![⟨-64226602027081416690487657917356086354100209320120045386517097878882960311969, -990741287161129817294604347471665427378709708697906651655517⟩, ⟨-1796463215350565590265692483200768807603403727646048957100270, 634286601887995309184827637853159414462584547535799937511803⟩;
     ⟨-10625023783247321213614121631120916257068222160090244267839027352514904380427, -10625023783247321070000515095258698443303662222016028600776191873659723583282⟩, ⟨14762297394080251750311457254178110977952998363690560488039964956411226708552, -5397806284088511261795632940813869192036637621880944570467086447679415806874⟩;
     ⟨-15718197639418267131252984189751939427736944199209670278773727958410385311720, -15718197639418268599606164519153401441270460432279871078522140170761243395771⟩, ⟨-30796074380502773176951827719820635898831549050644575623227497115912387364510, 11260526690310042178302623959866002724903149747086961543536133438713390054264⟩;
     ⟨561123810107576574269440312290296494424003993853012382762072, -15718197639418268034670795243740282508878648451919858539634814774242607839170⟩, ⟨-13627617234949243269879000090287488976134891310064296476574483840970396532266, -6330111317098363285974923462165875422001641589706331208225119324300710842381⟩;
     ⟨59133428170910467877074810744945591741226090915291018874851220135722931050988, 59133428170910470172836477372434997041557310831044870773630859585151972322879⟩, ⟨14762297394080254390422236692829399931663721628633472294950245217903108262468, -5397806284088509999520518054768361015971513404776652213638594539549693505345⟩;
     ⟨-34401605244307274811316759999052922289723339632840417181775, 32790206748244880458892320199894809569047692883854640369392548101240248066144⟩, ⟨-20160103678168762898139230747087575500626550363508313264282602331430477354657, -9364491109991740165729458306287098971487428659407810044358717185529600682737⟩;
     ⟨-1531030007361247482324573325961251402943189094532767925130383, -15718197639418270080744058208526852032955364628866479113361202137294120912945⟩, ⟨75844321983930821226184260301490365662384997203790906558397760618309328344214, 35230150117282833608922565815561919528973731597216148432231112064908461827882⟩;
     ⟨-21213181717843796390819552249523240486150001305463880167882, -1905032697452649654147601048894044173122021468439357896674171⟩, ⟨22056139258487064601795388418018514013776146121353951468460994536191518954950, 60320669168663276886935704428267247357928147989040386340229432108377827723458⟩]

def responseCoreMatrixNum : Matrix (Fin 8) (Fin 8) GaussianInt :=
  !![⟨-2, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
     ⟨-1, -1⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩;
     ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨-1, 1⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩;
     ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩;
     ⟨1, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩;
     ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨-1, -1⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩;
     ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩, ⟨-1, 1⟩;
     ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-2, 0⟩]


/-- The dyadic energy in the physical response certificate. -/
noncomputable def responseCalibrationEnergy : ℝ := (responseCalibrationEnergyNum : ℝ) / 2 ^ 256

/-- The exact dyadic core basis in the certificate's big-endian spin order. -/
noncomputable def responseCalibrationBasis : Matrix (Fin 8) (Fin 2) ℂ :=
  fun i j => (responseCalibrationBasisNum i j : ℂ) / 2 ^ 256

def responseCoreBits (i : Fin 8) (q : Fin 3) : Fin 2 :=
  ⟨i.val / 2 ^ (2 - q.val) % 2, Nat.mod_lt _ (by decide)⟩

noncomputable def responseCoreBasis : Fin 8 ≃ SpinConfig 2 3 :=
  Equiv.ofBijective responseCoreBits (by decide +kernel)

theorem responseCoreBasis_apply (i : Fin 8) : responseCoreBasis i = responseCoreBits i := rfl

private theorem response_coreCubic_lt {x y : ℝ} (hx : x ≤ -4) (hy : y ≤ -4) (hxy : x < y) :
    coreCubic x < coreCubic y := by
  have hx₂ : 16 ≤ x ^ 2 := by
    have hp := mul_nonneg_of_nonpos_of_nonpos ((show x + 4 ≤ 0 by linarith [hx])) (show x - 4 ≤ 0 by linarith)
    nlinarith
  have hy₂ : 16 ≤ y ^ 2 := by
    have hp := mul_nonneg_of_nonpos_of_nonpos (show y + 4 ≤ 0 by linarith) (show y - 4 ≤ 0 by linarith)
    nlinarith
  have hxy₂ : 16 ≤ x * y := by
    have hp := mul_nonneg (show 0 ≤ -x - 4 by linarith) (show 0 ≤ -y by linarith)
    nlinarith
  have hFactor : 0 < y ^ 2 + x * y + x ^ 2 - 2 * (y + x) - 20 := by linarith
  have h : coreCubic y - coreCubic x = (y - x) * (y ^ 2 + x * y + x ^ 2 - 2 * (y + x) - 20) := by
    unfold coreCubic
    ring
  rw [← sub_pos, h]
  exact mul_pos (sub_pos.mpr hxy) hFactor

/-- The paper's 256-bit energy calibration lies within (2^{-250}) of the physical ground
energy, using the core gap theorem's isolated cubic root. -/
theorem responseCalibrationEnergy_close :
    |coreGroundLevel - responseCalibrationEnergy| < 1 / (2 : ℝ) ^ 250 := by
  let r : ℝ := 1 / 2 ^ 250
  let e := responseCalibrationEnergy
  have hu : e + r < -4 := by norm_num [e, r, responseCalibrationEnergy, responseCalibrationEnergyNum]
  have hl : e - r < -4 := by norm_num [e, r, responseCalibrationEnergy, responseCalibrationEnergyNum]
  have hLo : coreCubic (e - r) < 0 := by
    norm_num [coreCubic, e, r, responseCalibrationEnergy, responseCalibrationEnergyNum]
  have hHi : 0 < coreCubic (e + r) := by
    norm_num [coreCubic, e, r, responseCalibrationEnergy, responseCalibrationEnergyNum]
  have hGround := coreGroundLevel_spec.1.2
  have hRoot := coreGroundLevel_spec.2.1
  have hLeft : e - r < coreGroundLevel := by
    by_contra h
    rcases (le_of_not_gt h).lt_or_eq with h' | h'
    · have h' := response_coreCubic_lt hGround.le hl.le h'
      rw [hRoot] at h'
      linarith
    · rw [← h'] at hLo
      linarith
  have hRight : coreGroundLevel < e + r := by
    by_contra h
    rcases (le_of_not_gt h).lt_or_eq with h' | h'
    · have h' := response_coreCubic_lt hu.le hGround.le h'
      rw [hRoot] at h'
      linarith
    · rw [h'] at hHi
      linarith
  apply abs_lt.mpr
  change -r < coreGroundLevel - e ∧ coreGroundLevel - e < r
  exact ⟨by linarith, by linarith⟩

noncomputable def responseCoreMatrix : Matrix (Fin 8) (Fin 8) ℂ :=
  (referenceSpinMatrix physicalCoreXYZ).submatrix responseCoreBasis responseCoreBasis

set_option maxHeartbeats 1500000 in
theorem responseCoreMatrix_eq_numerator :
    responseCoreMatrix = responseCoreMatrixNum.map GaussianInt.toComplex := by
  ext i j
  simp only [responseCoreMatrix, Matrix.submatrix_apply, referenceSpinMatrix, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sum_apply, Matrix.map_apply, responseCoreBasis_apply, physicalCoreXYZ,
    Fin.sum_univ_three, coreSumPauliAxes]
  fin_cases i <;> fin_cases j <;>
    norm_num [responseCoreMatrixNum, responseCoreBits, embedSite, embedBond, localMatrix,
      bondLeft, bondRight, Fin.sum_univ_succ, Fin.forall_fin_succ, Matrix.of_apply, Finset.mem_insert, Finset.mem_singleton,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.smul_apply, Complex.ofReal_neg, smul_eq_mul,
      pauliMat, pauliX, pauliY, pauliZ, GaussianInt.toComplex_def, Complex.I_sq]

/-- The entrywise sum of absolute Gaussian-integer components bounds the operator norm
of the corresponding complex matrix. -/
def responseGaussianEntrySum {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n GaussianInt) : ℤ :=
  ∑ i, ∑ j, (abs ((A i j).re) + abs ((A i j).im))

theorem response_norm_le_entry_sum {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Nonempty n] (A : Matrix m n ℂ) : ‖A‖ ≤ ∑ i, ∑ j, ‖A i j‖ := by
  rw [← operatorNorm_eq_l2]
  apply opNorm_le_of_unit_bound
  intro v hv
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hRow (i : m) : ‖(A.mulVec v) i‖ ≤ ∑ j, ‖A i j‖ := by
    change ‖∑ j, A i j * v j‖ ≤ _
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_vecNormSq_eq_one hv j)
  rw [vecNormSq_sum_normSq]
  simp only [← Complex.sq_norm]
  calc
    _ ≤ ∑ i, (∑ j, ‖A i j‖) ^ 2 := by
      exact Finset.sum_le_sum fun i _ =>
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hRow i)
    _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => by positivity

private theorem response_gaussian_norm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Nonempty n] (A : Matrix m n GaussianInt) :
    ‖A.map GaussianInt.toComplex‖ ≤ (responseGaussianEntrySum A : ℝ) := by
  refine (response_norm_le_entry_sum _).trans ?_
  unfold responseGaussianEntrySum
  push_cast
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  change ‖(A i j : ℂ)‖ ≤ |((A i j).re : ℝ)| + |((A i j).im : ℝ)|
  rw [GaussianInt.toComplex_def]
  exact (norm_add_le _ _).trans_eq (by simp)

private def responseCalibrationMetricNum : Matrix (Fin 2) (Fin 2) GaussianInt :=
  responseCalibrationBasisNumᴴ * responseCalibrationBasisNum - (2 : GaussianInt)^512 • 1

private def responseCalibrationResidualNum : Matrix (Fin 8) (Fin 2) GaussianInt :=
  (2 : GaussianInt)^256 • (responseCoreMatrixNum * responseCalibrationBasisNum) -
    (responseCalibrationEnergyNum : GaussianInt) • responseCalibrationBasisNum

set_option maxHeartbeats 1500000 in
private theorem response_calibration_metric_integer :
    responseGaussianEntrySum responseCalibrationMetricNum < (2 : ℤ)^272 := by decide +kernel

set_option maxHeartbeats 1500000 in
private theorem response_calibration_residual_integer :
    responseGaussianEntrySum responseCalibrationResidualNum < (2 : ℤ)^272 := by decide +kernel

private theorem response_scaled_gaussian_bound {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Nonempty n] (A : Matrix m n GaussianInt)
    (hA : responseGaussianEntrySum A < (2 : ℤ)^272) :
    ‖((2 : ℂ)^512)⁻¹ • A.map GaussianInt.toComplex‖ < 1 / (2 : ℝ)^240 := by
  have h : ‖A.map GaussianInt.toComplex‖ < (2 : ℝ)^272 := by
    refine (response_gaussian_norm A).trans_lt ?_
    exact_mod_cast hA
  rw [norm_smul, norm_inv, norm_pow]
  have hTwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [hTwo]
  refine (mul_lt_mul_of_pos_left h (by positivity)).trans_eq ?_
  norm_num

private theorem response_calibration_basis_scaled :
    responseCalibrationBasis = ((2 : ℂ)^256)⁻¹ • responseCalibrationBasisNum.map GaussianInt.toComplex := by
  ext i j
  simp [responseCalibrationBasis, div_eq_mul_inv, mul_comm]

private theorem response_calibration_metric_eq :
    responseCalibrationBasisᴴ * responseCalibrationBasis - 1 =
      ((2 : ℂ)^512)⁻¹ • responseCalibrationMetricNum.map GaussianInt.toComplex := by
  let f := GaussianInt.toComplex
  have hStar : ∀ z, f (star z) = star (f z) := GaussianInt.toComplex_star
  rw [responseCalibrationMetricNum, Matrix.map_sub f (map_sub f), Matrix.map_mul (f := f),
    Matrix.map_smul' f _ _ (map_mul f), Matrix.map_one f (map_zero f) (map_one f),
    Matrix.conjTranspose_map f hStar, response_calibration_basis_scaled,
    Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul, smul_smul]
  simp only [map_pow, map_ofNat, star_inv₀, star_pow, star_ofNat]
  have hProd : ((2 : ℂ)^256)⁻¹ * ((2 : ℂ)^256)⁻¹ = ((2 : ℂ)^512)⁻¹ := by
    rw [← mul_inv, ← pow_add]
  rw [hProd, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0)), one_smul]

private theorem response_calibration_residual_eq :
    responseCoreMatrix * responseCalibrationBasis - (responseCalibrationEnergy : ℂ) • responseCalibrationBasis =
      ((2 : ℂ)^512)⁻¹ • responseCalibrationResidualNum.map GaussianInt.toComplex := by
  let f := GaussianInt.toComplex
  rw [responseCalibrationResidualNum, Matrix.map_sub f (map_sub f),
    Matrix.map_smul' f _ _ (map_mul f), Matrix.map_smul' f _ _ (map_mul f),
    Matrix.map_mul (f := f), ← responseCoreMatrix_eq_numerator, response_calibration_basis_scaled,
    Matrix.mul_smul, smul_sub, smul_smul, smul_smul, smul_smul]
  simp only [map_pow, map_ofNat, map_intCast, responseCalibrationEnergy, Complex.ofReal_div,
    Complex.ofReal_intCast, Complex.ofReal_pow, Complex.ofReal_ofNat]
  have hh : (2 : ℂ)^512 = (2 : ℂ)^256 * (2 : ℂ)^256 := by rw [← pow_add]
  have hNonzero : (2 : ℂ)^256 ≠ 0 := pow_ne_zero _ (by norm_num)
  have heq : (((2 : ℂ)^256 * (2 : ℂ)^256)⁻¹ * (2 : ℂ)^256) = ((2 : ℂ)^256)⁻¹ := by
    field_simp
  have heq' (a : ℂ) : ((2 : ℂ)^256 * (2 : ℂ)^256)⁻¹ * a =
      a / (2 : ℂ)^256 * ((2 : ℂ)^256)⁻¹ := by field_simp
  rw [hh, heq, heq']

/-- Operator-norm precision of the dyadic basis Gram matrix. -/
theorem responseCalibrationMetric_bound :
    ‖responseCalibrationBasisᴴ * responseCalibrationBasis - 1‖ < 1 / (2 : ℝ)^240 := by
  rw [response_calibration_metric_eq]
  exact response_scaled_gaussian_bound _ response_calibration_metric_integer

/-- Operator-norm residual of the dyadic ground basis in the physical core. -/
theorem responseCalibrationResidual_bound :
    ‖responseCoreMatrix * responseCalibrationBasis - (responseCalibrationEnergy : ℂ) •
      responseCalibrationBasis‖ < 1 / (2 : ℝ)^240 := by
  rw [response_calibration_residual_eq]
  exact response_scaled_gaussian_bound _ response_calibration_residual_integer

end
end QMA1D

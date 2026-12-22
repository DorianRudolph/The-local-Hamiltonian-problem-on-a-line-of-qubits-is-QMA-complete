import QMA1D.InverseSquareRootNewton
import QMA1D.SiteIsometry

/-! Polynomial approximation of the inverse Gram square root in operator norm. -/

namespace QMA1D

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix Newton–Schulz uses only matrix arithmetic and one fixed scalar per step. -/
def gramInverseSqrtNewton {K : Type*} [Field K] (G : Matrix ι ι K) : ℕ → Matrix ι ι K
  | 0 => 1
  | k+1 =>
    let Y := gramInverseSqrtNewton G k
    ((2 : K)⁻¹) • (Y * ((3 : K) • 1 - G * Y^2))

private theorem newton_diagonal (a : ι → ℝ) (k : ℕ) :
    gramInverseSqrtNewton (Matrix.diagonal (fun i => (a i : ℂ))) k =
      Matrix.diagonal (fun i => ((inverseSqrtNewton (a i) k : ℝ) : ℂ)) := by
  induction k with
  | zero => simp [gramInverseSqrtNewton, inverseSqrtNewton]
  | succ k ih =>
    rw [gramInverseSqrtNewton, ih, Matrix.diagonal_pow, Matrix.diagonal_mul_diagonal',
      ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub, Matrix.diagonal_mul_diagonal',
      ← Matrix.diagonal_smul]
    congr 1
    funext i
    simp only [Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, Pi.one_apply, Pi.sub_apply, smul_eq_mul, mul_one,
      inverseSqrtNewton, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    ring

private theorem newton_conjugation (F : Matrix ι ι ℂ ≃⋆ₐ[ℂ] Matrix ι ι ℂ) (G : Matrix ι ι ℂ) (k : ℕ) :
    gramInverseSqrtNewton (F G) k = F (gramInverseSqrtNewton G k) := by
  induction k with
  | zero => simp [gramInverseSqrtNewton]
  | succ k ih => rw [gramInverseSqrtNewton, gramInverseSqrtNewton, ih, map_smul, map_mul, map_sub, map_smul,
      map_one, map_mul, map_pow]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
/-- A Hermitian Gram matrix within one half of identity can be normalized to any
binary precision using the same matrix recurrence. -/
theorem gramInverseSqrtNewton_error (G : Matrix ι ι ℂ) (hG : G.PosSemidef)
    (hNear : ‖G - 1‖ ≤ (1 / 2 : ℝ)) (p : ℕ) :
    ‖gramInverseSqrtNewton G ((p+1).log2+1) - (CFC.sqrt G)⁻¹‖ ≤ (1 / 2 : ℝ)^p := by
  let a := hG.isHermitian.eigenvalues
  let D := Matrix.diagonal (fun i => (a i : ℂ))
  let F := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hG.isHermitian.eigenvectorUnitary
  have hFD : F D = G := hG.isHermitian.spectral_theorem.symm
  have hNorm (A : Matrix ι ι ℂ) : ‖F A‖ = ‖A‖ := by
    dsimp only [F]
    rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul]
  have hD : ‖D - 1‖ ≤ (1 / 2 : ℝ) := by
    rw [← hNorm, map_sub, hFD, map_one]
    exact hNear
  have hEigen : ∀ i, (1 / 2 : ℝ) ≤ a i ∧ a i ≤ 3 / 2 := by
    dsimp only [D] at hD
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal,
      pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hD
    intro i
    have h := hD i
    change ‖(a i : ℂ) - 1‖ ≤ _ at h
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
    obtain ⟨hl, hh⟩ := abs_le.mp h
    exact ⟨by linarith, by linarith⟩
  let S := Matrix.diagonal (fun i => (Real.sqrt (a i) : ℂ))
  let E := Matrix.diagonal (fun i => (((Real.sqrt (a i))⁻¹ : ℝ) : ℂ))
  have hS : CFC.sqrt G = F S := by
    have hS₀ : S.PosSemidef := Matrix.PosSemidef.diagonal fun i =>
      Complex.nonneg_iff.mpr ⟨by simpa using Real.sqrt_nonneg (a i), by simp⟩
    let U : Matrix ι ι ℂ := hG.isHermitian.eigenvectorUnitary
    have hS₁ : (F S).PosSemidef := by
      change (U * S * Uᴴ).PosSemidef
      simpa only [Matrix.conjTranspose_conjTranspose] using hS₀.conjTranspose_mul_mul_same Uᴴ
    apply CFC.sqrt_unique _ hS₁.nonneg
    rw [← map_mul]
    have hSD : S * S = D := by
      dsimp only [S, D]
      rw [Matrix.diagonal_mul_diagonal']
      congr 1
      funext i
      rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by linarith [(hEigen i).1])]
    rw [hSD, hFD]
  have hE : (CFC.sqrt G)⁻¹ = F E := by
    rw [hS]
    apply Matrix.inv_eq_left_inv
    rw [← map_mul]
    have hES : E * S = 1 := by
      dsimp only [E, S]
      rw [Matrix.diagonal_mul_diagonal', ← Matrix.diagonal_one]
      congr 1
      funext i
      change (((Real.sqrt (a i))⁻¹ : ℝ) : ℂ) * (Real.sqrt (a i) : ℂ) = 1
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by linarith [(hEigen i).1])),
        Complex.ofReal_one]
    rw [hES, map_one]
  rw [hE, ← hFD, newton_conjugation, ← map_sub, hNorm]
  dsimp only [D, E]
  rw [newton_diagonal, Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal,
    pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ)^p)]
  intro i
  change ‖((inverseSqrtNewton (a i) ((p+1).log2+1) : ℝ) : ℂ) - (((Real.sqrt (a i))⁻¹ : ℝ) : ℂ)‖ ≤ _
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact inverseSqrtNewton_dyadic_error _ (hEigen i).1 (hEigen i).2 p

theorem gramInverseSqrtNewton_norm_le_two (G : Matrix ι ι ℂ) (hG : G.PosSemidef)
    (hNear : ‖G-1‖ ≤ (1/2 : ℝ)) (k : ℕ) :
    ‖gramInverseSqrtNewton G k‖ ≤ 2 := by
  let a := hG.isHermitian.eigenvalues
  let D := Matrix.diagonal (fun i => (a i : ℂ))
  let F := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hG.isHermitian.eigenvectorUnitary
  have hFD : F D = G := hG.isHermitian.spectral_theorem.symm
  have hNorm (A : Matrix ι ι ℂ) : ‖F A‖ = ‖A‖ := by
    dsimp only [F]
    rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul]
  have hD : ‖D-1‖ ≤ (1/2 : ℝ) := by
    rw [← hNorm, map_sub, hFD, map_one]
    exact hNear
  have hEigen : ∀ i, (1/2 : ℝ) ≤ a i ∧ a i ≤ 3/2 := by
    dsimp only [D] at hD
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal,
      pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)] at hD
    intro i
    have h := hD i
    change ‖(a i : ℂ)-1‖ ≤ _ at h
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
    obtain ⟨hl, hh⟩ := abs_le.mp h
    exact ⟨by linarith, by linarith⟩
  rw [← hFD, newton_conjugation, hNorm]
  dsimp only [D]
  rw [newton_diagonal, Matrix.l2_opNorm_diagonal,
    pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  intro i
  obtain ⟨hError, hPos⟩ := inverseSqrtNewton_residual (a i) (hEigen i).1 (hEigen i).2 k
  have hr : (1/2 : ℝ)^(2^k) ≤ 1/2 := by
    simpa only [pow_one] using
      pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) (Nat.one_le_two_pow)
  have hLow := (abs_le.mp (hError.trans hr)).1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hPos.le]
  have hh := mul_le_mul_of_nonneg_right (hEigen i).1 (sq_nonneg (inverseSqrtNewton (a i) k))
  nlinarith

end

end QMA1D

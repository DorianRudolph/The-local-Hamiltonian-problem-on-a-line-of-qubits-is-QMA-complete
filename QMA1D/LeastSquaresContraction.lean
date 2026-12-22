import QMA1D.FiniteRationalMatrixSolve
import QMA1D.ContractiveMatrixPower
import QMA1D.LinearSolveStability

/-! Uniform geometric convergence of the determinant-free rational solver. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Ring

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

noncomputable section

private theorem gram_lower_of_left_inverse {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A X : Matrix ι ι ℂ) (hX : X*A=1) {B : ℝ} (hB : 0<B) (hNorm : ‖X‖≤B) :
    (Aᴴ*A-(((B^2)⁻¹ : ℝ) : ℂ) • 1).PosSemidef := by
  have hUpper : (((B^2 : ℝ) : ℂ) • 1-Xᴴ*X).PosSemidef := by
    apply hermitian_norm_upper_posSemidef _ (Matrix.isHermitian_conjTranspose_mul_self X)
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose,pow_two]
    exact mul_le_mul hNorm hNorm (norm_nonneg _) hB.le
  have h := hUpper.conjTranspose_mul_mul_same A
  have hTerm : Aᴴ*(Xᴴ*X)*A=1 := by
    calc
      _ = (X*A)ᴴ*(X*A) := by rw [Matrix.conjTranspose_mul]; noncomm_ring
      _ = 1 := by rw [hX,Matrix.conjTranspose_one,Matrix.one_mul]
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hTerm] at h
  have hS := h.smul (inv_nonneg.mpr (sq_nonneg B))
  have hs : ((B^2)⁻¹ : ℝ) • ((((B^2 : ℝ) : ℂ)) • (Aᴴ*A)-1) =
      Aᴴ*A-(((B^2)⁻¹ : ℝ) : ℂ) • 1 := by
    have hc : (B^2)⁻¹*((B^2) : ℝ)=1 := inv_mul_cancel₀ (pow_ne_zero _ hB.ne')
    rw [show (B^2 : ℝ)⁻¹ • ((((B^2 : ℝ) : ℂ)) • (Aᴴ*A)-1) =
      (((B^2)⁻¹ : ℝ) : ℂ) • ((((B^2 : ℝ) : ℂ)) • (Aᴴ*A)-1) by
      ext i j : 1; exact Complex.real_smul,smul_sub,smul_smul,← Complex.ofReal_mul,hc,Complex.ofReal_one,one_smul]
  exact hs ▸ hS

theorem leastSquares_shift_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A X : Matrix ι ι ℂ) (hX : X*A=1) {B b : ℝ}
    (hB : 0<B) (hb : 0<b) (hNorm : ‖X‖≤B) (hA : ‖A‖^2≤b) (hGap : (B^2)⁻¹≤b) :
    ‖1-((b⁻¹ : ℝ) : ℂ) • (Aᴴ*A)‖≤1-(B^2)⁻¹/b := by
  apply shiftedMatrix_norm_le _ hb hGap (gram_lower_of_left_inverse A X hX hB hNorm)
  apply hermitian_norm_upper_posSemidef _ (Matrix.isHermitian_conjTranspose_mul_self A)
  exact (Matrix.l2_opNorm_mul _ _).trans (by rwa [Matrix.l2_opNorm_conjTranspose,← pow_two])

theorem finiteLeastSquaresInverse_uniform {n : ℕ} [NeZero n] {D B : ℝ} (hD : 0<D) (hB : 0<B) :
    ∃ (μ : ℚ) (stride : ℕ), 0<μ ∧ 0<stride ∧ ∀ (A : Matrix (Fin n) (Fin n) GaussianRat)
      (X : Matrix (Fin n) (Fin n) ℂ), let M := A.map gaussianRatComplex
      X*M=1 → M*X=1 → ‖M‖≤D → ‖X‖≤B → ∀ p : ℕ,
        ‖(finiteLeastSquaresInverse A μ (stride*p)).map gaussianRatComplex-X‖≤B*(1/2 : ℝ)^p := by
  let γ := (B^2)⁻¹
  have hγ : 0<γ := inv_pos.mpr (pow_pos hB _)
  let s := ⌈1+D^2+γ⌉₊
  let b : ℝ := s
  have hb : 1+D^2+γ≤b := Nat.le_ceil _
  have hb0 : 0<b := by linarith only [hb,hγ,sq_nonneg D]
  have hγb : γ≤b := by linarith only [hb,sq_nonneg D]
  let q := 1-γ/b
  have hq : q<1 := sub_lt_self _ (div_pos hγ hb0)
  have hq0 : 0≤q := sub_nonneg.mpr ((div_le_iff₀ hb0).mpr (by rwa [one_mul]))
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ)<1/2) hq
  have hk0 : 0<k := by
    by_contra! h
    have hZ := Nat.eq_zero_of_le_zero h
    rw [hZ,pow_zero] at hk
    norm_num at hk
  let μ : ℚ := (s : ℚ)⁻¹
  have hS : 0<s := Nat.cast_pos.mp (show (0 : ℝ)<(s : ℝ) from hb0)
  have hμ : 0<μ := inv_pos.mpr (Nat.cast_pos.mpr hS)
  have hμR : (μ : ℝ)=b⁻¹ := by simp [μ,b]
  refine ⟨μ,k,hμ,hk0,fun A X hL hR hM hX p => ?_⟩
  let M := A.map gaussianRatComplex
  have hM' : ‖M‖^2≤b :=
    (pow_le_pow_left₀ (norm_nonneg _) hM _).trans (by linarith only [hb,hγ])
  have hQ : ‖1-((μ : ℝ) : ℂ) • (Mᴴ*M)‖≤q := by
    rw [hμR]
    exact leastSquares_shift_bound M X hL hB hb0 hX hM' hγb
  rw [norm_sub_rev]
  refine (finiteLeastSquaresInverse_error A μ (k*p) X hR hQ).trans ?_
  rw [pow_mul,mul_comm B]
  exact mul_le_mul (pow_le_pow_left₀ (pow_nonneg hq0 _) hk.le _) hX (norm_nonneg _) (pow_nonneg (by norm_num) _)

end
end QMA1D

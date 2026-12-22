import QMA1D.ResponseInverseBound
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.NoncommRing

/-! Norm bounds for computing an isolated spectral projector by matrix powers. -/

namespace QMA1D

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem hermitian_norm_upper_posSemidef (A : Matrix ι ι ℂ) (hA : A.IsHermitian) {b : ℝ}
    (hBound : ‖A‖ ≤ b) : ((b : ℂ) • (1 : Matrix ι ι ℂ)-A).PosSemidef := by
  have hOrd := hA.isSelfAdjoint.le_algebraMap_norm_self
  have hMono : algebraMap ℝ (Matrix ι ι ℂ) ‖A‖ ≤ algebraMap ℝ (Matrix ι ι ℂ) b :=
    algebraMap_mono (Matrix ι ι ℂ) hBound
  have h := sub_nonneg.mpr (hOrd.trans hMono)
  rw [Algebra.algebraMap_eq_smul_one] at h
  have hScal : b • (1 : Matrix ι ι ℂ) = (b : ℂ) • 1 := Matrix.ext fun _ _ => Complex.real_smul
  rwa [hScal, Matrix.nonneg_iff_posSemidef] at h

/-- Scaling a positive matrix whose spectrum is bounded between `g` and `b`
gives a positive contraction. -/
theorem shiftedMatrix_norm_le (A : Matrix ι ι ℂ) {g b : ℝ} (hb : 0 < b) (hgb : g ≤ b)
    (hLower : (A-(g : ℂ) • 1).PosSemidef) (hUpper : ((b : ℂ) • 1-A).PosSemidef) :
    ‖1-((b⁻¹ : ℝ) : ℂ) • A‖ ≤ 1-g/b := by
  let T := 1-((b⁻¹ : ℝ) : ℂ) • A
  have hScal (r : ℝ) (M : Matrix ι ι ℂ) : r • M = (r : ℂ) • M := by
    ext i j : 1
    exact Complex.real_smul
  have hPos : T.PosSemidef := by
    have h := hUpper.smul (inv_nonneg.mpr hb.le)
    rw [hScal, smul_sub, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hb.ne',
      Complex.ofReal_one, one_smul] at h
    exact h
  have hMax : ((1-g/b : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)-T =
      ((b⁻¹ : ℝ) : ℂ) • (A-(g : ℂ) • 1) := by
    dsimp only [T]
    rw [smul_sub, smul_smul]
    push_cast
    module
  have hMaxPos : (((1-g/b : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)-T).PosSemidef := by
    rw [hMax, ← hScal]
    exact hLower.smul (inv_nonneg.mpr hb.le)
  have hBudget : 0 ≤ 1-g/b := sub_nonneg.mpr ((div_le_iff₀ hb).mpr (by simpa using hgb))
  apply (CStarAlgebra.norm_le_iff_le_algebraMap T hBudget hPos.nonneg).mpr
  rw [← sub_nonneg, Algebra.algebraMap_eq_smul_one, hScal]
  exact hMaxPos.nonneg

/-- A perturbation of a contraction is amplified by at most the number of powers. -/
theorem contractiveMatrix_power_error (A B : Matrix ι ι ℂ)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (k : ℕ) :
    ‖A^k-B^k‖ ≤ (k : ℝ)*‖A-B‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hPow : ‖B^k‖ ≤ 1 := (norm_pow_le B k).trans (pow_le_one₀ (norm_nonneg _) hB)
    have hDiff : A^(k+1)-B^(k+1) = A*(A^k-B^k)+(A-B)*B^k := by
      rw [pow_succ', pow_succ']
      noncomm_ring
    rw [hDiff]
    calc
      _ ≤ ‖A*(A^k-B^k)‖+‖(A-B)*B^k‖ := norm_add_le _ _
      _ ≤ ‖A^k-B^k‖ + ‖A-B‖ := by
        exact add_le_add
          ((Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hA))
          ((Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hPow))
      _ ≤ _ := by push_cast; linarith

/-- If the ground projector is the stationary sector of a contraction, applying its
powers to a seed yields a geometric approximation to the projected seed. -/
theorem projector_filter_error {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P T : Matrix ι ι ℂ) (V : Matrix ι κ ℂ)
    (hPT : P*T=P) (hTP : T*P=P) (hPP : P*P=P) {q : ℝ} (hq : ‖T-P‖ ≤ q) (k : ℕ) :
    ‖T^k*V-P*V‖ ≤ q^k*‖(1-P)*V‖ := by
  have hKill (j : ℕ) : P*T^j = P := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', ← Matrix.mul_assoc, hPT, ih]
  have hExpand : T^k*V-P*V = (T-P)^k*((1-P)*V) := by
    induction k with
    | zero => simp [Matrix.sub_mul]
    | succ k ih =>
      have hStep : T*(T^k*V-P*V) = (T-P)*(T^k*V-P*V) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hTP, hPP, hKill,
          sub_self, Matrix.zero_mul, sub_zero]
      rw [pow_succ', pow_succ', Matrix.mul_assoc, Matrix.mul_assoc, ← ih, ← hStep,
        Matrix.mul_sub, ← Matrix.mul_assoc T P, hTP]
  rw [hExpand]
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
    ((norm_pow_le (T-P) k).trans (pow_le_pow_left₀ (norm_nonneg _) hq _)) (norm_nonneg _))

/-- Bounding the shifted spectrum controls the decay on the complement of the ground projector. -/
theorem projector_filter_gap_error {κ : Type*} [Fintype κ] [DecidableEq κ]
    (D P : Matrix ι ι ℂ) (V : Matrix ι κ ℂ)
    (hD : D.IsHermitian) (hP : P.IsHermitian) (hPP : P*P=P) (hDP : D*P=0)
    {g b : ℝ} (hb : 0 < b) (hgb : g ≤ b)
    (hGap : (D-(g : ℂ) • (1-P)).PosSemidef) (hBound : ‖D+(g : ℂ) • P‖ ≤ b)
    (k : ℕ) :
    ‖(1-((b⁻¹ : ℝ) : ℂ) • D)^k*V-P*V‖ ≤ (1-g/b)^k*‖(1-P)*V‖ := by
  let S := 1-P
  let A := D+(g : ℂ) • P
  let T := 1-((b⁻¹ : ℝ) : ℂ) • D
  let R := 1-((b⁻¹ : ℝ) : ℂ) • A
  have hPL : P*D=0 := by
    simpa only [Matrix.conjTranspose_mul, hD.eq, hP.eq, Matrix.conjTranspose_zero] using
      congrArg Matrix.conjTranspose hDP
  have hPT : P*T=P := by simp only [T, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hPL, smul_zero, sub_zero]
  have hTP : T*P=P := by simp only [T, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hDP, smul_zero, sub_zero]
  have hS : S.IsHermitian := Matrix.isHermitian_one.sub hP
  have hSS : S*S=S := by
    simp only [S, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPP, sub_self, sub_zero]
  have hSn : ‖S‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self S
    rw [hS.eq, hSS] at h
    nlinarith [norm_nonneg S]
  have hLower : (A-(g : ℂ) • 1).PosSemidef := by
    convert hGap using 1
    simp only [A, smul_sub]
    abel
  have hUpper := hermitian_norm_upper_posSemidef A (hD.add (hP.smul (Complex.conj_ofReal g))) hBound
  have hRn : ‖R‖ ≤ 1-g/b := shiftedMatrix_norm_le A hb hgb hLower hUpper
  have hRS : R*S = T-P := by
    have hDS : D*S=D := by simp [S, Matrix.mul_sub, hDP]
    have hPS : P*S=0 := by simp [S, Matrix.mul_sub, hPP]
    simp only [R, A, T, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.add_mul, hDS,
      hPS, smul_zero, add_zero, S, sub_right_comm]
  have hQn : ‖T-P‖ ≤ 1-g/b := by
    rw [← hRS]
    exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hSn).trans hRn)
  exact projector_filter_error P T V hPT hTP hPP hQn k

end
end QMA1D

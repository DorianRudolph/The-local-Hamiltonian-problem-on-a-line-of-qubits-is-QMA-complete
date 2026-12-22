import QMA1D.ParentGeometry
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Spectral operator-norm estimates for the finite variational model. -/

namespace QMA1D

open Matrix

private theorem unit_vec_exists (κ : Type*) [Fintype κ] [DecidableEq κ] [Nonempty κ] :
    ∃ v : κ → ℂ, vecNormSq v = 1 := by
  obtain ⟨j⟩ := ‹Nonempty κ›
  refine ⟨Pi.single j 1, ?_⟩
  rw [vecNormSq_sum_normSq, Finset.sum_eq_single j]
  · simp
  · intro k _ hne
    simp [hne]
  · simp

theorem opNorm_le_of_unit_bound {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (A : Matrix ι κ ℂ) {b : ℝ} (h : ∀ v, vecNormSq v = 1 →
      Real.sqrt (vecNormSq (A.mulVec v)) ≤ b) : opNorm A ≤ b := by
  obtain ⟨v, hv⟩ := unit_vec_exists κ
  unfold opNorm
  refine csSup_le ⟨_, ⟨v, hv, rfl⟩⟩ ?_
  rintro r ⟨w, hw, rfl⟩
  exact h w hw

theorem operatorNorm_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (A : Matrix ι κ ℂ) : 0 ≤ opNorm A := by
  obtain ⟨v, hv⟩ := unit_vec_exists κ
  exact (Real.sqrt_nonneg (vecNormSq (A.mulVec v))).trans
    (le_csSup (opNorm_bddAbove A) ⟨v, hv, rfl⟩)

private theorem sqrt_vecNormSq_eq_norm {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    Real.sqrt (vecNormSq v) = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ := by
  rw [EuclideanSpace.norm_eq, vecNormSq_sum_normSq]
  simp only [Complex.sq_norm]

theorem operatorNorm_add_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (A B : Matrix ι κ ℂ) : opNorm (A + B) ≤ opNorm A + opNorm B := by
  apply opNorm_le_of_unit_bound
  intro v hv
  rw [Matrix.add_mulVec]
  have h := norm_add_le
    (WithLp.toLp 2 (A.mulVec v) : EuclideanSpace ℂ ι)
    (WithLp.toLp 2 (B.mulVec v) : EuclideanSpace ℂ ι)
  rw [← WithLp.toLp_add, ← sqrt_vecNormSq_eq_norm, ← sqrt_vecNormSq_eq_norm,
    ← sqrt_vecNormSq_eq_norm] at h
  refine h.trans (add_le_add ?_ ?_)
  · simpa only [hv, Real.sqrt_one, mul_one] using opNorm_mulVec_le A v
  · simpa only [hv, Real.sqrt_one, mul_one] using opNorm_mulVec_le B v

theorem operatorNorm_smul_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (c : ℂ) (A : Matrix ι κ ℂ) : opNorm (c • A) ≤ ‖c‖ * opNorm A := by
  apply opNorm_le_of_unit_bound
  intro v hv
  rw [Matrix.smul_mulVec, vecNormSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [hv, Real.sqrt_one, mul_one] using opNorm_mulVec_le A v) (norm_nonneg _)

theorem operatorNorm_sum_le {ι κ α : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (s : Finset α) (A : α → Matrix ι κ ℂ) :
    opNorm (∑ a ∈ s, A a) ≤ ∑ a ∈ s, opNorm (A a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply opNorm_le_of_unit_bound
    intro v _
    simp [vecNormSq, innerVec]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    calc
      _ ≤ opNorm (A a) + opNorm (∑ b ∈ s, A b) := operatorNorm_add_le (A a) (∑ b ∈ s, A b)
      _ ≤ _ := add_le_add (le_refl (opNorm (A a))) ih

theorem operatorNorm_mul_le {ι κ μ : Type*}
    [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ] [Nonempty κ] [Nonempty μ]
    (A : Matrix ι κ ℂ) (B : Matrix κ μ ℂ) : opNorm (A * B) ≤ opNorm A * opNorm B := by
  apply opNorm_le_of_unit_bound
  intro v hv
  rw [← Matrix.mulVec_mulVec]
  exact (opNorm_mulVec_le A (B.mulVec v)).trans
    (mul_le_mul_of_nonneg_left (by
      simpa only [hv, Real.sqrt_one, mul_one] using opNorm_mulVec_le B v) (operatorNorm_nonneg A))

theorem operatorNorm_diagonal_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (d : ι → ℂ) {B : ℝ} (hB : 0 ≤ B) (hd : ∀ i, ‖d i‖ ≤ B) :
    opNorm (Matrix.diagonal d) ≤ B := by
  apply opNorm_le_of_unit_bound
  intro v hv
  rw [Real.sqrt_le_iff]
  refine ⟨hB, ?_⟩
  rw [vecNormSq_sum_normSq]
  simp only [Matrix.mulVec_diagonal, Complex.normSq_mul]
  calc
    _ ≤ ∑ i, B ^ 2 * Complex.normSq (v i) := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
      rw [← Complex.sq_norm]
      exact (sq_le_sq₀ (norm_nonneg _) hB).mpr (hd i)
    _ = _ := by rw [← Finset.mul_sum, ← vecNormSq_sum_normSq, hv, mul_one]

theorem opNorm_adjoint_isometry_le_one {D d : ℕ} [NeZero D] (W : Isometry D d) :
    opNorm W.matᴴ ≤ 1 := by
  apply opNorm_le_of_unit_bound
  intro v hv
  have hP : rayleigh W.proj v = vecNormSq (W.matᴴ.mulVec v) := by
    unfold rayleigh vecNormSq Isometry.proj
    rw [innerVec_mulVec_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec]
  have hQ : 0 ≤ rayleigh W.perpProj v := by
    rw [rayleigh_perpProj_eq]
    exact vecNormSq_nonneg _
  rw [Isometry.perpProj, rayleigh_sub, hP] at hQ
  have h1 : rayleigh (1 : Matrix (Fin D) (Fin D) ℂ) v = 1 := by
    rw [rayleigh, Matrix.one_mulVec]
    exact hv
  rw [h1] at hQ
  exact Real.sqrt_le_one.mpr (sub_nonneg.mp hQ)

theorem opNorm_mul_projection_le {ι : Type*} {D d : ℕ} [Fintype ι] [NeZero D] [NeZero d]
    (A : Matrix ι (Fin D) ℂ) (W : Isometry D d) :
    opNorm (A * W.proj) ≤ opNorm (A * W.mat) := by
  rw [Isometry.proj, ← Matrix.mul_assoc]
  exact (operatorNorm_mul_le _ _).trans
    (mul_le_of_le_one_right (operatorNorm_nonneg _) (opNorm_adjoint_isometry_le_one W))

end QMA1D

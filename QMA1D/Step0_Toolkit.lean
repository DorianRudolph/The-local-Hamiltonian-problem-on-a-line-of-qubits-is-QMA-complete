import QMA1D.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Step 0: Linear-Algebraic Toolkit (Section 2 of ai-8)

This module formalizes the three linear-algebraic tools from Section 2 (`sec:tools`):
1. Matrix compression (`O ↦ Wᴴ * O * W`) properties: Hermiticity preservation,
   PSD preservation, and the non-multiplicativity / leakage identity.
2. Tool 1: First-order subspace projection (the KKR Projection Lemma, Eq. `eq:projection`),
   including a complete proof of the variational upper bound `kkr_upper_bound`.
3. Tool 3: Exact ground-space flattening via Schur complements (Eq. `eq:schur`),
   proved completely via the congruence factorization.
-/

namespace QMA1D

open Matrix

section Compression

lemma innerVec_mulVec_conjTranspose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) (x : κ → ℂ) (y : ι → ℂ) :
    innerVec (A.mulVec x) y = innerVec x (Aᴴ.mulVec y) := by
  unfold innerVec Matrix.mulVec dotProduct
  simp only [conjTranspose_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

lemma innerVec_conjTranspose_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) (x : ι → ℂ) (y : κ → ℂ) :
    innerVec x (A.mulVec y) = innerVec (Aᴴ.mulVec x) y := by
  rw [innerVec_mulVec_conjTranspose, conjTranspose_conjTranspose]

lemma innerVec_conj_eq {ι : Type*} [Fintype ι] (x y : ι → ℂ) :
    star (innerVec x y) = innerVec y x := by
  unfold innerVec
  simp only [star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma innerVec_add_left {ι : Type*} [Fintype ι] (x y z : ι → ℂ) :
    innerVec (x + y) z = innerVec x z + innerVec y z := by
  unfold innerVec
  simp only [Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]

lemma innerVec_add_right {ι : Type*} [Fintype ι] (x y z : ι → ℂ) :
    innerVec x (y + z) = innerVec x y + innerVec x z := by
  unfold innerVec
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma innerVec_smul_right {ι : Type*} [Fintype ι] (c : ℂ) (x y : ι → ℂ) :
    innerVec x (c • y) = c * innerVec x y := by
  unfold innerVec
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma compress_hermitian {D d : ℕ} (W : Isometry D d) {O : Matrix (Fin D) (Fin D) ℂ}
    (hO : O.IsHermitian) : (compress W O).IsHermitian := by
  unfold compress Matrix.IsHermitian
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hO.eq, Matrix.mul_assoc]

lemma compress_nonneg {D d : ℕ} (W : Isometry D d) {O : Matrix (Fin D) (Fin D) ℂ}
    (hO : matLe 0 O) : matLe 0 (compress W O) := by
  intro ψ
  have h := hO (W.mat.mulVec ψ)
  have h0 : rayleigh (0 : Matrix (Fin D) (Fin D) ℂ) (W.mat.mulVec ψ) = 0 := by
    simp [rayleigh, innerVec]
  have h0' : rayleigh (0 : Matrix (Fin d) (Fin d) ℂ) ψ = 0 := by
    simp [rayleigh, innerVec]
  rw [h0] at h
  rw [h0']
  have heq : innerVec (W.mat.mulVec ψ) (O.mulVec (W.mat.mulVec ψ)) =
      innerVec ψ ((compress W O).mulVec ψ) := by
    rw [innerVec_mulVec_conjTranspose]
    simp [compress, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [rayleigh, heq] at h
  exact h

/-- Non-multiplicativity of compression (Section 2.1):
`Wᴴ (A B) W = (Wᴴ A W)(Wᴴ B W) + Wᴴ A Q B W`, where `Q = 1 - W Wᴴ`. -/
lemma compress_mul_eq {D d : ℕ} (W : Isometry D d) (A B : Matrix (Fin D) (Fin D) ℂ) :
    compress W (A * B) =
      (compress W A) * (compress W B) + W.matᴴ * A * W.perpProj * B * W.mat := by
  unfold compress Isometry.perpProj Isometry.proj
  have h1 : W.matᴴ * (A * B) * W.mat = W.matᴴ * A * (1 : Matrix (Fin D) (Fin D) ℂ) * B * W.mat := by
    simp [Matrix.mul_assoc]
  have h2 : (1 : Matrix (Fin D) (Fin D) ℂ) = W.mat * W.matᴴ + (1 - W.mat * W.matᴴ) := by
    abel
  conv_lhs => rw [h1, h2]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

end Compression

section KKR

lemma vecNormSq_single {d : ℕ} [NeZero d] :
    vecNormSq (Pi.single (0 : Fin d) (1 : ℂ)) = 1 := by
  unfold vecNormSq innerVec
  rw [Finset.sum_eq_single (0 : Fin d)]
  · simp
  · intro i _ hi
    simp [hi]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

lemma norm_le_one_of_vecNormSq_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : ι → ℂ} (hψ : vecNormSq ψ = 1) (i : ι) : ‖ψ i‖ ≤ 1 := by
  have hterm : ‖ψ i‖ ^ 2 ≤ vecNormSq ψ := by
    unfold vecNormSq innerVec
    have hre : (∑ j : ι, star (ψ j) * ψ j).re = ∑ j : ι, ‖ψ j‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hre]
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖ψ j‖) (Finset.mem_univ i)
  rw [hψ] at hterm
  nlinarith [norm_nonneg (ψ i)]

lemma rayleigh_bddBelow {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    BddBelow { r : ℝ | ∃ ψ : ι → ℂ, vecNormSq ψ = 1 ∧ r = rayleigh M ψ } := by
  refine ⟨-(∑ i : ι, ∑ j : ι, ‖M i j‖), ?_⟩
  rintro r ⟨ψ, hψ, rfl⟩
  have h1 : |rayleigh M ψ| ≤ ∑ i : ι, ∑ j : ι, ‖M i j‖ := by
    unfold rayleigh innerVec Matrix.mulVec dotProduct
    calc |(∑ i : ι, star (ψ i) * ∑ j : ι, M i j * ψ j).re|
        ≤ ‖∑ i : ι, star (ψ i) * ∑ j : ι, M i j * ψ j‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ i : ι, ‖star (ψ i) * ∑ j : ι, M i j * ψ j‖ := norm_sum_le _ _
      _ ≤ ∑ i : ι, ∑ j : ι, ‖M i j‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_mul, norm_star]
          have hi : ‖ψ i‖ ≤ 1 := norm_le_one_of_vecNormSq_eq_one hψ i
          calc ‖ψ i‖ * ‖∑ j : ι, M i j * ψ j‖
              ≤ 1 * ‖∑ j : ι, M i j * ψ j‖ := mul_le_mul_of_nonneg_right hi (norm_nonneg _)
            _ = ‖∑ j : ι, M i j * ψ j‖ := one_mul _
            _ ≤ ∑ j : ι, ‖M i j * ψ j‖ := norm_sum_le _ _
            _ ≤ ∑ j : ι, ‖M i j‖ := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [norm_mul]
                have hj : ‖ψ j‖ ≤ 1 := norm_le_one_of_vecNormSq_eq_one hψ j
                calc ‖M i j‖ * ‖ψ j‖ ≤ ‖M i j‖ * 1 := mul_le_mul_of_nonneg_left hj (norm_nonneg _)
                  _ = ‖M i j‖ := mul_one _
  linarith [neg_abs_le (rayleigh M ψ)]

lemma vecNormSq_nonneg {ι : Type*} [Fintype ι] (ψ : ι → ℂ) : 0 ≤ vecNormSq ψ := by
  unfold vecNormSq innerVec
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  exact sq_nonneg _

lemma vecNormSq_smul {ι : Type*} [Fintype ι] (c : ℂ) (ψ : ι → ℂ) :
    vecNormSq (c • ψ) = ‖c‖ ^ 2 * vecNormSq ψ := by
  unfold vecNormSq innerVec
  have h1 : (∑ i : ι, star ((c • ψ) i) * (c • ψ) i) =
      (star c * c) * ∑ i : ι, star (ψ i) * ψ i := by
    simp only [Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma cauchy_schwarz_innerVec_re {ι : Type*} [Fintype ι] (x y : ι → ℂ) :
    |(innerVec x y).re| ≤ Real.sqrt (vecNormSq x) * Real.sqrt (vecNormSq y) := by
  have hre_le : |(innerVec x y).re| ≤ ∑ i : ι, ‖x i‖ * ‖y i‖ := by
    calc |(innerVec x y).re|
        ≤ ‖innerVec x y‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ i : ι, ‖star (x i) * y i‖ := norm_sum_le _ _
      _ = ∑ i : ι, ‖x i‖ * ‖y i‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, norm_star]
  have hcs : (∑ i : ι, ‖x i‖ * ‖y i‖) ^ 2 ≤ (∑ i : ι, ‖x i‖ ^ 2) * (∑ i : ι, ‖y i‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖x i‖) (fun i => ‖y i‖)
  have hx : vecNormSq x = ∑ i : ι, ‖x i‖ ^ 2 := by
    unfold vecNormSq innerVec
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hy : vecNormSq y = ∑ i : ι, ‖y i‖ ^ 2 := by
    unfold vecNormSq innerVec
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [← hx, ← hy] at hcs
  have hsqrt : ∑ i : ι, ‖x i‖ * ‖y i‖ ≤ Real.sqrt (vecNormSq x) * Real.sqrt (vecNormSq y) := by
    rw [← Real.sqrt_mul (vecNormSq_nonneg x)]
    exact Real.le_sqrt_of_sq_le hcs
  exact hre_le.trans hsqrt

lemma opNorm_bddAbove {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (M : Matrix ι κ ℂ) :
    BddAbove { r : ℝ | ∃ ψ : κ → ℂ, vecNormSq ψ = 1 ∧ r = Real.sqrt (vecNormSq (M.mulVec ψ)) } := by
  refine ⟨∑ i : ι, ∑ j : κ, ‖M i j‖, ?_⟩
  rintro r ⟨ψ, hψ, rfl⟩
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _, ?_⟩
  have h_each : ∀ i : ι, ‖(M.mulVec ψ) i‖ ≤ ∑ j : κ, ‖M i j‖ := by
    intro i
    calc ‖∑ j : κ, M i j * ψ j‖
        ≤ ∑ j : κ, ‖M i j * ψ j‖ := norm_sum_le _ _
      _ ≤ ∑ j : κ, ‖M i j‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_vecNormSq_eq_one hψ j)
  have hv : vecNormSq (M.mulVec ψ) = ∑ i : ι, ‖(M.mulVec ψ) i‖ ^ 2 := by
    unfold vecNormSq innerVec
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hv]
  calc ∑ i : ι, ‖(M.mulVec ψ) i‖ ^ 2
      ≤ ∑ i : ι, (∑ j : κ, ‖M i j‖) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h_nn : 0 ≤ ∑ j : κ, ‖M i j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
        exact sq_le_sq' (by linarith [norm_nonneg ((M.mulVec ψ) i)]) (h_each i)
    _ ≤ (∑ i : ι, ∑ j : κ, ‖M i j‖) ^ 2 := by
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ =>
          Finset.sum_nonneg fun j _ => norm_nonneg _

lemma opNorm_mulVec_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℂ) (x : κ → ℂ) :
    Real.sqrt (vecNormSq (M.mulVec x)) ≤ opNorm M * Real.sqrt (vecNormSq x) := by
  by_cases hx : vecNormSq x = 0
  · have hx0 : x = 0 := by
      ext j
      have hterm : ‖x j‖ ^ 2 ≤ vecNormSq x := by
        unfold vecNormSq innerVec
        rw [Complex.re_sum]
        have heq : (∑ i : κ, (star (x i) * x i).re) = ∑ i : κ, ‖x i‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        rw [heq]
        exact Finset.single_le_sum (fun i _ => sq_nonneg ‖x i‖) (Finset.mem_univ j)
      rw [hx] at hterm
      have : ‖x j‖ = 0 := by nlinarith [norm_nonneg (x j)]
      exact norm_eq_zero.mp this
    subst hx0
    simp [vecNormSq, innerVec]
  · have hx_pos : 0 < vecNormSq x := lt_of_le_of_ne (vecNormSq_nonneg x) (Ne.symm hx)
    set s : ℝ := Real.sqrt (vecNormSq x)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hx_pos
    set u : κ → ℂ := ((s⁻¹ : ℝ) : ℂ) • x
    have hu_norm : vecNormSq u = 1 := by
      rw [vecNormSq_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
        inv_pow, Real.sq_sqrt (vecNormSq_nonneg x)]
      exact inv_mul_cancel₀ hx
    have hle : Real.sqrt (vecNormSq (M.mulVec u)) ≤ opNorm M := by
      unfold opNorm
      exact le_csSup (opNorm_bddAbove M) ⟨u, hu_norm, rfl⟩
    have hMu : vecNormSq (M.mulVec u) = (s⁻¹) ^ 2 * vecNormSq (M.mulVec x) := by
      have : M.mulVec u = ((s⁻¹ : ℝ) : ℂ) • M.mulVec x := by
        rw [Matrix.mulVec_smul]
      rw [this, vecNormSq_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
    rw [hMu, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hs_pos.le)] at hle
    calc Real.sqrt (vecNormSq (M.mulVec x))
        = (s⁻¹ * Real.sqrt (vecNormSq (M.mulVec x))) * s := by
          rw [mul_comm s⁻¹ _, mul_assoc, inv_mul_cancel₀ hs_pos.ne', mul_one]
      _ ≤ opNorm M * s := mul_le_mul_of_nonneg_right hle hs_pos.le

lemma rayleigh_abs_le_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (x : ι → ℂ) :
    |rayleigh M x| ≤ opNorm M * vecNormSq x := by
  unfold rayleigh
  calc |(innerVec x (M.mulVec x)).re|
      ≤ Real.sqrt (vecNormSq x) * Real.sqrt (vecNormSq (M.mulVec x)) :=
        cauchy_schwarz_innerVec_re x (M.mulVec x)
    _ ≤ Real.sqrt (vecNormSq x) * (opNorm M * Real.sqrt (vecNormSq x)) :=
        mul_le_mul_of_nonneg_left (opNorm_mulVec_le M x) (Real.sqrt_nonneg _)
    _ = opNorm M * (Real.sqrt (vecNormSq x) * Real.sqrt (vecNormSq x)) := by ring
    _ = opNorm M * vecNormSq x := by rw [Real.mul_self_sqrt (vecNormSq_nonneg x)]

/-- The ground-energy error from rounding or otherwise perturbing a finite Hamiltonian. -/
theorem emin_sub_abs_le_opNorm {D : ℕ} [NeZero D] (A B : Matrix (Fin D) (Fin D) ℂ) :
    |Emin A - Emin B| ≤ opNorm (A - B) := by
  let bound := opNorm (A - B)
  have hpoint (ψ : Fin D → ℂ) (hψ : vecNormSq ψ = 1) :
      |rayleigh A ψ - rayleigh B ψ| ≤ bound := by
    have h := rayleigh_abs_le_opNorm (A - B) ψ
    rw [hψ, mul_one] at h
    have hsub : rayleigh (A - B) ψ = rayleigh A ψ - rayleigh B ψ := by
      simp only [rayleigh, Matrix.sub_mulVec, innerVec, Pi.sub_apply, mul_sub,
        Finset.sum_sub_distrib, Complex.sub_re]
    rwa [hsub] at h
  have hinf (X Y : Matrix (Fin D) (Fin D) ℂ)
      (h : ∀ ψ, vecNormSq ψ = 1 → rayleigh X ψ - bound ≤ rayleigh Y ψ) :
      Emin X - bound ≤ Emin Y := by
    change Emin X - bound ≤ sInf _
    apply le_csInf
    · exact ⟨rayleigh Y (Pi.single 0 1), Pi.single 0 1, vecNormSq_single, rfl⟩
    · rintro _ ⟨ψ, hψ, rfl⟩
      have htest : Emin X ≤ rayleigh X ψ :=
        csInf_le (rayleigh_bddBelow X) ⟨ψ, hψ, rfl⟩
      linarith [h ψ hψ]
  have hl := hinf A B (fun ψ hψ => by linarith [(abs_le.mp (hpoint ψ hψ)).2])
  have hr := hinf B A (fun ψ hψ => by linarith [(abs_le.mp (hpoint ψ hψ)).1])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Easy variational upper bound half of KKR (proved from Rayleigh–Ritz):
`Emin (Δ • H_r + V) ≤ Emin (compress W V)` whenever `compress W H_r = 0`. -/
lemma kkr_upper_bound {D d : ℕ} [NeZero D] [NeZero d]
    (W : Isometry D d) (H_r V : Matrix (Fin D) (Fin D) ℂ)
    (hHr_ker : compress W H_r = 0) (Δ : ℝ) :
    Emin ((Δ : ℂ) • H_r + V) ≤ Emin (compress W V) := by
  unfold Emin
  apply csInf_le_csInf (rayleigh_bddBelow _)
  · refine ⟨rayleigh (compress W V) (Pi.single 0 1), Pi.single 0 1, vecNormSq_single, rfl⟩
  · rintro r ⟨φ, hφ, rfl⟩
    refine ⟨W.mat.mulVec φ, ?_, ?_⟩
    · unfold vecNormSq
      rw [innerVec_mulVec_conjTranspose, Matrix.mulVec_mulVec, W.is_iso, Matrix.one_mulVec]
      exact hφ
    · unfold rayleigh
      rw [innerVec_mulVec_conjTranspose]
      have hmul : (W.matᴴ * ((Δ : ℂ) • H_r + V) * W.mat) = compress W V := by
        calc W.matᴴ * ((Δ : ℂ) • H_r + V) * W.mat
            = (Δ : ℂ) • compress W H_r + compress W V := by
              unfold compress
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
                Matrix.mul_assoc]
          _ = compress W V := by rw [hHr_ker, smul_zero, zero_add]
      have hvec : (W.matᴴ).mulVec (((Δ : ℂ) • H_r + V).mulVec (W.mat.mulVec φ)) =
          (compress W V).mulVec φ := by
        rw [← hmul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      rw [hvec]

private theorem kkr_projection_of_cross {D d : ℕ} [NeZero D] [NeZero d]
    (W : Isometry D d)
    (H_r V : Matrix (Fin D) (Fin D) ℂ)
    (_hHr_herm : H_r.IsHermitian)
    (hV_herm : V.IsHermitian)
    (hHr_ker : compress W H_r = 0)
    (γ M Δ B : ℝ)
    (_hγ : 0 < γ)
    (_hM : 0 ≤ M)
    (hΔ : 0 < Δ)
    (hGap : matLe ((γ : ℂ) • W.perpProj) H_r)
    (hNorm : opNorm V ≤ M)
    (hCond : 2 * M < Δ * γ)
    (hCross : ∀ ψ, vecNormSq ψ = 1 →
      vecNormSq (W.proj.mulVec ψ) + vecNormSq (W.perpProj.mulVec ψ) = 1 →
      -(2 * B * Real.sqrt (vecNormSq (W.perpProj.mulVec ψ))) ≤
        2 * (innerVec (W.proj.mulVec ψ) (V.mulVec (W.perpProj.mulVec ψ))).re) :
    |Emin ((Δ : ℂ) • H_r + V) - Emin (compress W V)| ≤ B ^ 2 / (Δ * γ - 2 * M) := by
  have h_upper : Emin ((Δ : ℂ) • H_r + V) ≤ Emin (compress W V) :=
    kkr_upper_bound W H_r V hHr_ker Δ
  have hP_herm : W.proj.IsHermitian := by
    unfold Isometry.proj Matrix.IsHermitian
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have hQ_herm : W.perpProj.IsHermitian := by
    unfold Isometry.perpProj Matrix.IsHermitian
    rw [conjTranspose_sub, conjTranspose_one, hP_herm.eq]
  have hPP : W.proj * W.proj = W.proj := by
    unfold Isometry.proj
    calc W.mat * W.matᴴ * (W.mat * W.matᴴ)
        = W.mat * (W.matᴴ * W.mat) * W.matᴴ := by simp [Matrix.mul_assoc]
      _ = W.mat * W.matᴴ := by rw [W.is_iso, Matrix.mul_one]
  have hQQ : W.perpProj * W.perpProj = W.perpProj := by
    unfold Isometry.perpProj
    simp [Matrix.sub_mul, Matrix.mul_sub, hPP]
  have hPQ : W.proj * W.perpProj = 0 := by
    unfold Isometry.perpProj
    rw [Matrix.mul_sub, Matrix.mul_one, hPP, sub_self]
  have hEmin_le_M : Emin (compress W V) ≤ M := by
    have hle1 : Emin (compress W V) ≤ rayleigh (compress W V) (Pi.single 0 1) := by
      unfold Emin
      exact csInf_le (rayleigh_bddBelow _) ⟨Pi.single 0 1, vecNormSq_single, rfl⟩
    have hle2 : rayleigh (compress W V) (Pi.single 0 1) =
        rayleigh V (W.mat.mulVec (Pi.single 0 1)) := by
      unfold rayleigh compress
      rw [innerVec_mulVec_conjTranspose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hnormW : vecNormSq (W.mat.mulVec (Pi.single (0 : Fin d) (1 : ℂ))) = 1 := by
      unfold vecNormSq
      rw [innerVec_mulVec_conjTranspose, Matrix.mulVec_mulVec, W.is_iso, Matrix.one_mulVec]
      exact vecNormSq_single
    have hle3 := rayleigh_abs_le_opNorm V (W.mat.mulVec (Pi.single 0 1))
    rw [hnormW, mul_one] at hle3
    have hle4 : rayleigh V (W.mat.mulVec (Pi.single 0 1)) ≤ opNorm V := (abs_le.mp hle3).2
    linarith
  have h_lower : Emin (compress W V) - B ^ 2 / (Δ * γ - 2 * M) ≤ Emin ((Δ : ℂ) • H_r + V) := by
    unfold Emin
    apply le_csInf
    · refine ⟨rayleigh ((Δ : ℂ) • H_r + V) (Pi.single 0 1), Pi.single 0 1, vecNormSq_single, rfl⟩
    · rintro r ⟨ψ, hψ, rfl⟩
      set u : Fin D → ℂ := W.proj.mulVec ψ
      set v : Fin D → ℂ := W.perpProj.mulVec ψ
      have huv : u + v = ψ := by
        dsimp only [u, v]
        rw [← Matrix.add_mulVec]
        have : W.proj + W.perpProj = 1 := by unfold Isometry.perpProj; abel
        rw [this, Matrix.one_mulVec]
      have h_orth : innerVec u v = 0 := by
        dsimp only [u, v]
        rw [innerVec_mulVec_conjTranspose, hP_herm.eq, Matrix.mulVec_mulVec, hPQ, Matrix.zero_mulVec]
        simp [innerVec]
      have h_pyth : vecNormSq u + vecNormSq v = 1 := by
        rw [← hψ, ← huv]
        unfold vecNormSq
        rw [innerVec_add_left, innerVec_add_right, innerVec_add_right, h_orth,
          ← innerVec_conj_eq u v, h_orth, star_zero]
        simp
      have hHr_bound : Δ * γ * vecNormSq v ≤ (Δ : ℂ).re * rayleigh H_r ψ := by
        have hgap_ψ := hGap ψ
        have hQ_ray : rayleigh ((γ : ℂ) • W.perpProj) ψ = γ * vecNormSq v := by
          unfold rayleigh
          rw [Matrix.smul_mulVec, innerVec_smul_right, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          congr 1
          have hQv : vecNormSq v = (innerVec ψ (W.perpProj.mulVec ψ)).re := by
            unfold vecNormSq
            dsimp only [v]
            rw [innerVec_mulVec_conjTranspose, hQ_herm.eq, Matrix.mulVec_mulVec, hQQ]
          exact hQv.symm
        rw [hQ_ray] at hgap_ψ
        rw [Complex.ofReal_re, mul_assoc]
        exact mul_le_mul_of_nonneg_left hgap_ψ hΔ.le
      have h_split_ray : rayleigh ((Δ : ℂ) • H_r + V) ψ =
          Δ * rayleigh H_r ψ + rayleigh V ψ := by
        unfold rayleigh
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, innerVec_add_right, innerVec_smul_right,
          Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hV_split : rayleigh V ψ =
          rayleigh V u + 2 * (innerVec u (V.mulVec v)).re + rayleigh V v := by
        unfold rayleigh
        conv_lhs => rw [← huv]
        rw [Matrix.mulVec_add, innerVec_add_left, innerVec_add_right, innerVec_add_right]
        have hsym : (innerVec v (V.mulVec u)).re = (innerVec u (V.mulVec v)).re := by
          rw [← innerVec_conj_eq (V.mulVec u) v, innerVec_mulVec_conjTranspose, hV_herm.eq,
            Complex.star_def, Complex.conj_re]
        simp only [Complex.add_re]
        linarith
      have hu_bound : vecNormSq u * Emin (compress W V) ≤ rayleigh V u := by
        by_cases hu0 : vecNormSq u = 0
        · have hu_zero : u = 0 := by
            ext i
            have ht : ‖u i‖ ^ 2 ≤ vecNormSq u := by
              unfold vecNormSq innerVec
              rw [Complex.re_sum]
              have heq : (∑ j : Fin D, (star (u j) * u j).re) = ∑ j : Fin D, ‖u j‖ ^ 2 := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
              rw [heq]
              exact Finset.single_le_sum (fun j _ => sq_nonneg ‖u j‖) (Finset.mem_univ i)
            rw [hu0] at ht
            exact norm_eq_zero.mp (by nlinarith [norm_nonneg (u i)])
          rw [hu0, zero_mul, hu_zero]
          simp [rayleigh, innerVec]
        · have hu_pos : 0 < vecNormSq u := lt_of_le_of_ne (vecNormSq_nonneg u) (Ne.symm hu0)
          set α := Real.sqrt (vecNormSq u)
          have hα_pos : 0 < α := Real.sqrt_pos.mpr hu_pos
          set φ : Fin d → ℂ := ((α⁻¹ : ℝ) : ℂ) • (W.matᴴ.mulVec ψ)
          have hWφ : W.mat.mulVec φ = ((α⁻¹ : ℝ) : ℂ) • u := by
            dsimp only [φ, u, Isometry.proj]
            rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
          have hφ_norm : vecNormSq φ = 1 := by
            have h1 : vecNormSq (W.mat.mulVec φ) = vecNormSq φ := by
              unfold vecNormSq
              rw [innerVec_mulVec_conjTranspose, Matrix.mulVec_mulVec, W.is_iso, Matrix.one_mulVec]
            rw [← h1, hWφ, vecNormSq_smul, Complex.norm_real,
              Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le), inv_pow,
              Real.sq_sqrt (vecNormSq_nonneg u)]
            exact inv_mul_cancel₀ hu0
          have hE_le : Emin (compress W V) ≤ rayleigh (compress W V) φ := by
            unfold Emin
            exact csInf_le (rayleigh_bddBelow _) ⟨φ, hφ_norm, rfl⟩
          have h_ray_eq : rayleigh (compress W V) φ = (α⁻¹) ^ 2 * rayleigh V u := by
            unfold rayleigh compress
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← innerVec_mulVec_conjTranspose,
              ← Matrix.mulVec_mulVec, hWφ]
            have h_inner : innerVec (((α⁻¹ : ℝ) : ℂ) • u) (V.mulVec (((α⁻¹ : ℝ) : ℂ) • u)) =
                (((α⁻¹) ^ 2 : ℝ) : ℂ) * innerVec u (V.mulVec u) := by
              rw [Matrix.mulVec_smul, innerVec_smul_right]
              unfold innerVec
              simp only [Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
              push_cast
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
              ring
            rw [h_inner, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          rw [h_ray_eq, inv_pow, Real.sq_sqrt (vecNormSq_nonneg u)] at hE_le
          have := mul_le_mul_of_nonneg_left hE_le hu_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hu0, one_mul] at this
      have hVv_bound : -(M * vecNormSq v) ≤ rayleigh V v := by
        have h1 := (abs_le.mp (rayleigh_abs_le_opNorm V v)).1
        have h2 : opNorm V * vecNormSq v ≤ M * vecNormSq v :=
          mul_le_mul_of_nonneg_right hNorm (vecNormSq_nonneg v)
        linarith
      have h_cross_bound := hCross ψ hψ h_pyth
      change -(2 * B * Real.sqrt (vecNormSq v)) ≤ 2 * (innerVec u (V.mulVec v)).re at h_cross_bound
      set β := Real.sqrt (vecNormSq v)
      have hβ_sq : β ^ 2 = vecNormSq v := Real.sq_sqrt (vecNormSq_nonneg v)
      have h_quad : -(B ^ 2 / (Δ * γ - 2 * M)) ≤ (Δ * γ - 2 * M) * β ^ 2 - 2 * B * β := by
        have hden : 0 < Δ * γ - 2 * M := by linarith
        rw [neg_le_iff_add_nonneg]
        have h_nonneg : 0 ≤ ((Δ * γ - 2 * M) * β - B) ^ 2 := sq_nonneg _
        have h_id : ((Δ * γ - 2 * M) * β ^ 2 - 2 * B * β + B ^ 2 / (Δ * γ - 2 * M)) =
            ((Δ * γ - 2 * M) * β - B) ^ 2 / (Δ * γ - 2 * M) := by
          field_simp [hden.ne']
          ring
        rw [h_id]
        exact div_nonneg h_nonneg hden.le
      have hu_Emin : Emin (compress W V) - M * vecNormSq v ≤ vecNormSq u * Emin (compress W V) := by
        have h1 : vecNormSq u = 1 - vecNormSq v := by linarith
        rw [h1, sub_mul, one_mul]
        have h2 : vecNormSq v * Emin (compress W V) ≤ vecNormSq v * M :=
          mul_le_mul_of_nonneg_left hEmin_le_M (vecNormSq_nonneg v)
        linarith
      have h_quad_lin : -(B ^ 2 / (Δ * γ - 2 * M)) ≤ Δ * γ * vecNormSq v - 2 * M * vecNormSq v - 2 * B * β := by
        rw [← hβ_sq]
        have h_exp : (Δ * γ - 2 * M) * β ^ 2 - 2 * B * β = Δ * γ * β ^ 2 - 2 * M * β ^ 2 - 2 * B * β := by ring
        linarith [h_quad, h_exp]
      rw [h_split_ray, hV_split]
      have hΔ_re : (Δ : ℂ).re = Δ := Complex.ofReal_re Δ
      rw [hΔ_re] at hHr_bound
      change Emin (compress W V) - B ^ 2 / (Δ * γ - 2 * M) ≤
        Δ * rayleigh H_r ψ + (rayleigh V u + 2 * (innerVec u (V.mulVec v)).re + rayleigh V v)
      linarith [h_pyth, h_quad_lin]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The AI-12 projection error is controlled by the norm of the
off-diagonal block QVP, with the full perturbation norm used in the denominator. -/
theorem kkr_projection_offdiag {D d : ℕ} [NeZero D] [NeZero d]
    (W : Isometry D d) (H_r V : Matrix (Fin D) (Fin D) ℂ)
    (hHr : H_r.IsHermitian) (hV : V.IsHermitian) (hKer : compress W H_r = 0)
    (γ M Δ : ℝ) (hγ : 0 < γ) (hM : 0 ≤ M) (hΔ : 0 < Δ)
    (hGap : matLe ((γ : ℂ) • W.perpProj) H_r) (hNorm : opNorm V ≤ M)
    (hCond : 2 * M < Δ * γ) :
    |Emin ((Δ : ℂ) • H_r + V) - Emin (compress W V)| ≤
      opNorm (W.perpProj * V * W.proj) ^ 2 / (Δ * γ - 2 * M) := by
  let Q := W.perpProj
  let B := Q * V * W.proj
  refine kkr_projection_of_cross W H_r V hHr hV hKer γ M Δ (opNorm B)
    hγ hM hΔ hGap hNorm hCond ?_
  intro ψ hψ _
  let u := W.proj.mulVec ψ
  let v := Q.mulVec ψ
  change -(2 * opNorm B * Real.sqrt (vecNormSq v)) ≤ 2 * (innerVec u (V.mulVec v)).re
  have hQ : Q.IsHermitian := by
    simp [Q, Isometry.perpProj, Isometry.proj, Matrix.IsHermitian, conjTranspose_sub,
      conjTranspose_mul]
  have hCross : (innerVec u (V.mulVec v)).re = (innerVec v (B.mulVec ψ)).re := by
    rw [← innerVec_conj_eq (V.mulVec v) u, Complex.star_def, Complex.conj_re,
      innerVec_mulVec_conjTranspose V v u, hV.eq]
    have hQQ : Q * Q = Q := by
      have hPP : W.proj * W.proj = W.proj := by
        unfold Isometry.proj
        calc W.mat * W.matᴴ * (W.mat * W.matᴴ)
          _ = W.mat * (W.matᴴ * W.mat) * W.matᴴ := by simp [Matrix.mul_assoc]
          _ = W.mat * W.matᴴ := by rw [W.is_iso, Matrix.mul_one]
      simp [Q, Isometry.perpProj, Matrix.sub_mul, Matrix.mul_sub, hPP]
    have hBu : B.mulVec ψ = Q.mulVec (V.mulVec u) := by
      simp only [B, u, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    have hQv : Q.mulVec v = v := by rw [show v = Q.mulVec ψ from rfl, Matrix.mulVec_mulVec, hQQ]
    rw [hBu, innerVec_conjTranspose_mulVec Q v (V.mulVec u), hQ.eq, hQv]
  have hB := opNorm_mulVec_le B ψ
  rw [hψ, Real.sqrt_one, mul_one] at hB
  have hcs := (abs_le.mp (cauchy_schwarz_innerVec_re v (B.mulVec ψ))).1
  have hprod := mul_le_mul_of_nonneg_left hB (Real.sqrt_nonneg (vecNormSq v))
  rw [hCross]
  linarith

/-- **Tool 1: First-order subspace projection (KKR Lemma, Eq. `eq:projection`).**
Whenever `H_r ≥ γ • Q` (`Q = 1 - W Wᴴ`), `Wᴴ H_r W = 0`, `‖V‖ ≤ M`, and `Δ * γ > 2 * M`,
`|Emin (Δ • H_r + V) - Emin (Wᴴ V W)| ≤ M^2 / (Δ * γ - 2 * M)`. -/
theorem kkr_projection {D d : ℕ} [NeZero D] [NeZero d]
    (W : Isometry D d)
    (H_r V : Matrix (Fin D) (Fin D) ℂ)
    (_hHr_herm : H_r.IsHermitian)
    (hV_herm : V.IsHermitian)
    (hHr_ker : compress W H_r = 0)
    (γ M Δ : ℝ)
    (_hγ : 0 < γ)
    (_hM : 0 ≤ M)
    (hΔ : 0 < Δ)
    (hGap : matLe ((γ : ℂ) • W.perpProj) H_r)
    (hNorm : opNorm V ≤ M)
    (hCond : 2 * M < Δ * γ) :
    |Emin ((Δ : ℂ) • H_r + V) - Emin (compress W V)| ≤ M ^ 2 / (Δ * γ - 2 * M) := by
  refine kkr_projection_of_cross W H_r V _hHr_herm hV_herm hHr_ker γ M Δ M
    _hγ _hM hΔ hGap hNorm hCond ?_
  intro ψ _ hPyth
  let u := W.proj.mulVec ψ
  let v := W.perpProj.mulVec ψ
  change -(2 * M * Real.sqrt (vecNormSq v)) ≤ 2 * (innerVec u (V.mulVec v)).re
  have hcs := (abs_le.mp (cauchy_schwarz_innerVec_re u (V.mulVec v))).1
  have hMv : Real.sqrt (vecNormSq (V.mulVec v)) ≤ M * Real.sqrt (vecNormSq v) := by
    calc Real.sqrt (vecNormSq (V.mulVec v))
        ≤ opNorm V * Real.sqrt (vecNormSq v) := opNorm_mulVec_le V v
      _ ≤ M * Real.sqrt (vecNormSq v) := mul_le_mul_of_nonneg_right hNorm (Real.sqrt_nonneg _)
  have hu_le1 : Real.sqrt (vecNormSq u) ≤ 1 := by
    rw [Real.sqrt_le_one]
    linarith [hPyth, vecNormSq_nonneg v]
  have hprod : Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq (V.mulVec v)) ≤
      M * Real.sqrt (vecNormSq v) := by
    calc Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq (V.mulVec v))
        ≤ 1 * Real.sqrt (vecNormSq (V.mulVec v)) :=
          mul_le_mul_of_nonneg_right hu_le1 (Real.sqrt_nonneg _)
      _ = Real.sqrt (vecNormSq (V.mulVec v)) := one_mul _
      _ ≤ M * Real.sqrt (vecNormSq v) := hMv
  linarith

end KKR

section SchurFlattening

/-- Block `2 × 2` Hermitian matrix `H = [[A, B], [Bᴴ, C]]` on `Fin d ⊕ Fin k`. -/
def blockHerm {d k : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ)
    (B : Matrix (Fin d) (Fin k) ℂ)
    (C : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) ℂ :=
  Matrix.fromBlocks A B Bᴴ C

/-- **Tool 3: Exact ground-space flattening (Eq. `eq:schur`).**
If `C` is Hermitian and strictly positive definite (`C > 0`) and the Schur complement
`f = A - B * C⁻¹ * Bᴴ = 0`, then `H = [[A, B], [Bᴴ, C]]` is positive semidefinite
with exact kernel containing the columns of `T = [[1], [-C⁻¹ * Bᴴ]]`. -/
theorem schur_flattening {d k : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ)
    (B : Matrix (Fin d) (Fin k) ℂ)
    (C : Matrix (Fin k) (Fin k) ℂ)
    (hC_herm : C.IsHermitian)
    (hC_inv : IsUnit C.det)
    (hC_pos : ∀ φ : Fin k → ℂ, φ ≠ 0 → 0 < rayleigh C φ)
    (hSchur : A - B * C⁻¹ * Bᴴ = 0) :
    let H := blockHerm A B C
    let T : Matrix (Fin d ⊕ Fin k) (Fin d) ℂ :=
      Matrix.of (Sum.elim (fun i => (1 : Matrix (Fin d) (Fin d) ℂ) i) (fun j => (-C⁻¹ * Bᴴ) j))
    matLe 0 H ∧ (∀ x : Fin d → ℂ, H.mulVec (T.mulVec x) = 0) := by
  intro H T
  have hA : A = B * C⁻¹ * Bᴴ := sub_eq_zero.mp hSchur
  have hCCinv : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hC_inv
  have hCinvC : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C hC_inv
  have hCinv_herm : C⁻¹.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_nonsing_inv, hC_herm.eq]
  have hC_nonneg : ∀ φ : Fin k → ℂ, 0 ≤ rayleigh C φ := by
    intro φ
    by_cases hφ : φ = 0
    · subst hφ; simp [rayleigh, innerVec]
    · exact (hC_pos φ hφ).le
  refine ⟨?_, ?_⟩
  · intro ψ
    have h0 : rayleigh (0 : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) ℂ) ψ = 0 := by
      simp [rayleigh, innerVec]
    rw [h0]
    set u : Fin d → ℂ := fun i => ψ (Sum.inl i)
    set v : Fin k → ℂ := fun j => ψ (Sum.inr j)
    set w : Fin k → ℂ := v + (C⁻¹ * Bᴴ).mulVec u
    have h_inner_eq : innerVec ψ (H.mulVec ψ) = innerVec w (C.mulVec w) := by
      have h_split : ∀ (x y : Fin d ⊕ Fin k → ℂ),
          innerVec x y = innerVec (fun i => x (Sum.inl i)) (fun i => y (Sum.inl i)) +
                         innerVec (fun j => x (Sum.inr j)) (fun j => y (Sum.inr j)) := by
        intro x y
        unfold innerVec
        exact Fintype.sum_sum_type _
      rw [h_split]
      have h_inl : (fun i => (H.mulVec ψ) (Sum.inl i)) = A.mulVec u + B.mulVec v := by
        ext i
        simp [H, blockHerm, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, u, v]
      have h_inr : (fun j => (H.mulVec ψ) (Sum.inr j)) = Bᴴ.mulVec u + C.mulVec v := by
        ext j
        simp [H, blockHerm, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, u, v]
      rw [h_inl, h_inr, innerVec_add_right, innerVec_add_right]
      have h1 : innerVec u (A.mulVec u) = innerVec (Bᴴ.mulVec u) (C⁻¹.mulVec (Bᴴ.mulVec u)) := by
        rw [hA, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, innerVec_conjTranspose_mulVec,
          ← Matrix.mulVec_mulVec]
      have h2 : innerVec u (B.mulVec v) = innerVec (Bᴴ.mulVec u) v := by
        rw [innerVec_conjTranspose_mulVec]
      have h3 : innerVec (Bᴴ.mulVec u) (C⁻¹.mulVec (Bᴴ.mulVec u)) =
          innerVec ((C⁻¹ * Bᴴ).mulVec u) (C.mulVec ((C⁻¹ * Bᴴ).mulVec u)) := by
        symm
        have hCB : (C⁻¹ * Bᴴ).mulVec u = C⁻¹.mulVec (Bᴴ.mulVec u) := (Matrix.mulVec_mulVec _ _ _).symm
        conv_lhs => arg 1; rw [hCB]
        rw [innerVec_mulVec_conjTranspose, hCinv_herm.eq,
          Matrix.mulVec_mulVec, hCinvC, Matrix.one_mulVec, hCB]
      have h4 : innerVec (Bᴴ.mulVec u) v = innerVec ((C⁻¹ * Bᴴ).mulVec u) (C.mulVec v) := by
        symm
        have hCB : (C⁻¹ * Bᴴ).mulVec u = C⁻¹.mulVec (Bᴴ.mulVec u) := (Matrix.mulVec_mulVec _ _ _).symm
        conv_lhs => arg 1; rw [hCB]
        rw [innerVec_mulVec_conjTranspose, hCinv_herm.eq,
          Matrix.mulVec_mulVec, hCinvC, Matrix.one_mulVec]
      have h5 : innerVec v (Bᴴ.mulVec u) = innerVec v (C.mulVec ((C⁻¹ * Bᴴ).mulVec u)) := by
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hCCinv, Matrix.one_mul]
      rw [h1, h2, h3, h4, h5]
      have hw : innerVec w (C.mulVec w) =
          innerVec v (C.mulVec v) + innerVec v (C.mulVec ((C⁻¹ * Bᴴ).mulVec u)) +
          (innerVec ((C⁻¹ * Bᴴ).mulVec u) (C.mulVec v) +
           innerVec ((C⁻¹ * Bᴴ).mulVec u) (C.mulVec ((C⁻¹ * Bᴴ).mulVec u))) := by
        dsimp only [w]
        rw [innerVec_add_left, Matrix.mulVec_add, innerVec_add_right, innerVec_add_right]
      rw [hw]
      change innerVec ((C⁻¹ * Bᴴ).mulVec u) (C.mulVec ((C⁻¹ * Bᴴ).mulVec u)) +
             innerVec ((C⁻¹ * Bᴴ).mulVec u) (C.mulVec v) +
             (innerVec v (C.mulVec ((C⁻¹ * Bᴴ).mulVec u)) + innerVec v (C.mulVec v)) =
             innerVec v (C.mulVec v) + innerVec v (C.mulVec ((C⁻¹ * Bᴴ).mulVec u)) +
             (innerVec ((C⁻¹ * Bᴴ).mulVec u) (C.mulVec v) +
              innerVec ((C⁻¹ * Bᴴ).mulVec u) (C.mulVec ((C⁻¹ * Bᴴ).mulVec u)))
      ring
    change 0 ≤ (innerVec ψ (H.mulVec ψ)).re
    rw [h_inner_eq]
    exact hC_nonneg w
  · intro x
    have hTx : T.mulVec x = Sum.elim x ((-C⁻¹ * Bᴴ).mulVec x) := by
      ext p
      rcases p with i | j
      · have h_eq : (T.mulVec x) (Sum.inl i) = ((1 : Matrix (Fin d) (Fin d) ℂ).mulVec x) i := by
          dsimp only [T, Matrix.mulVec, dotProduct, Matrix.of_apply]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Sum.elim_inl]
        rw [h_eq, Matrix.one_mulVec]
        rfl
      · rfl
    rw [hTx]
    ext p
    rcases p with i | j
    · simp only [H, blockHerm, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Sum.elim_inl, Sum.elim_inr]
      change (A.mulVec x + B.mulVec ((-C⁻¹ * Bᴴ).mulVec x)) i = 0
      have hmat : A + B * (-C⁻¹ * Bᴴ) = 0 := by
        rw [hA, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, add_neg_cancel]
      have hvec : A.mulVec x + B.mulVec ((-C⁻¹ * Bᴴ).mulVec x) = 0 := by
        rw [Matrix.mulVec_mulVec, ← Matrix.add_mulVec, hmat, Matrix.zero_mulVec]
      exact congr_fun hvec i
    · simp only [H, blockHerm, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Sum.elim_inl, Sum.elim_inr]
      change (Bᴴ.mulVec x + C.mulVec ((-C⁻¹ * Bᴴ).mulVec x)) j = 0
      have hmat : Bᴴ + C * (-C⁻¹ * Bᴴ) = 0 := by
        rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, hCCinv, Matrix.one_mul, add_neg_cancel]
      have hvec : Bᴴ.mulVec x + C.mulVec ((-C⁻¹ * Bᴴ).mulVec x) = 0 := by
        rw [Matrix.mulVec_mulVec, ← Matrix.add_mulVec, hmat, Matrix.zero_mulVec]
      exact congr_fun hvec j

end SchurFlattening

end QMA1D

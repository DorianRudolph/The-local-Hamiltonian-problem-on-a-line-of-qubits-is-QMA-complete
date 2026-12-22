import QMA1D.CentralRecurrence

/-! A direct estimate for the gap of the central comparison operator. -/

namespace QMA1D

open Matrix
open scoped ComplexOrder

noncomputable section

private theorem vecNormSq_eq_sum {ι : Type*} [Fintype ι] (ψ : ι → ℂ) :
    vecNormSq ψ = ∑ r, Complex.normSq (ψ r) := by
  simp only [vecNormSq, innerVec, Complex.re_sum, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

private theorem centralComparison_rayleigh {D : ℕ} (f : ℕ → ℂ) (z : ℂ)
    (ψ : Fin (D + 1) → ℂ) :
    rayleigh (centralComparison D f z) ψ = vecNormSq ((centralRows D f z).mulVec ψ) := by
  unfold rayleigh centralComparison vecNormSq
  rw [← Matrix.mulVec_mulVec, innerVec_conjTranspose_mulVec, conjTranspose_conjTranspose]

theorem normSq_add_lower (a b : ℂ) :
    (3 / 4 : ℝ) * Complex.normSq a - 3 * Complex.normSq b ≤ Complex.normSq (a + b) := by
  have h := Complex.normSq_nonneg (a + 4 * b)
  norm_num [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im] at h ⊢
  linear_combination h / 4

private theorem centralRows_vacuum_bound {D : ℕ} (f : ℕ → ℂ) (z : ℂ) {g : ℝ}
    (hf : ∀ r < D, g ≤ Complex.normSq (f r)) (hz : Complex.normSq z ≤ g / 12)
    (ψ : Fin (D + 1) → ℂ) (hψ : ψ 0 = 0) :
    (g / 2) * vecNormSq ψ ≤ vecNormSq ((centralRows D f z).mulVec ψ) := by
  rw [vecNormSq_eq_sum, vecNormSq_eq_sum]
  have hsucc : (∑ r : Fin D, Complex.normSq (ψ r.succ)) =
      ∑ r : Fin (D + 1), Complex.normSq (ψ r) := by
    rw [Fin.sum_univ_succ, hψ, map_zero, zero_add]
  have hcast : (∑ r : Fin D, Complex.normSq (ψ r.castSucc)) ≤
      ∑ r : Fin (D + 1), Complex.normSq (ψ r) := by
    rw [Fin.sum_univ_castSucc (fun r : Fin (D + 1) => Complex.normSq (ψ r))]
    exact le_add_of_nonneg_right (Complex.normSq_nonneg _)
  have hrow (r : Fin D) :
      (3 * g / 4) * Complex.normSq (ψ r.succ) -
        (g / 4) * Complex.normSq (ψ r.castSucc) ≤
        Complex.normSq (((centralRows D f z).mulVec ψ) r) := by
    rw [centralRows_mulVec]
    have h := normSq_add_lower (f r * ψ r.succ) (z * ψ r.castSucc)
    simp only [Complex.normSq_mul] at h
    have h₁ := mul_le_mul_of_nonneg_right (hf r r.isLt) (Complex.normSq_nonneg (ψ r.succ))
    have h₂ := mul_le_mul_of_nonneg_right hz (Complex.normSq_nonneg (ψ r.castSucc))
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun r _ => hrow r)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hsucc] at hsum
  have hg : 0 ≤ g := by linarith [Complex.normSq_nonneg z]
  have hlast := mul_le_mul_of_nonneg_left hcast (div_nonneg hg (by norm_num : (0 : ℝ) ≤ 4))
  linarith

/-- The gap bound above the explicit recurrence state. The proof uses a
vacuum-free representative modulo the kernel and a rowwise quadratic estimate. -/
theorem centralComparison_gap {D : ℕ} (f : ℕ → ℂ) (z : ℂ) {g : ℝ}
    (hg : 0 < g) (hf : ∀ r < D, g ≤ Complex.normSq (f r))
    (hz : Complex.normSq z ≤ g / 12)
    (ψ : Fin (D + 1) → ℂ) (hψ : innerVec (centralState D f z) ψ = 0) :
    (g / 2) * vecNormSq ψ ≤ rayleigh (centralComparison D f z) ψ := by
  let φ := centralState D f z
  have hφ0 : φ 0 ≠ 0 := by
    have hpart := centralPartition_ge_one D f (Complex.normSq_nonneg z)
    simp only [φ, centralState, Fin.val_zero, centralAmplitude_zero]
    exact one_div_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne')
  let a := -(ψ 0 / φ 0)
  let w := ψ + a • φ
  have hw0 : w 0 = 0 := by
    simp [w, a, div_mul_cancel₀ _ hφ0]
  have hφrows : (centralRows D f z).mulVec φ = 0 := by
    have hker := centralState_in_kernel D f z
      (fun r hr hzero => by simpa [hzero, hg.not_ge] using hf r hr)
    unfold centralComparison at hker
    exact (Matrix.conjTranspose_mul_self_mulVec_eq_zero _ _).mp hker
  have hrows : (centralRows D f z).mulVec w = (centralRows D f z).mulVec ψ := by
    simp [w, Matrix.mulVec_add, Matrix.mulVec_smul, hφrows]
  have hOrthLeft : innerVec ψ (a • φ) = 0 := by
    rw [innerVec_smul_right, ← innerVec_conj_eq φ ψ, show innerVec φ ψ = 0 from hψ,
      star_zero, mul_zero]
  have hOrthRight : innerVec (a • φ) ψ = 0 := by
    rw [← innerVec_conj_eq ψ (a • φ), hOrthLeft, star_zero]
  have hwnorm : vecNormSq ψ ≤ vecNormSq w := by
    unfold w vecNormSq
    rw [innerVec_add_left, innerVec_add_right, innerVec_add_right, hOrthLeft, hOrthRight]
    simpa [vecNormSq] using vecNormSq_nonneg (a • φ)
  rw [centralComparison_rayleigh, ← hrows]
  exact (mul_le_mul_of_nonneg_left hwnorm (div_nonneg hg.le (by norm_num : (0 : ℝ) ≤ 2))).trans
    (centralRows_vacuum_bound f z hf hz w hw0)

/-- A single positive constant works for all sector drives of the AI-12 mediator. -/
theorem centralComparison_uniformGap (D : ℕ) (hD : 0 < D) :
    ∃ g > (0 : ℝ), ∀ (τ : ℝ) (z : ℂ), 0 ≤ τ → τ ≤ g / 70 →
      Complex.normSq z ≤ 25 * τ ^ 2 → ∀ ψ : Fin (D + 1) → ℂ,
      innerVec (centralState D (centralLadder D) z) ψ = 0 →
      (g / 2) * vecNormSq ψ ≤ rayleigh (centralComparison D (centralLadder D) z) ψ := by
  let : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  let sq : Fin D → ℝ := fun r => Complex.normSq (centralLadder D r)
  let S := Finset.univ.image sq
  have hS : S.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
  let g := min 1 (S.min' hS)
  have hg : 0 < g := by
    change 0 < min 1 (S.min' hS)
    rw [lt_min_iff]
    refine ⟨zero_lt_one, ?_⟩
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
    rw [← hr]
    exact Complex.normSq_pos.mpr (centralLadder_ne_zero r.isLt)
  have hcoeff : ∀ r < D, g ≤ Complex.normSq (centralLadder D r) := by
    intro r hr
    exact (min_le_right _ _).trans
      (Finset.min'_le S (sq ⟨r, hr⟩) (Finset.mem_image_of_mem sq (Finset.mem_univ _)))
  refine ⟨g, hg, fun τ z hτ hτBound hz ψ hψ => centralComparison_gap _ _ hg hcoeff ?_ ψ hψ⟩
  have hg1 : g ≤ 1 := min_le_left _ _
  have h1 := mul_nonneg hτ (sub_nonneg.mpr hτBound)
  have h2 := mul_nonneg hτ (sub_nonneg.mpr hg1)
  linarith


theorem centralComparison_4096_uniformGap :
    ∃ g > (0 : ℝ), ∀ (τ : ℝ) (z : ℂ), 0 ≤ τ → τ ≤ g / 70 →
      Complex.normSq z ≤ 25 * τ ^ 2 → ∀ ψ : Fin 4097 → ℂ,
      innerVec (centralState 4096 (centralLadder 4096) z) ψ = 0 →
      (g / 2) * vecNormSq ψ ≤ rayleigh (centralComparison 4096 (centralLadder 4096) z) ψ :=
  centralComparison_uniformGap 4096 (by decide)

end
end QMA1D

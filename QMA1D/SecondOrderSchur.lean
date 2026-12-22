import QMA1D.SitePenaltyBounds
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The exact Schur complement at the ground energy in AI-12, Tool 2. -/

namespace QMA1D

open Matrix
open scoped ComplexOrder

noncomputable section

/-- The finite-dimensional Rayleigh infimum is attained on the unit sphere. -/
theorem emin_attained {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H : Matrix ι ι ℂ) : ∃ v, vecNormSq v = 1 ∧ rayleigh H v = Emin H := by
  let sphere : Set (ι → ℂ) := {v | vecNormSq v = 1}
  have hNorm : Continuous (vecNormSq : (ι → ℂ) → ℝ) := by
    unfold vecNormSq innerVec
    fun_prop
  have hClosed : IsClosed sphere := isClosed_eq hNorm continuous_const
  have hSub : sphere ⊆ Metric.closedBall (0 : ι → ℂ) 1 := by
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hh : Complex.normSq (v i) ≤ vecNormSq v := by
      rw [vecNormSq_sum_normSq]
      exact Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (v j)) (Finset.mem_univ _)
    change vecNormSq v = 1 at hv
    rw [hv, ← Complex.sq_norm] at hh
    nlinarith [norm_nonneg (v i)]
  have hCompact := (isCompact_closedBall (0 : ι → ℂ) 1).of_isClosed_subset hClosed hSub
  let i : ι := Classical.choice inferInstance
  have hNonempty : sphere.Nonempty := by
    refine ⟨Pi.single i 1, ?_⟩
    change vecNormSq (Pi.single i 1) = 1
    rw [vecNormSq_sum_normSq, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  have hRayleigh : Continuous (rayleigh H) := by
    unfold rayleigh innerVec Matrix.mulVec dotProduct
    fun_prop
  obtain ⟨v, hv, hMin⟩ := hCompact.exists_isMinOn hNonempty hRayleigh.continuousOn
  refine ⟨v, hv, le_antisymm ?_ ?_⟩
  · apply le_csInf
    · exact ⟨rayleigh H v, v, hv, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact hMin hw
  · exact csInf_le (rayleigh_bddBelow H) ⟨v, hv, rfl⟩

private theorem secondOrder_rayleigh_scale {ι : Type*} [Fintype ι]
    (H : Matrix ι ι ℂ) (v : ι → ℂ) (a : ℝ) :
    rayleigh H ((a : ℂ) • v) = a^2 * rayleigh H v := by
  unfold rayleigh
  rw [Matrix.mulVec_smul, innerVec_smul_right]
  have h : innerVec ((a : ℂ) • v) (H.mulVec v) = (a : ℂ) * innerVec v (H.mulVec v) := by
    unfold innerVec
    simp only [Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, ← mul_assoc, ← Complex.ofReal_mul, ← pow_two]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- The Rayleigh bound at the ground energy also holds for unnormalized test vectors. -/
theorem emin_mul_vecNormSq_le_rayleigh {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (v : ι → ℂ) : Emin H * vecNormSq v ≤ rayleigh H v := by
  by_cases hv : vecNormSq v = 0
  · have he := vecNormSq_eq_zero hv
    rw [hv, mul_zero, he]
    simp [rayleigh, innerVec]
  · have hv' : 0 < vecNormSq v := lt_of_le_of_ne (vecNormSq_nonneg _) (Ne.symm hv)
    let a := (Real.sqrt (vecNormSq v))⁻¹
    let w := (a : ℂ) • v
    have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr hv')
    have ha2 : a^2 = (vecNormSq v)⁻¹ := by
      dsimp only [a]
      rw [inv_pow, Real.sq_sqrt hv'.le]
    have hw : vecNormSq w = 1 := by
      rw [vecNormSq_smul, Complex.norm_real, Real.norm_of_nonneg ha.le, ha2]
      exact inv_mul_cancel₀ hv
    have he : Emin H ≤ rayleigh H w := csInf_le (rayleigh_bddBelow H) ⟨w, hw, rfl⟩
    rw [secondOrder_rayleigh_scale H v a, ha2, mul_comm, ← div_eq_mul_inv] at he
    exact (le_div_iff₀ hv').mp he

private theorem secondOrder_rayleigh_shift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (z : ℝ) (v : ι → ℂ) :
    rayleigh (H - (z : ℂ) • 1) v = rayleigh H v - z * vecNormSq v := by
  rw [rayleigh_sub, rayleigh_real_smul]
  simp [rayleigh, vecNormSq]

theorem shift_posSemidef_iff_le_emin {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (z : ℝ) :
    (H - (z : ℂ) • 1).PosSemidef ↔ z ≤ Emin H := by
  constructor
  · intro hn
    obtain ⟨v, hv, he⟩ := emin_attained H
    have hh := Complex.nonneg_iff.mp (hn.dotProduct_mulVec_nonneg v)
    have hRe : 0 ≤ rayleigh (H - (z : ℂ) • 1) v := hh.1
    rwa [secondOrder_rayleigh_shift, hv, he, mul_one, sub_nonneg] at hRe
  · intro hz
    refine posSemidef_sub_of_matLe (Matrix.isHermitian_one.smul (Complex.conj_ofReal z)) hH ?_
    intro v
    rw [rayleigh_real_smul]
    rw [show rayleigh (1 : Matrix ι ι ℂ) v = vecNormSq v by simp [rayleigh, vecNormSq]]
    exact (mul_le_mul_of_nonneg_right hz (vecNormSq_nonneg _)).trans (emin_mul_vecNormSq_le_rayleigh H v)

theorem shift_posDef_of_lt_emin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {z : ℝ} (hz : z < Emin H) :
    (H - (z : ℂ) • 1).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hH.sub (Matrix.isHermitian_one.smul (Complex.conj_ofReal z))) ?_
  intro v hv
  have hp : 0 < vecNormSq v :=
    lt_of_le_of_ne (vecNormSq_nonneg _) (fun h => hv (vecNormSq_eq_zero h.symm))
  have hR : 0 < rayleigh (H - (z : ℂ) • 1) v := by
    rw [secondOrder_rayleigh_shift, sub_pos]
    exact (mul_lt_mul_of_pos_right hz hp).trans_le (emin_mul_vecNormSq_le_rayleigh H v)
  have hHer := hH.sub (Matrix.isHermitian_one.smul (Complex.conj_ofReal z))
  exact Complex.pos_iff.mpr ⟨hR, (Complex.conj_eq_iff_im.mp (hHer.star_dotProduct_mulVec_comm v v)).symm⟩

private theorem shift_emin_not_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H : Matrix ι ι ℂ) : ¬(H - (Emin H : ℂ) • 1).PosDef := by
  intro hp
  obtain ⟨v, hv, he⟩ := emin_attained H
  have hn : v ≠ 0 := by
    intro h0
    rw [h0] at hv
    simp [vecNormSq, innerVec] at hv
  have hR : 0 < rayleigh (H - (Emin H : ℂ) • 1) v :=
    (Complex.pos_iff.mp (hp.dotProduct_mulVec_pos hn)).1
  rw [secondOrder_rayleigh_shift, he, hv, mul_one, sub_self] at hR
  exact lt_irrefl _ hR

private theorem blockHerm_shift {d k : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) (B : Matrix (Fin d) (Fin k) ℂ)
    (C : Matrix (Fin k) (Fin k) ℂ) (z : ℝ) :
    blockHerm A B C - (z : ℂ) • 1 =
      blockHerm (A - (z : ℂ) • 1) B (C - (z : ℂ) • 1) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [blockHerm, Matrix.one_apply]

/-- At the ground energy, a positive complementary block can be eliminated exactly. -/
theorem emin_schur_at_ground {d k : ℕ} [NeZero d]
    (A : Matrix (Fin d) (Fin d) ℂ) (B : Matrix (Fin d) (Fin k) ℂ)
    (C : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsHermitian) (hC : C.IsHermitian)
    (hGap : (C - (Emin (blockHerm A B C) : ℂ) • 1).PosDef) :
    Emin (blockHerm A B C) =
      Emin (A - B * (C - (Emin (blockHerm A B C) : ℂ) • 1)⁻¹ * Bᴴ) := by
  let H := blockHerm A B C
  let z := Emin H
  let D := C - (z : ℂ) • 1
  let S := A - B * D⁻¹ * Bᴴ
  change z = Emin S
  have hD : D.PosDef := hGap
  letI : Invertible D := hD.isUnit.invertible
  have hH : H.IsHermitian := Matrix.IsHermitian.fromBlocks hA rfl hC
  have hP : (H - (z : ℂ) • 1).PosSemidef := (shift_posSemidef_iff_le_emin hH _).2 le_rfl
  have hBlocks : H - (z : ℂ) • 1 = blockHerm (A - (z : ℂ) • 1) B D :=
    blockHerm_shift A B C z
  have hShift : A - (z : ℂ) • 1 - B * D⁻¹ * Bᴴ = S - (z : ℂ) • 1 := by
    dsimp only [S]
    abel
  have hSP : (S - (z : ℂ) • 1).PosSemidef := by
    rw [← hShift]
    apply (Matrix.PosDef.fromBlocks₂₂ (A - (z : ℂ) • 1) B hD).1
    change (blockHerm (A - (z : ℂ) • 1) B D).PosSemidef
    rw [← hBlocks]
    exact hP
  have hHerm : S.IsHermitian := by
    apply hA.sub
    have hi : D⁻¹.IsHermitian := by
      change (D⁻¹)ᴴ = D⁻¹
      rw [Matrix.conjTranspose_nonsing_inv, hD.isHermitian.eq]
    change (B * D⁻¹ * Bᴴ)ᴴ = _
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hi.eq, Matrix.mul_assoc]
  refine le_antisymm ((shift_posSemidef_iff_le_emin hHerm z).1 hSP) ?_
  by_contra! h
  have hp := shift_posDef_of_lt_emin hHerm h
  have hDet : (H - (z : ℂ) • 1).det = D.det * (S - (z : ℂ) • 1).det := by
    rw [hBlocks, blockHerm, Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv, hShift]
  have hInv : IsUnit (H - (z : ℂ) • 1) := by
    rw [Matrix.isUnit_iff_isUnit_det, hDet]
    exact ((Matrix.isUnit_iff_isUnit_det D).1 hD.isUnit).mul ((Matrix.isUnit_iff_isUnit_det _).1 hp.isUnit)
  exact shift_emin_not_posDef H (hP.posDef_iff_isUnit.2 hInv)

end

end QMA1D

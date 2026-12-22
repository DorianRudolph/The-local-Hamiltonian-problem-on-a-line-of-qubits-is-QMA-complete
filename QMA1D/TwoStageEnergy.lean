import QMA1D.OperatorNorm
import QMA1D.SiteBoundary

/-! Variational energy bounds for the odd and even projections in Part I. -/

namespace QMA1D

open Matrix

theorem emin_mono_matLe {D : ℕ} [NeZero D] {A B : Matrix (Fin D) (Fin D) ℂ}
    (h : matLe A B) : Emin A ≤ Emin B := by
  change Emin A ≤ sInf _
  apply le_csInf
  · exact ⟨rayleigh B (Pi.single 0 1), Pi.single 0 1, vecNormSq_single, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact (csInf_le (rayleigh_bddBelow A) ⟨v, hv, rfl⟩).trans (h v)

theorem emin_le_compress {D d : ℕ} [NeZero D] [NeZero d] (W : Isometry D d)
    (H : Matrix (Fin D) (Fin D) ℂ) : Emin H ≤ Emin (compress W H) := by
  have hzero : compress W 0 = 0 := by simp [compress]
  simpa only [Complex.ofReal_zero, zero_smul, zero_add] using kkr_upper_bound W 0 H hzero 0

theorem opNorm_perpProj_le_one {D d : ℕ} [NeZero D] (W : Isometry D d) :
    opNorm W.perpProj ≤ 1 := by
  apply opNorm_le_of_unit_bound
  intro v hv
  have h := rayleigh_perpProj_le W v 0
  rw [rayleigh_perpProj_eq, Matrix.mulVec_zero, sub_zero, hv] at h
  exact Real.sqrt_le_one.mpr h

private theorem cross_norm_le_action_norm {D d : ℕ} [NeZero D] [NeZero d] (W : Isometry D d)
    (B : Matrix (Fin D) (Fin D) ℂ) :
    opNorm (W.perpProj * B * W.proj) ≤ opNorm (W.perpProj * (B * W.mat)) := by
  rw [← Matrix.mul_assoc]
  exact opNorm_mul_projection_le _ W

private theorem projected_action_norm_le {D d : ℕ} [NeZero D] [NeZero d]
    (W : Isometry D d) (A : Matrix (Fin D) (Fin d) ℂ) :
    opNorm (W.perpProj * A) ≤ opNorm A :=
  (operatorNorm_mul_le _ _).trans (mul_le_of_le_one_left (operatorNorm_nonneg _) (opNorm_perpProj_le_one W))

/-- Two applications of KKR, with the first off-diagonal estimate charged only to the bond term. -/
theorem two_site_projections_energy_bounds {D d k : ℕ} [NeZero D] [NeZero d] [NeZero k]
    (Wo : Isometry D d) (We : Isometry d k) (H Lo Le V : Matrix (Fin D) (Fin D) ℂ)
    (γ Δo Δe Mo Me bo be ε : ℝ)
    (hγ : 0 < γ) (hΔo : 0 < Δo) (hΔe : 0 < Δe)
    (hLo : Lo.IsHermitian) (hLe : Le.IsHermitian) (hV : V.IsHermitian)
    (hKerO : compress Wo Lo = 0) (hKerE : compress We (compress Wo Le) = 0)
    (hGapO : matLe ((γ : ℂ) • Wo.perpProj) Lo)
    (hGapE : matLe ((γ : ℂ) • We.perpProj) (compress Wo Le))
    (hNoCross : Wo.perpProj * (Le * Wo.mat) = 0)
    (hDom : matLe ((Δo : ℂ) • Lo + ((Δe : ℂ) • Le + V)) H)
    (hNormO : opNorm ((Δe : ℂ) • Le + V) ≤ Mo) (hNormE : opNorm (compress Wo V) ≤ Me)
    (hActionO : opNorm (V * Wo.mat) ≤ bo) (hActionE : opNorm (compress Wo V * We.mat) ≤ be)
    (hMarginO : 2 * Mo < Δo * γ) (hMarginE : 2 * Me < Δe * γ)
    (hTop : opNorm (compress We (compress Wo H) - compress We (compress Wo V)) ≤ ε) :
    let K := compress We (compress Wo V)
    Emin K - (bo ^ 2 / (Δo * γ - 2 * Mo) + be ^ 2 / (Δe * γ - 2 * Me)) ≤ Emin H ∧
      Emin H ≤ Emin K + ε := by
  let B := (Δe : ℂ) • Le + V
  let V' := compress Wo V
  have hB : B.IsHermitian := (hLe.smul (Complex.conj_ofReal Δe)).add hV
  have hComp : compress Wo B = (Δe : ℂ) • compress Wo Le + V' := by
    change matrixPullback Wo.mat ((Δe : ℂ) • Le + V) =
      (Δe : ℂ) • matrixPullback Wo.mat Le + matrixPullback Wo.mat V
    rw [map_add, map_smul]
  have hBAction : Wo.perpProj * (B * Wo.mat) = Wo.perpProj * (V * Wo.mat) := by
    simp only [B, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul, hNoCross,
      smul_zero, zero_add]
  have hCrossO : opNorm (Wo.perpProj * B * Wo.proj) ≤ bo := by
    refine (cross_norm_le_action_norm Wo B).trans ?_
    rw [hBAction]
    exact (projected_action_norm_le Wo _).trans hActionO
  have hCrossE : opNorm (We.perpProj * V' * We.proj) ≤ be :=
    (cross_norm_le_action_norm We V').trans ((projected_action_norm_le We _).trans hActionE)
  have ho := kkr_projection_offdiag Wo Lo B hLo hB hKerO γ Mo Δo hγ
    ((operatorNorm_nonneg _).trans hNormO) hΔo hGapO hNormO hMarginO
  have he := kkr_projection_offdiag We (compress Wo Le) V' (compress_hermitian Wo hLe)
    (compress_hermitian Wo hV) hKerE γ Me Δe hγ ((operatorNorm_nonneg _).trans hNormE)
    hΔe hGapE hNormE hMarginE
  have ho' := ho.trans (div_le_div_of_nonneg_right
    ((sq_le_sq₀ (operatorNorm_nonneg _) ((operatorNorm_nonneg _).trans hCrossO)).mpr hCrossO)
    (sub_nonneg.mpr hMarginO.le))
  have he' := he.trans (div_le_div_of_nonneg_right
    ((sq_le_sq₀ (operatorNorm_nonneg _) ((operatorNorm_nonneg _).trans hCrossE)).mpr hCrossE)
    (sub_nonneg.mpr hMarginE.le))
  rw [← hComp] at he'
  constructor
  · have hFull : Emin ((Δo : ℂ) • Lo + B) ≤ Emin H := emin_mono_matLe hDom
    linarith [(abs_le.mp ho').1, (abs_le.mp he').1]
  · have hFull := (emin_le_compress Wo H).trans (emin_le_compress We (compress Wo H))
    have hCost := (emin_sub_abs_le_opNorm (compress We (compress Wo H)) (compress We V')).trans hTop
    linarith [(abs_le.mp hCost).2]

end QMA1D

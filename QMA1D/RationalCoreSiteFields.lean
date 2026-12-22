import QMA1D.RationalFieldTrace

/-! Rational approximation for the input one-spin term in the canonical core frame. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def responseTargetRat : ℚ := 1/2^90

def referenceRationalPauli (a : PauliAxis) (A : Matrix (Fin 2) (Fin 2) GaussianRat) : ℚ :=
  (gaussianRatPauli a*A).trace.re/2

def referenceRationalSiteFields (p : ℕ) (K : Matrix (Fin 2) (Fin 2) GaussianRat) : PauliAxis → ℚ :=
  referenceRationalFieldSolve (responseRationalCoreBasis p) (fun a => responseTargetRat*referenceRationalPauli a K)

noncomputable section

theorem responseTargetRat_cast : (responseTargetRat : ℝ)=responseChartTargetScale := by
  simp only [responseTargetRat,responseChartTargetScale,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat]

theorem referenceRationalPauli_exact (a : PauliAxis) (A : Matrix (Fin 2) (Fin 2) GaussianRat) :
    (referenceRationalPauli a A : ℝ)=(corePauliCoordinate a (A.map gaussianRatComplex)).re := by
  simp only [referenceRationalPauli,corePauliCoordinate,Rat.cast_div,Rat.cast_ofNat,← gaussianRatComplex_re]
  have h (B : Matrix (Fin 2) (Fin 2) GaussianRat) :
      (B.map gaussianRatComplex).trace=gaussianRatComplex B.trace := by
    simp only [Matrix.trace,Matrix.diag,Matrix.map_apply,map_sum]
  rw [← h,Matrix.map_mul,gaussianRatPauli_exact]
  change (pauliMat a*A.map gaussianRatComplex).trace.re/2=
    ((pauliMat a*A.map gaussianRatComplex).trace/2).re
  rw [Complex.div_re]
  norm_num
  ring

private theorem coreFieldDet_bound (M : Matrix PauliAxis PauliAxis ℝ) {B : ℝ}
    (hB : 0≤B) (h : ∀ i j, |M i j|≤B) : |M.det|≤6*B^3 := by
  rw [← corePauliDeterminant_exact]
  have hT (i j k : PauliAxis) : |M .X i*M .Y j*M .Z k|≤B^3 := by
    simp only [abs_mul,pow_succ,pow_zero,one_mul]
    gcongr <;> exact h _ _
  unfold corePauliDeterminant
  exact ((abs_sub _ _).trans (add_le_add ((abs_add_le ..).trans (add_le_add
    ((abs_add_le ..).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add (hT ..) (hT ..))) (hT ..))) (hT ..))) (hT ..)))
    (hT ..))).trans_eq (by ring)

attribute [local irreducible] referenceCanonicalFieldMatrix responseRationalCoreBasis

theorem referenceRationalSiteFields_error :
    ∃ (C : ℝ) (p₀ : ℕ), 0<C ∧ ∀ (p : ℕ), p₀≤p →
      ∀ K : Matrix (Fin 2) (Fin 2) GaussianRat, ‖K.map gaussianRatComplex‖≤3 → ∀ a : PauliAxis,
        |(referenceRationalSiteFields p K a : ℝ)-referenceCanonicalFields
          ((responseChartTargetScale : ℂ) • K.map gaussianRatComplex) a|≤C/(2 : ℝ)^p := by
  let A := referenceCanonicalFieldMatrix
  let Z := ∑ b : PauliAxis, ∑ c : PauliAxis, |A b c|
  let M := 6+Z
  let B := |A.det|
  let D := 54*M^2
  let C := (2/B+2*(6*M^3)/B^2)*D
  have hB : 0<B := abs_pos.mpr (isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det A).mp referenceCanonicalFieldMatrix_isUnit))
  have hZ : 0≤Z := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM : 0<M := by dsimp only [M]; linarith
  have hD : 0<D := by dsimp only [D]; positivity
  have hC : 0<C := by dsimp only [C]; positivity
  obtain ⟨p₀,hp₀⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos hB) hD : 0<B/2/D)
    (by norm_num : (1/2 : ℝ)<1)
  refine ⟨C,p₀,hC,fun p hp K hK a => ?_⟩
  let T := K.map gaussianRatComplex
  let u (b : PauliAxis) := responseTargetRat*referenceRationalPauli b K
  let v (b : PauliAxis) := (corePauliCoordinate b ((responseChartTargetScale : ℂ) • T)).re
  let ε := 3*(1/(2 : ℝ)^p)
  have huv (b : PauliAxis) : (u b : ℝ)=v b := by
    simp only [u,v,Rat.cast_mul,referenceRationalPauli_exact,responseTargetRat_cast,map_smul,smul_eq_mul,
      Complex.re_ofReal_mul,T]
  have hv (b : PauliAxis) : |v b|≤M := by
    have hσ : 0≤responseChartTargetScale := by norm_num [responseChartTargetScale]
    have hσ₁ : responseChartTargetScale≤1 := by norm_num [responseChartTargetScale]
    refine (response_core_pauli_coordinate_bound _ _).trans ?_
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hσ]
    exact (mul_le_of_le_one_left (norm_nonneg _) hσ₁).trans (hK.trans (by dsimp only [M]; linarith))
  have hA (b c : PauliAxis) : |A b c|≤Z := by
    let R (i : PauliAxis) := ∑ j : PauliAxis, |A i j|
    exact (Finset.single_le_sum (f := fun j => |A b j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c)).trans
      (Finset.single_le_sum (f := R) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ b))
  have hA₁ (b c : PauliAxis) : |A b c|≤M := (hA b c).trans (by dsimp only [M]; linarith)
  have hA₂ (b c : PauliAxis) : |(referenceRationalFieldMatrix (responseRationalCoreBasis p) b c : ℝ)|≤M := by
    let x := (referenceRationalFieldMatrix (responseRationalCoreBasis p) b c : ℝ)
    have hE := referenceRationalFieldMatrix_error p b c
    have hE' : ε≤3 := (mul_le_mul_of_nonneg_left (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
      (by norm_num : (0 : ℝ)≤3)).trans_eq (mul_one _)
    have h := abs_add_le (x-A b c) (A b c)
    rw [sub_add_cancel] at h
    exact h.trans ((add_le_add (hE.trans hE') (hA b c)).trans (by dsimp only [M]; linarith))
  have hNear : 18*M^2*ε≤B/2 := by
    have hp' := (pow_le_pow_of_le_one (by norm_num : (0 : ℝ)≤1/2) (by norm_num) hp).trans hp₀.le
    calc
      _ = D*(1/2 : ℝ)^p := by dsimp only [D,ε]; rw [_root_.one_div_pow]; ring
      _ ≤ D*(B/2/D) := mul_le_mul_of_nonneg_left hp' hD.le
      _ = _ := by field_simp
  have hDet : |(A.updateCol a v).det|≤6*M^3 :=
    coreFieldDet_bound _ hM.le (by intro i j; by_cases h : j=a <;> simp [Matrix.updateCol,h,hv,hA₁])
  have h := referenceRationalFieldSolve_error p u v hM.le hA₁ hA₂ hv
    (fun b => by rw [huv]; exact hv b)
    (fun b => by rw [huv,sub_self,abs_zero]; dsimp only [ε]; positivity)
    (le_refl ε) hNear a
  refine h.trans ?_
  calc
    _ ≤ (2/B+2*(6*M^3)/B^2)*(18*M^2*ε) := by gcongr
    _ = _ := by dsimp only [C,D,ε]; ring

end
end QMA1D

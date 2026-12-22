import QMA1D.RationalCoreAxis

/-! Normalize a rational approximate rotation by a rational upper bound on its norm. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

def referenceCoreZRotationContractRat (b : Bool) (C p : ℕ) : Matrix (Fin 2) (Fin 2) GaussianRat :=
  gaussianRatScale (1/(1+(C : ℚ)/(2 : ℚ)^p)) 1 • referenceCoreZRotationRat b p

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem gaussianRationalMatrix_convergence_norm {U : ℕ → Matrix (Fin 2) (Fin 2) GaussianRat}
    {V : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : ∀ i j, GaussianRationalConvergence (fun p => U p i j) (V i j)) :
    ∃ (C p₀ : ℕ), ∀ p, p₀≤p → ‖(U p).map gaussianRatComplex-V‖≤(C : ℝ)/(2 : ℝ)^p := by
  have h (z : Fin 2 × Fin 2) : ∃ (C : ℝ) (p₀ : ℕ), 0<C ∧ ∀ p, p₀≤p →
      ‖((U p).map gaussianRatComplex-V) z.1 z.2‖≤C/(2 : ℝ)^p := by
    obtain ⟨⟨B,pB,hB,hb⟩,⟨D,pD,hD,hd⟩⟩ := hU z.1 z.2
    refine ⟨B+D,max pB pD,add_pos hB hD,fun p hp => ?_⟩
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Matrix.map_apply,Matrix.sub_apply,Complex.sub_re,Complex.sub_im,gaussianRatComplex_re,gaussianRatComplex_im]
    rw [add_div]
    exact add_le_add (hb p ((le_max_left _ _).trans hp)) (hd p ((le_max_right _ _).trans hp))
  choose C s hC hE using h
  let D := ∑ z : Fin 2 × Fin 2, C z
  let p₀ := (Finset.univ : Finset (Fin 2 × Fin 2)).sup s
  refine ⟨⌈4*D⌉₊,p₀,fun p hp => ?_⟩
  rw [← operatorNorm_eq_l2]
  have hD (i j : Fin 2) : ‖((U p).map gaussianRatComplex-V) i j‖≤D/(2 : ℝ)^p := by
    refine (hE (i,j) p ((Finset.le_sup (f := s) (Finset.mem_univ _)).trans hp)).trans ?_
    exact div_le_div_of_nonneg_right
      (Finset.single_le_sum (f := C) (fun k _ => (hC k).le) (Finset.mem_univ (i,j))) (by positivity)
  refine (operatorNorm_le_card_mul_entry_bound _ hD).trans ?_
  have h := Nat.le_ceil (4*D)
  simpa only [Fintype.card_fin,Nat.cast_ofNat,mul_div_assoc,show (2 : ℝ)*2=4 by norm_num] using
    div_le_div_of_nonneg_right h (by positivity : 0≤(2 : ℝ)^p)

theorem referenceCoreZRotationContractRat_error {b : Bool} (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : Uᴴ*U=1) (h : ∀ i j, GaussianRationalConvergence (fun p => referenceCoreZRotationRat b p i j) (U i j)) :
    ∃ C p₀ : ℕ, ∀ p, p₀≤p →
      let R := (referenceCoreZRotationContractRat b C p).map gaussianRatComplex
      ‖R‖≤1 ∧ ‖R-U‖≤2*(C : ℝ)/(2 : ℝ)^p := by
  obtain ⟨C,p₀,hE⟩ := gaussianRationalMatrix_convergence_norm h
  refine ⟨C,p₀,?_⟩
  intro p hp R
  let X := (referenceCoreZRotationRat b p).map gaussianRatComplex
  let E := (C : ℝ)/(2 : ℝ)^p
  let f := 1/(1+E)
  have hE₀ : 0≤E := by dsimp only [E]; positivity
  have hE₁ : 0<1+E := by linarith
  have hU₀ : ‖U‖≤1 := (operatorNorm_eq_l2 U).symm.trans_le (operatorNorm_isometry_le_one U hU)
  have hX : ‖X‖≤1+E := by
    have h := norm_add_le (X-U) U
    rw [sub_add_cancel] at h
    exact h.trans ((add_le_add (hE p hp) hU₀).trans_eq (add_comm _ _))
  have hR : R=(f : ℂ) • X := by
    simp only [R,referenceCoreZRotationContractRat,Matrix.map_smul' gaussianRatComplex _ _ (map_mul _),
      gaussianRatComplex_scale,map_one,mul_one,Rat.cast_div,Rat.cast_add,Rat.cast_natCast,Rat.cast_pow,Rat.cast_one,
      Rat.cast_ofNat,X,E,f,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_pow,
      Complex.ofReal_one,Complex.ofReal_ofNat]
  have hf : 0≤f := div_nonneg zero_le_one hE₁.le
  have hf₁ : f≤1 := div_le_one_of_le₀ (by linarith) hE₁.le
  refine ⟨?_,?_⟩
  · rw [hR,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hf]
    exact (mul_le_mul_of_nonneg_left hX hf).trans_eq (one_div_mul_cancel hE₁.ne')
  · rw [hR,show (f : ℂ) • X-U=(f : ℂ) • (X-U)+((f-1 : ℝ) : ℂ) • U by
      rw [Complex.ofReal_sub,Complex.ofReal_one,smul_sub,sub_smul,one_smul]; abel]
    refine (norm_add_le ..).trans ?_
    simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hf,
      abs_of_nonpos (sub_nonpos.mpr hf₁),neg_sub]
    have h₁ : f*‖X-U‖≤E := (mul_le_of_le_one_left (norm_nonneg _) hf₁).trans (hE p hp)
    have h₂ : (1-f)*‖U‖≤E := by
      refine (mul_le_of_le_one_right (sub_nonneg.mpr hf₁) hU₀).trans ?_
      change 1-1/(1+E)≤E
      rw [show 1-1/(1+E)=E/(1+E) by field_simp [hE₁.ne'] <;> ring]
      exact div_le_self hE₀ (by linarith)
    exact (add_le_add h₁ h₂).trans_eq (by unfold E; ring)

end
end QMA1D

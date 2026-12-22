import QMA1D.PartIIRationalRounding

/-! The scale and grid are computed by rational arithmetic on the input gap. -/

namespace QMA1D

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def partIIGridTolerance (c₀ δ : ℚ) (m : ℕ) : ℚ :=
  min (partIIEnergyScale c₀*δ^3/(48*(m+1 : ℚ)^6*(referenceChainLength m : ℚ))) (1/64)

def partIIOutputGrid (c₀ δ : ℚ) (m : ℕ) : ℕ := sufficientDyadicBits 0 (partIIGridTolerance c₀ δ m)

noncomputable section

theorem partIIProgramScale_cast (c₀ δ : ℚ) (m : ℕ) :
    (partIIProgramScale c₀ δ m : ℝ)=(c₀ : ℝ)*responseChartTargetScale*(δ : ℝ)/(m+1 : ℝ)^3 := by
  simp only [partIIProgramScale,responseChartTargetScale,Rat.cast_div,Rat.cast_add,Rat.cast_mul,
    Rat.cast_pow,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat]

theorem partIIOutputGrid_spec {c₀ δ : ℚ} (hC : 0<c₀) (hD : 0<δ) (m : ℕ) :
    let bits := partIIOutputGrid c₀ δ m
    let α := (partIIEnergyScale c₀ : ℝ)*(δ : ℝ)^2/(m+1 : ℝ)^6
    1/(2 : ℝ)^bits≤α*(δ : ℝ)/16 ∧
      3*(referenceChainLength m : ℝ)/(2 : ℝ)^bits≤α*(δ : ℝ)/16 ∧
      3/(2 : ℝ)^bits≤(2-Real.sqrt 3)/4 := by
  intro bits α
  have hN : 0<referenceChainLength m := by unfold referenceChainLength; omega
  have hNQ : 0<(referenceChainLength m : ℚ) := Nat.cast_pos.mpr hN
  have hNR : 1≤(referenceChainLength m : ℝ) := by exact_mod_cast hN
  have hα : 0<α := by
    have hC' : 0<((partIIEnergyScale c₀ : ℚ) : ℝ) := Rat.cast_pos.mpr (by unfold partIIEnergyScale; positivity)
    have hD' : 0<(δ : ℝ) := Rat.cast_pos.mpr hD
    dsimp only [α]
    positivity
  have hTol : 0<partIIGridTolerance c₀ δ m := by
    unfold partIIGridTolerance partIIEnergyScale
    positivity
  have hMeshQ : 1/(2 : ℚ)^bits≤partIIGridTolerance c₀ δ m := sufficientDyadicBits_mesh 0 hTol
  have hMesh : 1/(2 : ℝ)^bits≤(partIIGridTolerance c₀ δ m : ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr hMeshQ
  have h₁ : 1/(2 : ℝ)^bits≤α*(δ : ℝ)/(48*(referenceChainLength m : ℝ)) := by
    have h := hMesh.trans ((Rat.cast_le (K := ℝ)).mpr (min_le_left _ _ : partIIGridTolerance c₀ δ m≤_))
    simp only [Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_add,Rat.cast_natCast,Rat.cast_ofNat,
      Rat.cast_one] at h
    refine h.trans_eq ?_
    dsimp only [α]
    have hN' : (referenceChainLength m : ℝ)≠0 := by linarith
    have hm : (m : ℝ)+1≠0 := by positivity
    field_simp [hN',hm]
    <;> ring
  have h₂ : 1/(2 : ℝ)^bits≤1/64 := by
    have h := hMesh.trans ((Rat.cast_le (K := ℝ)).mpr (min_le_right _ _ : partIIGridTolerance c₀ δ m≤(1 : ℚ)/64))
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using h
  have hSQ : Real.sqrt 3≤(7/4 : ℝ) := (Real.sqrt_le_iff).mpr (by norm_num)
  have hδ : 0<(δ : ℝ) := Rat.cast_pos.mpr hD
  refine ⟨h₁.trans (div_le_div_of_nonneg_left (mul_nonneg hα.le hδ.le) (by norm_num) (by linarith)),?_ ,?_⟩
  · have H := mul_le_mul_of_nonneg_left h₁ (by positivity : 0≤3*(referenceChainLength m : ℝ))
    have hne : (referenceChainLength m : ℝ)≠0 := by linarith
    calc
      _ = 3*(referenceChainLength m : ℝ)*(1/(2 : ℝ)^bits) := by ring
      _ ≤ 3*(referenceChainLength m : ℝ)*(α*(δ : ℝ)/(48*(referenceChainLength m : ℝ))) := H
      _ = _ := by field_simp [hne]; ring
  · have h := mul_le_mul_of_nonneg_left h₂ (by norm_num : (0 : ℝ)≤3)
    linarith only [h,hSQ,show 3/(2 : ℝ)^bits=3*(1/(2 : ℝ)^bits) by ring]

theorem partII_roundRationalApproximations_explicit (M : ℝ) (hM : 0<M) :
    ∃ c₀ : ℚ, 0<c₀ ∧ ∀ {m : ℕ} {δ : ℚ}, 0<δ → δ≤1 →
      ∀ {K : Matrix (ReferenceLogicalState m) (ReferenceLogicalState m) ℂ}
        (P : PartIIFieldProgram M K) (fields : Fin (referenceChainLength m) → PauliAxis → ℚ) (shift : ℚ),
          let ε := (partIIProgramScale c₀ δ m : ℝ)
          let bits := partIIOutputGrid c₀ δ m
          let O := referenceOutputXYZ m (ε • P.drive+ε^2 • P.controls)
          (∀ q a, |(fields q a : ℝ)-O.field q a|≤1/(2*(2 : ℝ)^bits)) →
          |(shift : ℝ)-(ε^2*P.shift-referenceUnitShift m)|≤1/(2*(2 : ℝ)^bits) →
          PartIIOutputSpec (Emin K) ((partIIEnergyScale c₀ : ℝ)*(δ : ℝ)^2/(m+1 : ℝ)^6) (δ : ℝ)
            (partIIRationalRoundedXYZ m bits fields) (roundNearestDyadicRat bits shift) := by
  obtain ⟨c₀,hc₀,hNear⟩ := partII_uniform_near_output_of_field_program_scale M hM
  refine ⟨c₀,hc₀,?_⟩
  intro m δ hD hD₁ K P fields shift ε bits O hFields hShift
  obtain ⟨hScalar,hOp,hField⟩ := partIIOutputGrid_spec hc₀ hD m
  have hD' : 0<(δ : ℝ) := Rat.cast_pos.mpr hD
  have hD₁' : (δ : ℝ)≤1 := (Rat.cast_le (K := ℝ)).mpr hD₁
  have h := hNear (m := m) (δ := (δ : ℝ)) hD' hD₁' bits hScalar hOp hField (K := K)
  rw [← partIIProgramScale_cast c₀ δ m] at h
  let R := partIIRationalRoundedXYZ m bits fields
  have hClose (q : Fin (referenceChainLength m)) (a : PauliAxis) :
      |R.field q a-O.field q a|≤1/(2 : ℝ)^bits :=
    roundNearestDyadicRat_close bits (fields q a) (O.field q a) (hFields q a)
  refine h P R (roundNearestDyadicRat bits shift) rfl (fun _ _ => rfl)
    (roundNearestDyadicRat_mesh bits shift) ?_ ?_ ?_ ?_
  · intro q a
    obtain ⟨z,hz⟩ := roundNearestDyadicRat_mesh bits (fields q a)
    refine ⟨z,?_⟩
    change (roundNearestDyadicRat bits (fields q a) : ℝ)=_
    simp only [hz,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat]
  · exact (xyzFields_opNorm_error O R rfl rfl hClose).trans
      ((le_of_eq (by ring)).trans hOp)
  · rw [abs_sub_comm]
    exact (roundNearestDyadicRat_close bits shift _ hShift).trans hScalar
  · intro q
    exact (xyzFieldLength_le_of_error O R q (hClose q)).trans
      (add_le_add (le_refl _) ((le_of_eq (by ring)).trans hField))

end
end QMA1D

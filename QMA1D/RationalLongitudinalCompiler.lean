import QMA1D.RationalLongitudinalProgram
import QMA1D.RationalPartIICompiler

/-! Compute the fixed background and round its longitudinal updates on one common mesh. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def partIIComputedLongitudinalCoefficients {m : ℕ} (c₀ δ : ℚ) (C p₀ : ℕ)
    (J : Fin m → Fin 9 → ℚ) (K : Fin (m+1) → Matrix (Fin 2) (Fin 2) GaussianRat)
    (u : Fin (m+1) → ℚ) : ReferenceRationalFields m × ℚ :=
  let p := partIIComputationBits c₀ δ m C p₀
  let ε := partIIProgramScale c₀ δ m
  let Q := referenceRationalProgram_addLongitudinal p (referenceRationalProgram p J K) u
  (referenceOutputFieldsRat m ε Q.drive Q.controls,ε^2*Q.shift-referenceUnitShiftRat m p)

theorem partIIComputedLongitudinalCoefficients_support {m : ℕ} (c₀ δ : ℚ) (C p₀ : ℕ)
    (J : Fin m → Fin 9 → ℚ) (K : Fin (m+1) → Matrix (Fin 2) (Fin 2) GaussianRat)
    (u v : Fin (m+1) → ℚ) (q : Fin (referenceChainLength m)) (a : PauliAxis)
    (h : ∀ i, q≠referenceLongitudinalSite i ∨ a≠.Z) :
    (partIIComputedLongitudinalCoefficients c₀ δ C p₀ J K u).1 q a=
      (partIIComputedLongitudinalCoefficients c₀ δ C p₀ J K v).1 q a := by
  simp only [partIIComputedLongitudinalCoefficients,referenceRationalProgram_addLongitudinal,
    referenceOutputFieldsRat,Pi.add_apply,referenceLongitudinalCoefficientsRat_support _ q a h,add_zero]

noncomputable section

private theorem scalar_sum_error (a b : ℚ) (x y : ℝ) {ε η : ℝ}
    (h₁ : |(a : ℝ)-x|≤ε) (h₂ : |(b : ℝ)-y|≤η) : |((a+b : ℚ) : ℝ)-(x+y)|≤ε+η := by
  rw [Rat.cast_add,show (a : ℝ)+(b : ℝ)-(x+y)=((a : ℝ)-x)+((b : ℝ)-y) by ring]
  exact (abs_add_le ..).trans (add_le_add h₁ h₂)

attribute [local irreducible] referenceRationalProgram referenceCanonicalLogicalChange
  referenceCanonicalBasisChange

theorem partIIComputedLongitudinalCoefficients_output :
    ∃ (c₀ : ℚ) (C p₀ : ℕ) (b : Bool) (U : Matrix (Fin 2) (Fin 2) ℂ), 0<c₀ ∧ Uᴴ*U=1 ∧
      (∀ i j, GaussianRationalConvergence (fun p => referenceCoreZRotationRat b p i j) (U i j)) ∧
      ∀ {m : ℕ} {δ : ℚ}, 0<δ → δ≤1 →
        ∀ (J : Fin m → Fin 9 → ℚ) (K : Fin (m+1) → Matrix (Fin 2) (Fin 2) GaussianRat),
          (∀ e, ‖fun a => (J e a : ℝ)‖≤1) →
          (∀ i, ((K i).map gaussianRatComplex).IsHermitian ∧ ‖(K i).map gaussianRatComplex‖≤3) →
          ∀ u : Fin (m+1) → ℚ, (∀ i, |u i|≤1) →
            let T := referenceLogicalHamiltonian (fun e a => (J e a : ℝ)) (fun i => (K i).map gaussianRatComplex)
            let bits := partIIOutputGrid c₀ δ m
            let Q := partIIComputedLongitudinalCoefficients c₀ δ C p₀ J K u
            PartIIOutputSpec (Emin (T+referenceLogicalLongitudinal U (fun i => (u i : ℝ))))
              ((partIIEnergyScale c₀ : ℝ)*(δ : ℝ)^2/(m+1 : ℝ)^6) (δ : ℝ)
              (partIIRationalRoundedXYZ m bits Q.1) (roundNearestDyadicRat bits Q.2) := by
  obtain ⟨b,U,μ,κ,hκ,hU,hAxis,hUR,hμ,hκR⟩ := referenceCoreZRat_converges
  obtain ⟨A,pA,hA,hP⟩ := referenceRationalProgram_error
  obtain ⟨B,D,hB,hD,pB,hL⟩ := referenceRationalProgram_addLongitudinal_error hκ.ne' hμ hκR
  let M := referenceCanonicalProgramBound+responseChartTargetScale/|κ|
  have hM : 0<M := add_pos_of_pos_of_nonneg referenceCanonicalProgramBound_pos
    (div_nonneg (by norm_num [responseChartTargetScale]) (abs_nonneg _))
  obtain ⟨c₀,hc₀,hOut⟩ := partII_roundRationalApproximations_explicit M hM
  let p₀ := max pA pB
  let C := ⌈A+B+D⌉₊
  have hC : A+B+D≤(C : ℝ) := Nat.le_ceil _
  refine ⟨c₀,C,p₀,b,U,hc₀,hU,hUR,?_⟩
  intro m δ hd hd' J K hJ hK u hu T bits Q
  let p := partIIComputationBits c₀ δ m C p₀
  let W := referenceCanonicalLogicalChange m
  let V := referenceCanonicalBasisChange*U
  let S := referenceRationalProgram p J K
  let R := referenceRationalProgram_addLongitudinal p S u
  let v : Fin (m+1) → ℝ := fun i => (u i : ℝ)
  have hv (i : Fin (m+1)) : |v i|≤1 := by
    change |(u i : ℝ)|≤1
    exact_mod_cast hu i
  have hp : p₀≤p := sufficientDyadicBits_ge _ _
  obtain ⟨P,hDrive,hControls,hShift⟩ := hP p ((le_max_left _ _).trans hp) J K hJ hK
  obtain ⟨hLC,hLS⟩ := hL p ((le_max_right _ _).trans hp) u hu
  let P' := partIIFieldProgram_add_longitudinal referenceCanonicalProgramBound_pos.le P V μ κ hκ.ne'
    (referenceCoreZ_calibrated_axis U μ κ hκ.ne' hAxis) v hv
  have hDrive' (q a) : |(R.drive q a : ℝ)-P'.drive q a|≤(C : ℝ)*(m+1 : ℝ)/(2 : ℝ)^p := by
    change |(S.drive q a : ℝ)-P.drive q a|≤_
    exact (hDrive q a).trans (by gcongr; linarith only [hC,hB,hD])
  have hControls' (q a) : |(R.controls q a : ℝ)-P'.controls q a|≤(C : ℝ)*(m+1 : ℝ)/(2 : ℝ)^p := by
    change |((S.controls q a+referenceLongitudinalCoefficientsRat (fun i => referenceLongitudinalStrengthRat p*u i) q a : ℚ) : ℝ)-
      (P.controls q a+referenceLongitudinalCoefficients (fun i => responseChartTargetScale*v i/κ) q a)|≤_
    refine (scalar_sum_error _ _ _ _ (hControls q a) (hLC q a)).trans ?_
    rw [← add_div,← add_mul]
    gcongr
    linarith only [hC,hD]
  have hShift' : |(R.shift : ℝ)-P'.shift|≤(C : ℝ)*(m+1 : ℝ)/(2 : ℝ)^p := by
    change |((S.shift+(∑ i,referenceLongitudinalShiftRat p*u i) : ℚ) : ℝ)-
      (P.shift+(∑ i,responseChartTargetScale*v i*μ/κ))|≤_
    refine (scalar_sum_error _ _ _ _ hShift hLS).trans ?_
    rw [← add_div,← add_mul]
    gcongr
    linarith only [hC,hB]
  obtain ⟨hF,hS⟩ := partIIComputedProgram_rounding_error c₀ δ C p₀ R P' hDrive' hControls' hShift'
  rw [← referenceCanonicalBackground_longitudinal_energy T U v]
  exact hOut hd hd' P' Q.1 Q.2 hF hS

end
end QMA1D

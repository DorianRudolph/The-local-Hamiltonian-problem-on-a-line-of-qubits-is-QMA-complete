import QMA1D.RationalFieldProgram
import QMA1D.RationalCoreAxis
import QMA1D.PartIILongitudinalProgram

/-! A rational longitudinal update alters only the first Z coefficient of each core and the shift. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def referenceLongitudinalStrengthRat (p : ℕ) : ℚ := responseTargetRat/referenceCoreZSplittingRat p

def referenceLongitudinalShiftRat (p : ℕ) : ℚ := referenceLongitudinalStrengthRat p*referenceCoreZScalarRat p

def referenceLongitudinalCoefficientsRat {m : ℕ} (u : Fin (m+1) → ℚ) : ReferenceRationalFields m :=
  fun q a => ∑ i, if q=referenceLongitudinalSite i ∧ a=.Z then u i else 0

def referenceRationalProgram_addLongitudinal {m : ℕ} (p : ℕ) (Q : ReferenceRationalProgram m)
    (u : Fin (m+1) → ℚ) : ReferenceRationalProgram m :=
  ⟨Q.drive,Q.controls+referenceLongitudinalCoefficientsRat (fun i => referenceLongitudinalStrengthRat p*u i),
    Q.shift+∑ i, referenceLongitudinalShiftRat p*u i⟩

theorem referenceLongitudinalCoefficientsRat_support {m : ℕ} (u : Fin (m+1) → ℚ)
    (q : Fin (referenceChainLength m)) (a : PauliAxis)
    (h : ∀ i, q≠referenceLongitudinalSite i ∨ a≠.Z) : referenceLongitudinalCoefficientsRat u q a=0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases h i with hi|hi <;> simp [hi]

noncomputable section

private theorem referenceLongitudinalCoefficientsRat_exact {m : ℕ} (u : Fin (m+1) → ℚ)
    (q : Fin (referenceChainLength m)) (a : PauliAxis) :
    (referenceLongitudinalCoefficientsRat u q a : ℝ)=referenceLongitudinalCoefficients (fun i => (u i : ℝ)) q a := by
  simp only [referenceLongitudinalCoefficientsRat,Rat.cast_sum,referenceLongitudinalCoefficients,Finset.sum_apply,
    fieldCoefficientAt]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : q=referenceLongitudinalSite i ∧ a=.Z <;> simp [h]

private theorem finiteRealSum_error {ι : Type*} [Fintype ι] (f g : ι → ℝ) (ε : ℝ)
    (h : ∀ i, |f i-g i|≤ε) : |(∑ i, f i)-(∑ i, g i)|≤(Fintype.card ι : ℝ)*ε := by
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => h i)).trans_eq (by simp [nsmul_eq_mul]))

private theorem referenceLongitudinalCoefficients_error {m : ℕ} (u v : Fin (m+1) → ℝ) {ε : ℝ}
    (hε : 0≤ε) (h : ∀ i, |u i-v i|≤ε) (q : Fin (referenceChainLength m)) (a : PauliAxis) :
    |referenceLongitudinalCoefficients u q a-referenceLongitudinalCoefficients v q a|≤(m+1 : ℝ)*ε := by
  simp only [referenceLongitudinalCoefficients,Finset.sum_apply,fieldCoefficientAt]
  refine (finiteRealSum_error (ι := Fin (m+1)) _ _ ε (fun i => ?_)).trans_eq ?_
  · by_cases hi : q=referenceLongitudinalSite i ∧ a=.Z
    · simpa only [if_pos hi] using h i
    · simpa only [if_neg hi,sub_self,abs_zero] using hε
  · simp only [Fintype.card_fin,Nat.cast_succ]

theorem referenceLongitudinalRat_converges {μ κ : ℝ} (hκ : κ≠0)
    (hμ : RationalConvergence referenceCoreZScalarRat μ) (hr : RationalConvergence referenceCoreZSplittingRat κ) :
    RationalConvergence referenceLongitudinalStrengthRat (responseChartTargetScale/κ) ∧
    RationalConvergence referenceLongitudinalShiftRat (responseChartTargetScale/κ*μ) := by
  have hs : RationalConvergence (fun _ => responseTargetRat) responseChartTargetScale := by
    rw [← responseTargetRat_cast]
    exact RationalConvergence.constant _
  have he : RationalConvergence referenceLongitudinalStrengthRat (responseChartTargetScale/κ) := by
    unfold referenceLongitudinalStrengthRat
    simpa only [div_eq_mul_inv] using hs.mul (hr.inv hκ)
  exact ⟨he,he.mul hμ⟩

theorem referenceRationalProgram_addLongitudinal_error {μ κ : ℝ} (hκ : κ≠0)
    (hμ : RationalConvergence referenceCoreZScalarRat μ) (hr : RationalConvergence referenceCoreZSplittingRat κ) :
    ∃ B R : ℝ, 0<B ∧ 0<R ∧ ∃ p₀ : ℕ, ∀ {m : ℕ} (p : ℕ), p₀≤p →
      ∀ (u : Fin (m+1) → ℚ), (∀ i, |u i|≤1) →
        (∀ q a, |(referenceLongitudinalCoefficientsRat (fun i => referenceLongitudinalStrengthRat p*u i) q a : ℝ)-
          referenceLongitudinalCoefficients (fun i => responseChartTargetScale*(u i : ℝ)/κ) q a|≤B*(m+1 : ℝ)/(2 : ℝ)^p) ∧
        |(((∑ i, referenceLongitudinalShiftRat p*u i) : ℚ) : ℝ)-
          (∑ i, responseChartTargetScale*(u i : ℝ)*μ/κ)|≤R*(m+1 : ℝ)/(2 : ℝ)^p := by
  obtain ⟨⟨B,pB,hB,hb⟩,⟨R,pR,hR,hr'⟩⟩ := referenceLongitudinalRat_converges hκ hμ hr
  refine ⟨B,R,hB,hR,max pB pR,?_⟩
  intro m p hp u hu
  have hU (i : Fin (m+1)) : |(u i : ℝ)|≤1 := by exact_mod_cast hu i
  have hMul {a b C : ℝ} (hC : 0≤C) (h : |a-b|≤C) (i : Fin (m+1)) :
      |a*(u i : ℝ)-b*(u i : ℝ)|≤C := by
    rw [← sub_mul,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hU i) |>.trans h
  have hb' := hb p ((le_max_left _ _).trans hp)
  have hs' := hr' p ((le_max_right _ _).trans hp)
  have hB' (i : Fin (m+1)) : |((referenceLongitudinalStrengthRat p*u i : ℚ) : ℝ)-
      responseChartTargetScale*(u i : ℝ)/κ|≤B/(2 : ℝ)^p := by
    rw [Rat.cast_mul,show responseChartTargetScale*(u i : ℝ)/κ=(responseChartTargetScale/κ)*(u i : ℝ) by ring]
    exact hMul (by positivity) hb' i
  have hR' (i : Fin (m+1)) : |((referenceLongitudinalShiftRat p*u i : ℚ) : ℝ)-
      responseChartTargetScale*(u i : ℝ)*μ/κ|≤R/(2 : ℝ)^p := by
    rw [Rat.cast_mul,show responseChartTargetScale*(u i : ℝ)*μ/κ=(responseChartTargetScale/κ*μ)*(u i : ℝ) by ring]
    exact hMul (by positivity) hs' i
  refine ⟨fun q a => ?_,?_⟩
  · rw [referenceLongitudinalCoefficientsRat_exact]
    exact (referenceLongitudinalCoefficients_error _ _ (by positivity) hB' q a).trans_eq (by ring)
  · simp only [Rat.cast_sum]
    refine (finiteRealSum_error _ _ _ hR').trans_eq ?_
    rw [Fintype.card_fin,Nat.cast_succ]
    ring

attribute [local irreducible] referenceCanonicalBasisChange

set_option maxHeartbeats 2600000 in
theorem referenceCanonicalLogicalChange_longitudinal {m : ℕ} (U : Matrix (Fin 2) (Fin 2) ℂ)
    (u : Fin (m+1) → ℝ) :
    matrixPullback (referenceCanonicalLogicalChange m)
      (referenceLogicalLongitudinal (m := m) (referenceCanonicalBasisChange*U) u)=referenceLogicalLongitudinal U u := by
  have hBlock (b : ReferenceBlock m) : (referenceCanonicalLogicalBlock b)ᴴ*referenceCanonicalLogicalBlock b=1 := by
    cases b
    · exact referenceCanonicalBasisChange_isometry
    · simp [referenceCanonicalLogicalBlock]
  unfold referenceLogicalLongitudinal
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  apply congrArg ((u i : ℂ) • ·)
  unfold referenceCanonicalLogicalChange referenceLogicalFieldLift
  rw [matrixPullback_liftSite _ hBlock]
  apply congrArg (liftSite (ι := ReferenceLogicalBlock (m := m)) (Sum.inl i))
  let V := referenceCanonicalBasisChange
  change matrixPullback V (rotatedLogicalPauli (V*U) .Z)=rotatedLogicalPauli U .Z
  rw [matrixPullback_eq_mul,rotatedLogicalPauli,rotatedLogicalPauli,Matrix.conjTranspose_mul]
  simp only [pauliMat]
  calc
    _ = (Vᴴ*V)*(U*pauliZ*Uᴴ)*(Vᴴ*V) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [show Vᴴ*V=1 from referenceCanonicalBasisChange_isometry,Matrix.one_mul,Matrix.mul_one]

private theorem emin_add_pullback_adjoint {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (V K A : Matrix ι ι ℂ) (hV : Vᴴ*V=1) :
    Emin (matrixPullback Vᴴ K+A)=Emin (K+matrixPullback V A) := by
  have hK : matrixPullback V (matrixPullback Vᴴ K)=K := by
    rw [matrixPullback_comp,hV,matrixPullback_eq_mul,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  calc
    _ = Emin (matrixPullback V (matrixPullback Vᴴ K+A)) := (emin_unitary_pullback_fintype V _ hV).symm
    _ = _ := by rw [map_add,hK]

theorem referenceCanonicalBackground_longitudinal_energy {m : ℕ} (K : ReferenceLogicalMatrix m)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin (m+1) → ℝ) :
    Emin (matrixPullback (referenceCanonicalLogicalChange m)ᴴ K+
      referenceLogicalLongitudinal (referenceCanonicalBasisChange*U) u)=
    Emin (K+referenceLogicalLongitudinal U u) := by
  haveI : Nonempty (ReferenceLogicalState m) := ⟨fun b => by
    cases b
    · exact 0
    · exact ()⟩
  exact (emin_add_pullback_adjoint (referenceCanonicalLogicalChange m) K
    (referenceLogicalLongitudinal (referenceCanonicalBasisChange*U) u)
    (referenceCanonicalLogicalChange_isometry m)).trans
      (congrArg (fun A => Emin (K+A)) (referenceCanonicalLogicalChange_longitudinal U u))

end
end QMA1D

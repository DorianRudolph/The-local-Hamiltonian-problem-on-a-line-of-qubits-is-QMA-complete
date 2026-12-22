import QMA1D.PartIIFieldProgram
import QMA1D.ReferenceLongitudinalFields
import QMA1D.LogicalPauliRotation

/-! Add source longitudinal fields to a fixed physical program exactly at second order. -/

namespace QMA1D

open Matrix

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem referenceLongitudinalCoefficients_size {m : ℕ} (u : Fin (m + 1) → ℝ) :
    referenceFieldSize (referenceLongitudinalCoefficients u) ≤ ∑ i, |u i| := by
  rw [referenceLongitudinalCoefficients_as_core_controls]
  refine (referenceFieldSize_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (referenceCoreControlCoefficients_size i (Pi.single .Z (u i))).trans ?_
  rw [Finset.sum_eq_single PauliAxis.Z]
  · simp
  · intro a _ ha
    rw [Pi.single_eq_of_ne ha, abs_zero]
  · simp

private theorem referenceLongitudinalCore_compression {m : ℕ} (i : Fin (m + 1)) (v : ℝ)
    {Q : Matrix (Fin 2) (Fin 2) ℂ} (s u : ℝ)
    (hLocal : matrixPullback referenceCalibratedCore ((v : ℂ) • referenceCoreControl .Z) =
      (s : ℂ) • 1 + (u : ℂ) • Q) :
    matrixPullback (referenceGroundEncoding m)
      (referenceBlockFieldMatrix (referenceCoreControlCoefficients i (Pi.single .Z v))) =
    (s : ℂ) • 1 + (u : ℂ) • referenceLogicalFieldLift i Q := by
  rw [referenceBlockFieldMatrix, referenceCoreControlCoefficients_matrix, LinearEquiv.symm_apply_apply]
  let f : PauliAxis → ℝ := Pi.single .Z v
  have hSum :
      (∑ a : PauliAxis, (f a : ℂ) • referenceCoreControl a) =
        (v : ℂ) • referenceCoreControl .Z := by
    rw [Finset.sum_eq_single PauliAxis.Z]
    · simp [f]
    · intro a _ ha
      simp [f, Pi.single_eq_of_ne ha]
    · simp
  change matrixPullback (referenceGroundEncoding m)
      (liftSite (Sum.inl i) (∑ a : PauliAxis, (f a : ℂ) • referenceCoreControl a)) = _
  rw [hSum]
  have h := matrixPullback_liftSite referenceGroundBlockCode referenceGroundBlockCode_isometry
    (Sum.inl i) ((v : ℂ) • referenceCoreControl .Z)
  change matrixPullback (referenceGroundEncoding m) (liftSite (Sum.inl i) ((v : ℂ) • referenceCoreControl .Z)) =
    referenceLogicalFieldLift i (matrixPullback referenceCalibratedCore ((v : ℂ) • referenceCoreControl .Z)) at h
  rw [h, hLocal, add_comm, referenceLogicalField_scalar, referenceLogicalField_smul, add_comm]

/-- The source longitudinal terms in the fixed rotated logical basis. -/
def referenceLogicalLongitudinal {m : ℕ} (U : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin (m + 1) → ℝ) :
    ReferenceLogicalMatrix m :=
  ∑ i, (u i : ℂ) • referenceLogicalFieldLift i (rotatedLogicalPauli U .Z)

/-- Extend a fixed background program using only the selected Z coefficient on each core. -/
def partIIFieldProgram_add_longitudinal {m : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {K : ReferenceLogicalMatrix m} (P : PartIIFieldProgram M K)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (μ κ : ℝ) (hκ : κ ≠ 0)
    (hAxis : ∀ t : ℝ, matrixPullback referenceCalibratedCore (((t / κ : ℝ) : ℂ) • referenceCoreControl .Z) =
      ((t * μ / κ : ℝ) : ℂ) • 1 + (t : ℂ) • rotatedLogicalPauli U .Z)
    (u : Fin (m + 1) → ℝ) (hu : ∀ i, |u i| ≤ 1) :
    PartIIFieldProgram (M + responseChartTargetScale / |κ|) (K + referenceLogicalLongitudinal U u) := by
  let σ := responseChartTargetScale
  let v (i : Fin (m + 1)) := σ * u i / κ
  let s (i : Fin (m + 1)) := σ * u i * μ / κ
  let F := referenceLongitudinalCoefficients v
  have hσ : 0 ≤ σ := by norm_num [σ, responseChartTargetScale]
  have hc : 0 ≤ σ / |κ| := div_nonneg hσ (abs_pos.mpr hκ).le
  have hSize : referenceFieldSize F ≤ (σ / |κ|) * (m + 1 : ℝ) := by
    refine (referenceLongitudinalCoefficients_size v).trans ?_
    calc
      _ ≤ ∑ _ : Fin (m + 1), σ / |κ| := by
        refine Finset.sum_le_sum fun i _ => ?_
        change |σ * u i / κ| ≤ σ / |κ|
        rw [abs_div, abs_mul, abs_of_nonneg hσ]
        exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hσ (hu i)) (abs_nonneg _)
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  have hCompress :
      matrixPullback (referenceGroundEncoding m) (referenceBlockFieldMatrix F) =
        (σ : ℂ) • referenceLogicalLongitudinal U u + ((∑ i, s i : ℝ) : ℂ) • 1 := by
    have hEach (i : Fin (m + 1)) :=
      referenceLongitudinalCore_compression i (v i) (s i) (σ * u i) (hAxis (σ * u i))
    have hSum := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => hEach i
    have hF : F = ∑ i, referenceCoreControlCoefficients i (Pi.single .Z (v i)) :=
      referenceLongitudinalCoefficients_as_core_controls v
    rw [hF]
    unfold referenceBlockFieldMatrix
    simp only [map_sum]
    change (∑ i, matrixPullback (referenceGroundEncoding m)
      (referenceBlockFieldMatrix (referenceCoreControlCoefficients i (Pi.single .Z (v i))))) = _
    rw [hSum]
    simp only [referenceLogicalLongitudinal, Finset.sum_add_distrib, Finset.sum_smul,
      Complex.ofReal_sum, Complex.ofReal_mul, Finset.smul_sum, smul_smul]
    exact add_comm ..
  refine ⟨P.drive, P.controls + F, P.shift + ∑ i, s i, ?_, ?_, P.first_order, ?_⟩
  · refine P.drive_bound.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact le_add_of_nonneg_right hc
  · refine (referenceFieldSize_add_le _ _).trans ((add_le_add P.controls_bound hSize).trans ?_)
    change M * (m + 1 : ℝ) + (σ / |κ|) * (m + 1 : ℝ) ≤ (M + σ / |κ|) * (m + 1 : ℝ)
    ring_nf
    exact le_refl _
  · have hAdd : referenceBlockFieldMatrix (P.controls + F) =
        referenceBlockFieldMatrix P.controls + referenceBlockFieldMatrix F := by
      unfold referenceBlockFieldMatrix
      simp only [map_add]
    have hDiff :
        referenceBlockFieldMatrix P.controls + referenceBlockFieldMatrix F -
          referenceBlockFieldMatrix P.drive * referenceChainReducedResolvent m * referenceBlockFieldMatrix P.drive =
        (referenceBlockFieldMatrix P.controls -
          referenceBlockFieldMatrix P.drive * referenceChainReducedResolvent m * referenceBlockFieldMatrix P.drive) +
          referenceBlockFieldMatrix F := by abel
    rw [hAdd, hDiff, map_add, P.second_order, hCompress, Complex.ofReal_add, add_smul, smul_add]
    abel

end

end QMA1D

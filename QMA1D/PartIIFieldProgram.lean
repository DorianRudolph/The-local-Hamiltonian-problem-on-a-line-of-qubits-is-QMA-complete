import QMA1D.PartIIOutput
import QMA1D.ResponseEffectiveHamiltonian

/-! Realize the programmed mediator and core perturbations with physical field arrays. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- Sum input fields and the two byproduct controls of each edge in physical order. -/
def referenceCoreControls {m : ℕ} (f : Fin (m + 1) → PauliAxis → ℝ)
    (fL fR : Fin m → PauliAxis → ℝ) : ReferencePhysicalFields m :=
  (∑ i, referenceCoreControlCoefficients i (f i)) +
    ∑ e, (referenceCoreControlCoefficients e.castSucc (fL e) +
      referenceCoreControlCoefficients e.succ (fR e))

theorem referenceCoreControls_matrix {m : ℕ} (f : Fin (m + 1) → PauliAxis → ℝ)
    (fL fR : Fin m → PauliAxis → ℝ) :
    referenceBlockFieldMatrix (referenceCoreControls f fL fR) =
      (∑ i, referenceCoreFieldLift i (f i)) +
        ∑ e : Fin m, (referenceCoreFieldLift e.castSucc (fL e) + referenceCoreFieldLift e.succ (fR e)) := by
  have h (i : Fin (m + 1)) (v : PauliAxis → ℝ) :
      referenceFieldMatrix m (referenceCoreControlCoefficients i v) =
        referenceOrderMatrix m (referenceCoreFieldLift i v) := referenceCoreControlCoefficients_matrix i v
  unfold referenceBlockFieldMatrix referenceCoreControls
  simp only [map_add, map_sum, h, LinearEquiv.symm_apply_apply]

private theorem referenceCoreControls_size {m : ℕ} (f : Fin (m + 1) → PauliAxis → ℝ)
    (fL fR : Fin m → PauliAxis → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i a, |f i a| ≤ B) (hfL : ∀ e a, |fL e a| ≤ B) (hfR : ∀ e a, |fR e a| ≤ B) :
    referenceFieldSize (referenceCoreControls f fL fR) ≤ (2 + 9 * B) * (m + 1) := by
  have hC (i : Fin (m + 1)) (v : PauliAxis → ℝ) (hv : ∀ a, |v a| ≤ B) :
      referenceFieldSize (referenceCoreControlCoefficients i v) ≤ 3 * B := by
    refine (referenceCoreControlCoefficients_size i v).trans ?_
    calc
      _ ≤ ∑ _ : PauliAxis, B := Finset.sum_le_sum fun a _ => hv a
      _ = _ := by rw [coreSumPauliAxes]; ring
  have hSite :
      referenceFieldSize (∑ i, referenceCoreControlCoefficients i (f i)) ≤
        (m + 1 : ℝ) * (3 * B) := by
    refine (referenceFieldSize_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin (m + 1), 3 * B := Finset.sum_le_sum fun i _ => hC i (f i) (hf i)
      _ = _ := by simp [nsmul_eq_mul]
  have hEdge :
      referenceFieldSize (∑ e : Fin m, (referenceCoreControlCoefficients e.castSucc (fL e) +
        referenceCoreControlCoefficients e.succ (fR e))) ≤ (m : ℝ) * (6 * B) := by
    refine (referenceFieldSize_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin m, 6 * B := by
        refine Finset.sum_le_sum fun e _ => (referenceFieldSize_add_le _ _).trans ?_
        have h := add_le_add (hC e.castSucc (fL e) (hfL e)) (hC e.succ (fR e) (hfR e))
        linarith
      _ = _ := by simp [nsmul_eq_mul]
  refine (referenceFieldSize_add_le _ _).trans ((add_le_add hSite hEdge).trans ?_)
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ m from Nat.cast_nonneg m) hB]

/-- Bounded controls realizing the exact compression give a physical field program. -/
def partIIFieldProgram_of_controls {m : ℕ}
    (K : Matrix (ReferenceLogicalState m) (ReferenceLogicalState m) ℂ)
    (x : Fin m → Fin 6 → ℂ) (f : Fin (m + 1) → PauliAxis → ℝ) (fL fR : Fin m → PauliAxis → ℝ)
    (μ : ℝ) {B : ℝ} (hB : 0 ≤ B) (hx : ∀ e, responseChartBox (responseRealCoordinates (x e)))
    (hf : ∀ i a, |f i a| ≤ B) (hfL : ∀ e a, |fL e a| ≤ B) (hfR : ∀ e a, |fR e a| ≤ B)
    (hExact :
      let V₁ := referenceMediatorPerturbation x
      let V₂ := (∑ i, referenceCoreFieldLift i (f i)) +
        ∑ e : Fin m, (referenceCoreFieldLift e.castSucc (fL e) + referenceCoreFieldLift e.succ (fR e))
      matrixPullback (referenceGroundEncoding m) (V₂ - V₁ * referenceChainReducedResolvent m * V₁) =
        (responseChartTargetScale : ℂ) • K + (μ : ℂ) • 1) :
    PartIIFieldProgram (2 + 9 * B) K := by
  have hDrive : referenceBlockFieldMatrix (referenceMediatorDriveCoefficients x) =
      referenceMediatorPerturbation x := by
    rw [referenceBlockFieldMatrix, referenceMediatorDriveCoefficients_matrix, LinearEquiv.symm_apply_apply]
  refine ⟨referenceMediatorDriveCoefficients x, referenceCoreControls f fL fR, μ, ?_,
    referenceCoreControls_size f fL fR hB hf hfL hfR, ?_, ?_⟩
  · refine (referenceMediatorDriveCoefficients_size x hx).trans ?_
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ m from Nat.cast_nonneg m) hB]
  · rw [hDrive]
    exact referenceMediatorPerturbation_first_order_zero x
  · rw [hDrive, referenceCoreControls_matrix]
    exact hExact

/-- Convert the local chart surjectivity statement to a program with one uniform global bound. -/
theorem partII_field_program_from_chart
    (hChart : ∀ t : Fin 9 → ℝ, ‖t‖ ≤ responseChartTargetScale →
      ∃ v, responseChartBox v ∧ responseQuadratic (responseGramForms responsePhysicalGram) v = t) :
    ∃ M : ℝ, 0 < M ∧ ∀ {m : ℕ} (J : Fin m → Fin 9 → ℝ), (∀ e, ‖J e‖ ≤ 1) →
      ∀ K : Fin (m + 1) → Matrix (Fin 2) (Fin 2) ℂ, (∀ i, (K i).IsHermitian) →
        (∀ i, ‖K i‖ ≤ 3) → Nonempty (PartIIFieldProgram M (referenceLogicalHamiltonian J K)) := by
  obtain ⟨C, hC, hProgram⟩ := referenceEffectiveHamiltonian_program hChart
  let B : ℝ := C * 192
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨2 + 9 * B, by positivity, ?_⟩
  intro m J hJ K hK hKnorm
  obtain ⟨x, f, fL, fR, μ, hx, hf, hfL, hfR, hExact⟩ := hProgram J hJ K hK
  have hσ : 0 ≤ responseChartTargetScale := by norm_num [responseChartTargetScale]
  have hσ₁ : responseChartTargetScale ≤ 1 := by norm_num [responseChartTargetScale]
  have hfBound (i : Fin (m + 1)) (a : PauliAxis) : |f i a| ≤ B := by
    refine (hf i a).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hσ]
    exact (mul_le_of_le_one_left (norm_nonneg _) hσ₁).trans ((hKnorm i).trans (by norm_num))
  exact ⟨partIIFieldProgram_of_controls (referenceLogicalHamiltonian J K) x f fL fR μ
    hB hx hfBound hfL hfR hExact⟩

end

end QMA1D

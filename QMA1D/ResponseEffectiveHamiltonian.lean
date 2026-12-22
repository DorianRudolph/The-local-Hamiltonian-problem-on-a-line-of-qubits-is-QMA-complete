import QMA1D.ResponseGlobalEdgeInteraction
import QMA1D.ReferenceLogicalEdgeTerms
import QMA1D.ResponseProgrammablePair
import QMA1D.ReferenceBoundedCounterfields
import QMA1D.ResponseByproductBounds

/-! Exact programming of the second-order logical Hamiltonian, including cancellation of on-site byproducts. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

abbrev ReferenceLogicalMatrix (m : ℕ) := Matrix (ReferenceLogicalState m) (ReferenceLogicalState m) ℂ

private theorem referenceGroundEncoding_projector_mul (m : ℕ) :
    referenceChainProjector m * referenceGroundEncoding m = referenceGroundEncoding m := by
  rw [← referenceGroundEncoding_projector, Matrix.mul_assoc,
    referenceGroundEncoding_isometry, Matrix.mul_one]

private theorem referenceGroundEncoding_pullback_projector {m : ℕ}
    (A : Matrix (ReferenceChainState m) (ReferenceChainState m) ℂ) :
    matrixPullback (referenceGroundEncoding m) (referenceChainProjector m * A * referenceChainProjector m) =
      matrixPullback (referenceGroundEncoding m) A := by
  let W := referenceGroundEncoding m
  let P := referenceChainProjector m
  have hW : P * W = W := referenceGroundEncoding_projector_mul m
  have hWT : Wᴴ * P = Wᴴ := by
    have h := congrArg Matrix.conjTranspose hW
    rwa [Matrix.conjTranspose_mul, (referenceChainProjector_hermitian m).eq] at h
  change Wᴴ * (P * A * P) * W = Wᴴ * A * W
  calc
    _ = (Wᴴ * P) * A * (P * W) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hWT, hW]

private theorem referenceEdgeField_compression {m : ℕ} (e : Fin m) (x : Fin 6 → ℂ) :
    -(matrixPullback (referenceGroundEncoding m)
      (referenceMediatorFieldLift e x * referenceChainReducedResolvent m * referenceMediatorFieldLift e x)) =
      referenceEdgeLogicalLift e (responseLocalSecondOrder x) := by
  rw [referenceEdgeLogicalLift_apply, ← referenceEdgeField_secondOrder e x]
  exact ((Matrix.reindex (referenceEdgeLogicalCoordinates e) (referenceEdgeLogicalCoordinates e)).symm_apply_apply _).symm

/-- Compressing the first-order physical fields at second order sums the edge responses. -/
theorem referenceMediatorPerturbation_compression {m : ℕ} (x : Fin m → Fin 6 → ℂ) :
    -(matrixPullback (referenceGroundEncoding m)
      (referenceMediatorPerturbation x * referenceChainReducedResolvent m * referenceMediatorPerturbation x)) =
      ∑ e : Fin m, referenceEdgeLogicalLift e (responseLocalSecondOrder (x e)) := by
  let W := referenceGroundEncoding m
  let P := referenceChainProjector m
  let R := referenceChainReducedResolvent m
  let V := referenceMediatorPerturbation x
  let F (e : Fin m) := referenceMediatorFieldLift e (x e)
  have hSand : P * (V * R * V) * P = ∑ e : Fin m, P * (F e * R * F e) * P := by
    simpa only [Matrix.mul_assoc] using referenceMediatorPerturbation_second_order_sum x
  have h := congrArg (matrixPullback W) hSand
  simp only [map_sum, W, P, referenceGroundEncoding_pullback_projector] at h
  change -(matrixPullback W (V * R * V)) = _
  rw [h, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun e _ => referenceEdgeField_compression e (x e)

/-- Physical fields on the three control spins of a core. -/
def referenceCoreFieldLift {m : ℕ} (i : Fin (m + 1)) (f : PauliAxis → ℝ) :
    Matrix (ReferenceChainState m) (ReferenceChainState m) ℂ :=
  liftSite (Sum.inl i) (∑ a : PauliAxis, (f a : ℂ) • referenceCoreControl a)

/-- Embed one site of the source logical chain. -/
def referenceLogicalFieldLift {m : ℕ} (i : Fin (m + 1)) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ReferenceLogicalMatrix m :=
  liftSite (Sum.inl i) A

theorem referenceLogicalField_scalar {m : ℕ} (i : Fin (m + 1)) (c : ℂ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    referenceLogicalFieldLift i (A + c • 1) = referenceLogicalFieldLift i A + c • 1 := by
  change liftSite (ι := ReferenceLogicalBlock (m := m)) (Sum.inl i) (A + c • 1) = _
  ext x y : 1
  simp only [referenceLogicalFieldLift, liftSite_apply_spectators, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply]
  by_cases h : ∀ j : {k : ReferenceBlock m // k ≠ Sum.inl i}, x j = y j
  · have he : x = y ↔ x (Sum.inl i) = y (Sum.inl i) := by
      refine ⟨fun hxy => congrFun hxy _, fun hxy => ?_⟩
      funext j
      by_cases hj : j = Sum.inl i
      · subst j
        exact hxy
      · exact h ⟨j, hj⟩
    rw [if_pos h, if_pos h]
    by_cases hxy : x = y
    · simp [hxy]
    · have hSite : x (Sum.inl i) ≠ y (Sum.inl i) := fun hsite => hxy (he.mpr hsite)
      simp [hxy, hSite]
  · have hn : x ≠ y := fun he => h (fun j => congrFun he _)
    rw [if_neg h, if_neg h, if_neg hn]
    simp

theorem referenceLogicalField_smul {m : ℕ} (i : Fin (m + 1)) (c : ℂ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    referenceLogicalFieldLift i (c • A) = c • referenceLogicalFieldLift i A :=
  liftSite_smul _ _ _

theorem referenceLogicalField_add {m : ℕ} (i : Fin (m + 1)) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    referenceLogicalFieldLift i (A + B) = referenceLogicalFieldLift i A + referenceLogicalFieldLift i B := by
  let j : ReferenceBlock m := .inl i
  change liftSite (ι := ReferenceLogicalBlock (m := m)) j (A + B) = liftSite j A + liftSite j B
  rw [← sub_neg_eq_add, liftSite_sub]
  have hNeg : liftSite (ι := ReferenceLogicalBlock (m := m)) j (-B) = -liftSite j B := by
    simpa only [neg_one_smul] using liftSite_smul (ι := ReferenceLogicalBlock (m := m)) j (-1 : ℂ) B
  rw [hNeg, sub_neg_eq_add]

private theorem referenceCoreField_synthesize {m : ℕ} (i : Fin (m + 1))
    {C : ℝ} (hC : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ), M.IsHermitian →
      ∃ (f : PauliAxis → ℝ) (ν : ℝ), (∀ a, |f a| ≤ C * ‖M‖) ∧
        matrixPullback referenceCalibratedCore (∑ a, (f a : ℂ) • referenceCoreControl a) = M + (ν : ℂ) • 1)
    (K : Matrix (Fin 2) (Fin 2) ℂ) (hK : K.IsHermitian) :
    ∃ (f : PauliAxis → ℝ) (ν : ℝ),
      (∀ a, |f a| ≤ C * ‖K‖) ∧
      matrixPullback (referenceGroundEncoding m) (referenceCoreFieldLift i f) =
        referenceLogicalFieldLift i K + (ν : ℂ) • 1 := by
  obtain ⟨f, ν, hBound, hf⟩ := hC K hK
  refine ⟨f, ν, hBound, ?_⟩
  have h := matrixPullback_liftSite referenceGroundBlockCode referenceGroundBlockCode_isometry
    (Sum.inl i) (∑ a : PauliAxis, (f a : ℂ) • referenceCoreControl a)
  change matrixPullback (referenceGroundEncoding m) (referenceCoreFieldLift i f) =
    referenceLogicalFieldLift i (matrixPullback referenceCalibratedCore
      (∑ a : PauliAxis, (f a : ℂ) • referenceCoreControl a)) at h
  rw [h, hf, referenceLogicalField_scalar]

/-- The logical target allows all real nearest-neighbor Pauli interactions and Hermitian site terms. -/
def referenceLogicalHamiltonian {m : ℕ} (J : Fin m → Fin 9 → ℝ)
    (K : Fin (m + 1) → Matrix (Fin 2) (Fin 2) ℂ) : ReferenceLogicalMatrix m :=
  (∑ e : Fin m, ∑ a : Fin 9, (J e a : ℂ) • referenceEdgeLogicalLift e
    (responsePauliProduct (responseChartPauliPair a))) + ∑ i, referenceLogicalFieldLift i (K i)

private theorem referenceEdgeLogicalLift_program {m : ℕ} (e : Fin m)
    (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.IsHermitian) (σ : ℝ) (J : Fin 9 → ℝ)
    (hJ : ∀ a, responsePauliProductCoordinate A (responseChartPauliPair a) = ((σ * J a : ℝ) : ℂ)) :
    referenceEdgeLogicalLift e A =
      (responsePauliScalar A : ℂ) • 1 +
        referenceLogicalFieldLift e.castSucc (responsePauliLeft A) +
        referenceLogicalFieldLift e.succ (responsePauliRight A) +
        (σ : ℂ) • ∑ a : Fin 9, (J a : ℂ) • referenceEdgeLogicalLift e
          (responsePauliProduct (responseChartPauliPair a)) := by
  have hSum :
      (∑ a : Fin 9, ((responsePauliProductCoordinate A (responseChartPauliPair a)).re : ℂ) •
        referenceEdgeLogicalLift e (responsePauliProduct (responseChartPauliPair a))) =
        (σ : ℂ) • ∑ a : Fin 9, (J a : ℂ) •
          referenceEdgeLogicalLift e (responsePauliProduct (responseChartPauliPair a)) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [hJ, Complex.ofReal_re, Complex.ofReal_mul, smul_smul]
  have h := congrArg (referenceEdgeLogicalLift e) (responsePauli_decomposition A hA)
  simpa only [map_add, map_smul, map_sum, referenceEdgeLogicalLift_one, referenceEdgeLogicalLift_left,
    referenceEdgeLogicalLift_right, hSum, referenceLogicalFieldLift] using h

/-- The chart's local interactions and the compensating core fields synthesize the exact
second-order target up to a scalar shift. -/
theorem referenceEffectiveHamiltonian_program
    (hChart : ∀ t : Fin 9 → ℝ, ‖t‖ ≤ responseChartTargetScale →
      ∃ v, responseChartBox v ∧ responseQuadratic (responseGramForms responsePhysicalGram) v = t) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} (J : Fin m → Fin 9 → ℝ), (∀ e, ‖J e‖ ≤ 1) →
    ∀ K : Fin (m + 1) → Matrix (Fin 2) (Fin 2) ℂ, (∀ i, (K i).IsHermitian) →
    ∃ (x : Fin m → Fin 6 → ℂ) (f : Fin (m + 1) → PauliAxis → ℝ)
      (fL fR : Fin m → PauliAxis → ℝ) (μ : ℝ),
      (∀ e, responseChartBox (responseRealCoordinates (x e))) ∧
      (∀ i a, |f i a| ≤ C * ‖(responseChartTargetScale : ℂ) • K i‖) ∧
      (∀ e a, |fL e a| ≤ C * 192) ∧ (∀ e a, |fR e a| ≤ C * 192) ∧
      let V₁ := referenceMediatorPerturbation x
      let V₂ := (∑ i, referenceCoreFieldLift i (f i)) +
        ∑ e : Fin m, (referenceCoreFieldLift e.castSucc (fL e) + referenceCoreFieldLift e.succ (fR e))
      matrixPullback (referenceGroundEncoding m) (V₂ - V₁ * referenceChainReducedResolvent m * V₁) =
        (responseChartTargetScale : ℂ) • referenceLogicalHamiltonian J K + (μ : ℂ) • 1 := by
  obtain ⟨C, hC, hSynth⟩ := referenceCalibratedCore_synthesize_bounded
  refine ⟨C, hC, ?_⟩
  intro m J hJ K hK
  choose x hx hAxis using fun e => responseLocalSecondOrder_program hChart (J e) (hJ e)
  let A (e : Fin m) := responseLocalSecondOrder (x e)
  let s (e : Fin m) := responsePauliScalar (A e)
  let L (e : Fin m) := responsePauliLeft (A e)
  let R (e : Fin m) := responsePauliRight (A e)
  let σ : ℂ := responseChartTargetScale
  let W := referenceGroundEncoding m
  let V₁ := referenceMediatorPerturbation x
  let R₀ := referenceChainReducedResolvent m
  choose f ν hFNorm hf using fun i => referenceCoreField_synthesize i hSynth (σ • K i)
    ((hK i).smul (Complex.conj_ofReal _))
  choose fL νL hLNorm hfL using fun e : Fin m => referenceCoreField_synthesize e.castSucc hSynth (-L e)
    (responsePauliLeft_isHermitian _).neg
  choose fR νR hRNorm hfR using fun e : Fin m => referenceCoreField_synthesize e.succ hSynth (-R e)
    (responsePauliRight_isHermitian _).neg
  have hLBound (e : Fin m) (a : PauliAxis) : |fL e a| ≤ C * 192 := by
    refine (hLNorm e a).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [norm_neg]
    exact (responsePauliLeft_norm_le (A e)).trans
      (by have h := responseLocalSecondOrder_norm_le (x e) (hx e); linarith)
  have hRBound (e : Fin m) (a : PauliAxis) : |fR e a| ≤ C * 192 := by
    refine (hRNorm e a).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [norm_neg]
    exact (responsePauliRight_norm_le (A e)).trans
      (by have h := responseLocalSecondOrder_norm_le (x e) (hx e); linarith)
  have hNeg (i : Fin (m + 1)) (B : Matrix (Fin 2) (Fin 2) ℂ) :
      referenceLogicalFieldLift i (-B) = -(referenceLogicalFieldLift i B) := by
    simpa only [neg_one_smul] using referenceLogicalField_smul i (-1 : ℂ) B
  let T (e : Fin m) : ReferenceLogicalMatrix m :=
    ∑ a : Fin 9, (J e a : ℂ) • referenceEdgeLogicalLift e (responsePauliProduct (responseChartPauliPair a))
  have hLocal (e : Fin m) : referenceEdgeLogicalLift e (A e) =
      (s e : ℂ) • 1 + referenceLogicalFieldLift e.castSucc (L e) +
        referenceLogicalFieldLift e.succ (R e) + σ • T e := by
    exact referenceEdgeLogicalLift_program e (A e) (responseLocalSecondOrder_isHermitian (x e))
      responseChartTargetScale (J e) (hAxis e)
  have hEdge (e : Fin m) :
      matrixPullback W (referenceCoreFieldLift e.castSucc (fL e) + referenceCoreFieldLift e.succ (fR e)) +
        referenceEdgeLogicalLift e (A e) =
        σ • T e + (((νL e + νR e + s e : ℝ) : ℂ) • 1) := by
    rw [map_add, hfL, hfR, hNeg, hNeg, hLocal]
    push_cast
    module
  refine ⟨x, f, fL, fR, (∑ i, ν i) + ∑ e, (νL e + νR e + s e), hx, hFNorm, hLBound, hRBound, ?_⟩
  let F (i : Fin (m + 1)) := referenceCoreFieldLift i (f i)
  let B (e : Fin m) := referenceCoreFieldLift e.castSucc (fL e) + referenceCoreFieldLift e.succ (fR e)
  change matrixPullback W ((∑ i, F i) + (∑ e, B e) - V₁ * R₀ * V₁) =
    σ • referenceLogicalHamiltonian J K + (((∑ i, ν i) + ∑ e, (νL e + νR e + s e) : ℝ) : ℂ) • 1
  have hResp : -(matrixPullback W (V₁ * R₀ * V₁)) =
    ∑ e : Fin m, referenceEdgeLogicalLift e (A e) := referenceMediatorPerturbation_compression x
  rw [map_sub, map_add, map_sum, map_sum, sub_eq_add_neg, hResp, add_assoc,
    ← Finset.sum_add_distrib]
  have hFields (i : Fin (m + 1)) :
      matrixPullback W (F i) = σ • referenceLogicalFieldLift i (K i) + (ν i : ℂ) • 1 := by
    change matrixPullback (referenceGroundEncoding m) (referenceCoreFieldLift i (f i)) = _
    rw [hf, referenceLogicalField_smul]
  have hBonds (e : Fin m) : matrixPullback W (B e) + referenceEdgeLogicalLift e (A e) =
      σ • T e + ((νL e + νR e + s e : ℝ) : ℂ) • 1 := hEdge e
  have hFieldSum := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => hFields i
  have hBondSum := Finset.sum_congr (s₁ := Finset.univ) rfl fun e _ => hBonds e
  rw [hFieldSum, hBondSum]
  simp only [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.sum_smul,
    ← Complex.ofReal_sum, Complex.ofReal_add, add_smul, referenceLogicalHamiltonian, T, smul_add]
  abel

end

end QMA1D

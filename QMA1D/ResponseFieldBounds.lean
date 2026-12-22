import QMA1D.ResponseChainPerturbation
import QMA1D.ResponseRealCoordinates
import QMA1D.SitePenaltyBounds

/-! Hermiticity and uniform norm bounds for the chart's physical mediator fields. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

set_option maxHeartbeats 800000

/-- Read the six complex controls from the chart's real and imaginary coordinates. -/
def responseComplexCoordinates (v : Fin 12 → ℝ) (j : Fin 6) : ℂ :=
  ⟨v (Fin.castAdd 6 j), v (Fin.natAdd 6 j)⟩

theorem responseRealCoordinates_complex (v : Fin 12 → ℝ) :
    responseRealCoordinates (responseComplexCoordinates v) = v := by
  funext i
  refine Fin.addCases (motive := fun i : Fin (6 + 6) =>
    responseRealCoordinates (responseComplexCoordinates v) i = v i) ?_ ?_ i
  · intro j
    simp only [responseRealCoordinates, Fin.addCases_left, responseComplexCoordinates]
  · intro j
    simp only [responseRealCoordinates, Fin.addCases_right, responseComplexCoordinates]

private theorem responseImagSign_star (j : Fin 6) : star (responseImagSign j) = responseImagSign j := by
  fin_cases j <;> simp [responseImagSign]

private theorem responseImagSign_norm (j : Fin 6) : ‖responseImagSign j‖ = 1 := by
  fin_cases j <;> simp [responseImagSign]

theorem responsePauli_norm_le_one (a : PauliAxis) : ‖pauliMat a‖ ≤ 1 := by
  have h : (pauliMat a)ᴴ * pauliMat a = 1 := by
    rw [(pauliMat_isHermitian a).eq]
    cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [pauliMat, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.one_apply, Complex.I_sq]
  simpa only [operatorNorm_eq_l2] using operatorNorm_isometry_le_one (pauliMat a) h

private theorem responseLiftSite_norm_le {σ : Type*} [Fintype σ] [DecidableEq σ]
    {ι : σ → Type*} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] [∀ j, Nonempty (ι j)]
    (j : σ) (A : Matrix (ι j) (ι j) ℂ) : ‖liftSite j A‖ ≤ ‖A‖ := by
  simpa only [operatorNorm_eq_l2] using liftSite_norm_le j A

theorem responseMediatorFields_isHermitian (x : Fin 6 → ℂ) : (responseMediatorFields x).IsHermitian := by
  have hRe (j : Fin 6) :
      (((x j).re : ℂ) • liftSite (ι := fun _ : Fin 10 => Fin 2)
        (responseActiveSite j) (pauliMat (responseRealAxis j))).IsHermitian :=
    (liftSite_isHermitian (ι := fun _ : Fin 10 => Fin 2) (responseActiveSite j)
      (pauliMat_isHermitian (responseRealAxis j))).smul (Complex.conj_ofReal _)
  have hIm (j : Fin 6) :
      (((x j).im : ℂ) • liftSite (ι := fun _ : Fin 10 => Fin 2) (responseActiveSite j)
        (responseImagSign j • pauliMat (responseImagAxis j))).IsHermitian :=
    (liftSite_isHermitian (ι := fun _ : Fin 10 => Fin 2) (responseActiveSite j)
      ((pauliMat_isHermitian (responseImagAxis j)).smul (responseImagSign_star j))).smul (Complex.conj_ofReal _)
  unfold Matrix.IsHermitian responseMediatorFields
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_add, (hRe _).eq, (hIm _).eq]

theorem responseMediatorPerturbation_isHermitian {m : ℕ} (x : Fin m → Fin 6 → ℂ) :
    (referenceMediatorPerturbation x).IsHermitian := by
  have h (e : Fin m) : (referenceMediatorFieldLift e (x e)).IsHermitian :=
    liftSite_isHermitian _ (responseMediatorFields_isHermitian _)
  unfold Matrix.IsHermitian referenceMediatorPerturbation
  simp only [Matrix.conjTranspose_sum, (h _).eq]

/-- The response fields cost at most the sum of the twelve real coordinate magnitudes. -/
theorem responseMediatorFields_norm_le (x : Fin 6 → ℂ) : ‖responseMediatorFields x‖ ≤ responseL1 (responseRealCoordinates x) := by
  have hRe (j : Fin 6) :
      ‖liftSite (ι := fun _ : Fin 10 => Fin 2) (responseActiveSite j) (pauliMat (responseRealAxis j))‖ ≤ 1 :=
    (responseLiftSite_norm_le (ι := fun _ : Fin 10 => Fin 2) (responseActiveSite j)
      (pauliMat (responseRealAxis j))).trans (responsePauli_norm_le_one (responseRealAxis j))
  have hIm (j : Fin 6) :
      ‖liftSite (ι := fun _ : Fin 10 => Fin 2) (responseActiveSite j)
        (responseImagSign j • pauliMat (responseImagAxis j))‖ ≤ 1 := by
    refine (responseLiftSite_norm_le (ι := fun _ : Fin 10 => Fin 2) (responseActiveSite j)
      (responseImagSign j • pauliMat (responseImagAxis j))).trans ?_
    rw [norm_smul, responseImagSign_norm, one_mul]
    exact responsePauli_norm_le_one (responseImagAxis j)
  unfold responseMediatorFields
  refine (norm_sum_le _ _).trans ?_
  simp only [responseL1, Fin.sum_univ_add (a := 6) (b := 6), responseRealCoordinates,
    Fin.addCases_left, Fin.addCases_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (hRe j)) (mul_le_of_le_one_right (abs_nonneg _) (hIm j))

/-- Any set of chart controls gives a first-order perturbation of norm at most twice the edge count. -/
theorem responseMediatorPerturbation_norm_le {m : ℕ} (x : Fin m → Fin 6 → ℂ)
    (hx : ∀ e, responseChartBox (responseRealCoordinates (x e))) :
    ‖referenceMediatorPerturbation x‖ ≤ 2 * m := by
  unfold referenceMediatorPerturbation
  calc
    _ ≤ ∑ e : Fin m, ‖referenceMediatorFieldLift e (x e)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin m, (2 : ℝ) := by
      refine Finset.sum_le_sum fun e _ => ?_
      have h := (responseChartBox_amplitude _ (hx e)).1.le
      exact (responseLiftSite_norm_le (ι := ReferenceBlockState (m := m)) (Sum.inr e) _).trans
        ((responseMediatorFields_norm_le (x e)).trans h)
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

end

end QMA1D

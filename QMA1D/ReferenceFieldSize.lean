import QMA1D.ReferencePerturbationFields
import QMA1D.ResponseFieldBounds
import QMA1D.FixedExchangeRounding

/-! A uniform absolute-sum bound for the spin fields added to the reference Hamiltonian. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- Sum of the absolute real coefficients of the single-spin perturbation. -/
def referenceFieldSize {m : ℕ} (h : ReferencePhysicalFields m) : ℝ :=
  ∑ q, ∑ a, |h q a|

theorem referenceFieldSize_add_le {m : ℕ} (h k : ReferencePhysicalFields m) :
    referenceFieldSize (h + k) ≤ referenceFieldSize h + referenceFieldSize k := by
  simp only [referenceFieldSize, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun a _ => abs_add_le _ _

theorem referenceFieldSize_smul {m : ℕ} (c : ℝ) (h : ReferencePhysicalFields m) :
    referenceFieldSize (c • h) = |c| * referenceFieldSize h := by
  simp only [referenceFieldSize, Pi.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

theorem referenceFieldSize_sum_le {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → ReferencePhysicalFields m) :
    referenceFieldSize (∑ i ∈ s, f i) ≤ ∑ i ∈ s, referenceFieldSize (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [referenceFieldSize]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (referenceFieldSize_add_le _ _).trans (add_le_add (le_refl _) ih)

private theorem referenceFieldSize_single {m : ℕ} (q : Fin (referenceChainLength m))
    (a : PauliAxis) (c : ℝ) :
    referenceFieldSize (fieldCoefficientAt q a c) = |c| := by
  simp only [referenceFieldSize, fieldCoefficientAt, apply_ite abs, abs_zero]
  rw [Finset.sum_eq_single q]
  · simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · intro j _ hj
    simp [hj]
  · simp

private theorem responseImagSign_abs_real (j : Fin 6) : |(responseImagSign j).re| = 1 := by
  fin_cases j <;> simp [responseImagSign]

/-- Every programmed mediator uses an absolute sum of coefficients at most two. -/
theorem referenceMediatorDriveCoefficients_size {m : ℕ} (x : Fin m → Fin 6 → ℂ)
    (hx : ∀ e, responseChartBox (responseRealCoordinates (x e))) :
    referenceFieldSize (referenceMediatorDriveCoefficients x) ≤ 2 * m := by
  have hEdge (e : Fin m) :
      referenceFieldSize (∑ j : Fin 6,
        (fieldCoefficientAt (referencePhysicalPosition (.inr e) (responseActiveSite j))
          (responseRealAxis j) (x e j).re +
        fieldCoefficientAt (referencePhysicalPosition (.inr e) (responseActiveSite j))
          (responseImagAxis j) ((x e j).im * (responseImagSign j).re))) ≤
        responseL1 (responseRealCoordinates (x e)) := by
    refine (referenceFieldSize_sum_le _ _).trans ?_
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 6)))
      (fun j _ => referenceFieldSize_add_le
        (fieldCoefficientAt (referencePhysicalPosition (.inr e) (responseActiveSite j))
          (responseRealAxis j) (x e j).re)
        (fieldCoefficientAt (referencePhysicalPosition (.inr e) (responseActiveSite j))
          (responseImagAxis j) ((x e j).im * (responseImagSign j).re)))
    simp only [referenceFieldSize_single, abs_mul, responseImagSign_abs_real, mul_one] at h
    simpa only [responseL1, Fin.sum_univ_add (a := 6) (b := 6), responseRealCoordinates,
      Fin.addCases_left, Fin.addCases_right, Finset.sum_add_distrib] using h
  unfold referenceMediatorDriveCoefficients
  refine (referenceFieldSize_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin m, (2 : ℝ) := Finset.sum_le_sum fun e _ =>
      (hEdge e).trans (responseChartBox_amplitude _ (hx e)).1.le
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

theorem referenceCoreControlCoefficients_size {m : ℕ} (i : Fin (m + 1)) (f : PauliAxis → ℝ) :
    referenceFieldSize (referenceCoreControlCoefficients i f) ≤ ∑ a : PauliAxis, |f a| := by
  unfold referenceCoreControlCoefficients
  refine (referenceFieldSize_sum_le _ _).trans ?_
  simp only [referenceFieldSize_single, le_refl]

/-- The operator norm of the ordered field perturbation is at most its absolute coefficient sum. -/
theorem referenceFieldMatrix_norm_le {m : ℕ} (h : ReferencePhysicalFields m) :
    ‖referenceFieldMatrix m h‖ ≤ referenceFieldSize h := by
  change ‖∑ q : Fin (referenceChainLength m), ∑ a : PauliAxis, h q a • embedSite q (pauliMat a)‖ ≤ _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => (norm_sum_le _ _).trans ?_)
  refine Finset.sum_le_sum fun a _ => ?_
  have hP : ‖embedSite q (pauliMat a)‖ ≤ 1 := by
    rw [← liftSite_eq_embedSite]
    have h : ‖liftSite (ι := fun _ : Fin (referenceChainLength m) => Fin 2) q (pauliMat a)‖ ≤
        ‖pauliMat a‖ := by
      simpa only [operatorNorm_eq_l2] using
        (liftSite_norm_le (ι := fun _ : Fin (referenceChainLength m) => Fin 2) q (pauliMat a))
    exact h.trans (responsePauli_norm_le_one a)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) hP

private theorem pauliAxis_euclidean_norm (f : PauliAxis → ℝ) :
    ‖(WithLp.toLp 2 f : EuclideanSpace ℝ PauliAxis)‖ = Real.sqrt (∑ a, (f a)^2) := by
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]

private theorem pauliAxis_length_le_absSum (f : PauliAxis → ℝ) :
    Real.sqrt (∑ a, (f a)^2) ≤ ∑ a, |f a| := by
  simp only [coreSumPauliAxes]
  apply (Real.sqrt_le_left (by positivity)).2
  nlinarith [sq_abs (f .X), sq_abs (f .Y), sq_abs (f .Z),
    mul_nonneg (abs_nonneg (f .X)) (abs_nonneg (f .Y)),
    mul_nonneg (abs_nonneg (f .X)) (abs_nonneg (f .Z)),
    mul_nonneg (abs_nonneg (f .Y)) (abs_nonneg (f .Z))]

private theorem referenceUnitXYZ_field_length (m : ℕ) (q : Fin (referenceChainLength m)) :
    Real.sqrt (∑ a, ((referenceUnitXYZ m).field q a)^2) ≤ Real.sqrt 3 := by
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _ : PauliAxis, (1 : ℝ) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rcases referenceUnitXYZ_field_unit m q a with h | h | h <;> norm_num [h]
    _ = _ := by rw [coreSumPauliAxes]; norm_num

/-- Bound a physical field using the uniform unperturbed length and the added coefficient sum. -/
theorem referenceGaugedXYZ_field_length_le {m : ℕ} (h : ReferencePhysicalFields m)
    (q : Fin (referenceChainLength m)) :
    Real.sqrt (∑ a, ((referenceGaugedXYZ m (fun i a => (referenceUnitXYZ m).field i a + h i a)).field q a)^2) ≤
      Real.sqrt 3 + referenceFieldSize h := by
  let f := (referenceUnitXYZ m).field q
  let g := h q
  let x : EuclideanSpace ℝ PauliAxis := WithLp.toLp 2 f
  let y : EuclideanSpace ℝ PauliAxis := WithLp.toLp 2 g
  have hx : ‖x‖ ≤ Real.sqrt 3 :=
    (pauliAxis_euclidean_norm f).trans_le (referenceUnitXYZ_field_length m q)
  have hy : ‖y‖ ≤ referenceFieldSize h := by
    refine (pauliAxis_euclidean_norm g).trans_le ((pauliAxis_length_le_absSum g).trans ?_)
    exact Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun a _ => abs_nonneg (h i a)) (Finset.mem_univ q)
  simp only [referenceGaugedXYZ_field_sq]
  change Real.sqrt (∑ a, ((f + g) a)^2) ≤ _
  rw [← pauliAxis_euclidean_norm (f + g)]
  exact (norm_add_le x y).trans (add_le_add hx hy)

/-- Changing the three field coefficients changes the length by at most their absolute error sum. -/
theorem xyzFieldLength_le_of_error {N : ℕ} (H R : XYZChain N) (q : Fin N) {η : ℝ}
    (hField : ∀ a, |R.field q a-H.field q a|≤η) :
    Real.sqrt (∑ a, (R.field q a)^2)≤Real.sqrt (∑ a, (H.field q a)^2)+3*η := by
  let f := H.field q
  let g := R.field q-f
  have hg : R.field q=f+g := by dsimp only [g,f]; abel
  have hAbs : (∑ a : PauliAxis, |g a|)≤3*η := by
    calc
      _ ≤ ∑ _ : PauliAxis, η := Finset.sum_le_sum fun a _ => hField a
      _ = _ := by simp only [coreSumPauliAxes]; ring
  rw [hg,← pauliAxis_euclidean_norm (f+g),← pauliAxis_euclidean_norm f]
  change ‖WithLp.toLp 2 f+WithLp.toLp 2 g‖≤_
  refine (norm_add_le _ _).trans (add_le_add (le_refl _) ?_)
  exact (pauliAxis_euclidean_norm g).trans_le ((pauliAxis_length_le_absSum g).trans hAbs)

/-- Changing each field coefficient by at most one mesh changes its length by at most three meshes. -/
theorem xyzRoundFields_length_le {N : ℕ} (H : XYZChain N) (bits : ℕ) (q : Fin N) :
    Real.sqrt (∑ a, ((xyzRoundFields bits H).field q a)^2) ≤
      Real.sqrt (∑ a, (H.field q a)^2) + 3 / (2 : ℝ)^bits :=
  (xyzFieldLength_le_of_error H (xyzRoundFields bits H) q
    (fun a => roundDyadic_error bits (H.field q a))).trans_eq (by ring)

end

end QMA1D

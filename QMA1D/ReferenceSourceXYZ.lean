import QMA1D.ResponseEffectiveHamiltonian
import QMA1D.ReferenceLogicalOrdering
import QMA1D.ResponseFieldBounds
import QMA1D.ResponseSparseData

/-! Embed scalarless XYZ input into the calibrated logical Hamiltonian. -/

namespace QMA1D

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-- The ordering of the three axes in the chart. -/
def responseAxisEquiv : PauliAxis ≃ Fin 3 where
  toFun := responsePauliIndex
  invFun := ![.X, .Y, .Z]
  left_inv a := by cases a <;> rfl
  right_inv a := by fin_cases a <;> rfl

/-- The ordering of the nine two-site coefficients in the chart. -/
def responseAxisPairEquiv : PauliAxis × PauliAxis ≃ Fin 9 :=
  (responseAxisEquiv.prodCongr responseAxisEquiv).trans finProdFinEquiv

theorem responseChartPauliPair_axes (a b : PauliAxis) :
    responseChartPauliPair (responseAxisPairEquiv (a, b)) =
      ((responseAxisEquiv a).succ, (responseAxisEquiv b).succ) := by
  cases a <;> cases b <;> rfl

theorem responseSinglePauli_axis (a : PauliAxis) :
    responseSinglePauli (responseAxisEquiv a).succ = pauliMat a := by
  rw [responseSinglePauli_values]
  cases a <;> rfl

/-- Read the diagonal exchange from the XYZ input as chart coefficients. -/
def referenceXYZInteractions {m : ℕ} (H : XYZChain (m + 1)) (e : Fin m) (r : Fin 9) : ℝ :=
  let (a, b) := responseAxisPairEquiv.symm r
  if a = b then H.exchange e a else 0

/-- Collect the three single-site terms of the XYZ input. -/
def referenceXYZLocalTerms {m : ℕ} (H : XYZChain (m + 1)) (i : Fin (m + 1)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ a : PauliAxis, (H.field i a : ℂ) • pauliMat a

theorem referenceXYZInteractions_norm_le {m : ℕ} (H : XYZChain (m + 1))
    (hH : ∀ e a, |H.exchange e a| ≤ 1) (e : Fin m) :
    ‖referenceXYZInteractions H e‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  intro r
  rw [Real.norm_eq_abs]
  rcases h : responseAxisPairEquiv.symm r with ⟨a, b⟩
  unfold referenceXYZInteractions
  rw [h]
  by_cases hab : a = b
  · simpa only [if_pos hab] using hH e a
  · simp [hab]

theorem referenceXYZLocalTerms_isHermitian {m : ℕ} (H : XYZChain (m + 1)) (i : Fin (m + 1)) :
    (referenceXYZLocalTerms H i).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro x y
  simp only [referenceXYZLocalTerms, Matrix.sum_apply, star_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact ((pauliMat_isHermitian a).smul (Complex.conj_ofReal _)).apply x y

theorem referenceXYZLocalTerms_norm_le {m : ℕ} (H : XYZChain (m + 1))
    (hH : ∀ i a, |H.field i a| ≤ 1) (i : Fin (m + 1)) :
    ‖referenceXYZLocalTerms H i‖ ≤ 3 := by
  unfold referenceXYZLocalTerms
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : PauliAxis, (1 : ℝ) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) (responsePauli_norm_le_one a)).trans (hH i a)
    _ = _ := by rw [coreSumPauliAxes]; norm_num

theorem referenceLogical_reindex_chartBond {m : ℕ} (e : Fin m) (a b : PauliAxis) :
    Matrix.reindex (referenceLogicalSpinCoordinates m) (referenceLogicalSpinCoordinates m)
      (referenceEdgeLogicalLift e (responsePauliProduct (responseChartPauliPair (responseAxisPairEquiv (a, b))))) =
      embedBond (n := m + 1) e (pauliMat a ⊗ₖ pauliMat b) := by
  rw [responseChartPauliPair_axes, responsePauliProduct_matrix, responseSinglePauli_axis,
    responseSinglePauli_axis, referenceEdgeLogicalLift_pair]
  exact referenceLogical_reindex_liftBond e _

/-- The calibrated logical Hamiltonian is exactly the source XYZ matrix in its spin coordinates. -/
theorem referenceLogicalHamiltonian_xyz {m : ℕ} (H : XYZChain (m + 1)) (hScalar : H.scalar = 0) :
    Matrix.reindex (referenceLogicalSpinCoordinates m) (referenceLogicalSpinCoordinates m)
      (referenceLogicalHamiltonian (referenceXYZInteractions H) (referenceXYZLocalTerms H)) =
      referenceSpinMatrix H := by
  let C := Matrix.reindexLinearEquiv ℂ ℂ (referenceLogicalSpinCoordinates m) (referenceLogicalSpinCoordinates m)
  let J := referenceXYZInteractions H
  let K := referenceXYZLocalTerms H
  change C (referenceLogicalHamiltonian J K) = _
  unfold referenceLogicalHamiltonian
  rw [map_add, map_sum, map_sum]
  unfold referenceSpinMatrix
  rw [hScalar, Complex.ofReal_zero, zero_smul, zero_add]
  congr 1
  · refine Finset.sum_congr rfl fun e _ => ?_
    simp only [map_sum, map_smul]
    rw [← Fintype.sum_equiv responseAxisPairEquiv _ _ (fun ab => rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hJ (b : PauliAxis) : J e (responseAxisPairEquiv (a, b)) =
        if a = b then H.exchange e a else 0 := by
      dsimp only [J, referenceXYZInteractions]
      rw [Equiv.symm_apply_apply]
    simp only [hJ, C, Matrix.reindexLinearEquiv_apply, referenceLogical_reindex_chartBond, apply_ite Complex.ofReal,
      Complex.ofReal_zero, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hLift :
        referenceLogicalFieldLift i (K i) =
          ∑ a : PauliAxis, (H.field i a : ℂ) • referenceLogicalFieldLift i (pauliMat a) := by
      ext x y : 1
      simp only [K, referenceXYZLocalTerms, referenceLogicalFieldLift, liftSite_apply_spectators,
        Matrix.sum_apply, Matrix.smul_apply]
      by_cases h : ∀ j : {k : ReferenceBlock m // k ≠ Sum.inl i}, x j = y j
      · simp only [if_pos h, Matrix.sum_apply, Matrix.smul_apply]
      · simp only [if_neg h, smul_zero, Finset.sum_const_zero]
    rw [hLift]
    simp only [map_sum, map_smul, C, Matrix.reindexLinearEquiv_apply, referenceLogicalFieldLift,
      referenceLogical_reindex_liftSite]

theorem referenceLogicalHamiltonian_xyz_energy {m : ℕ} (H : XYZChain (m + 1)) (hScalar : H.scalar = 0) :
    Emin (referenceLogicalHamiltonian (referenceXYZInteractions H) (referenceXYZLocalTerms H)) =
      Emin H.toMatrix := by
  rw [← emin_reindex (referenceLogicalSpinCoordinates m), referenceLogicalHamiltonian_xyz H hScalar,
    referenceSpinMatrix_eq_submatrix]
  exact emin_reindex (spinBasis 2 (m + 1)).symm H.toMatrix

end

end QMA1D

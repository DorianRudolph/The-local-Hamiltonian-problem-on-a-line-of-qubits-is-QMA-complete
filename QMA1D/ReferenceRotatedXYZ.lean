import QMA1D.ReferenceSourceXYZ
import QMA1D.LogicalPauliRotation
import QMA1D.EncodedBlockCoordinates
import QMA1D.SitePairPullback

/-! The fixed logical rotation of a general nearest-neighbor XYZ input. -/

namespace QMA1D

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- Rotate every bond of the input in the common logical frame. -/
def referenceRotatedXYZInteractions {m : ℕ} (H : XYZChain (m + 1)) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (e : Fin m) (r : Fin 9) : ℝ :=
  let (a, b) := responseAxisPairEquiv.symm r
  ∑ k : PauliAxis, H.exchange e k * logicalPauliRotation U a k * logicalPauliRotation U b k

/-- The source fields in the same fixed logical frame. -/
def referenceRotatedXYZLocalTerms {m : ℕ} (H : XYZChain (m + 1)) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (i : Fin (m + 1)) : Matrix (Fin 2) (Fin 2) ℂ :=
  matrixPullback Uᴴ (referenceXYZLocalTerms H i)

theorem referenceRotatedXYZInteractions_norm_le {m : ℕ} (H : XYZChain (m + 1))
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ * U = 1) (hH : ∀ e a, |H.exchange e a| ≤ 1) (e : Fin m) :
    ‖referenceRotatedXYZInteractions H U e‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  intro r
  rw [Real.norm_eq_abs]
  rcases h : responseAxisPairEquiv.symm r with ⟨a, b⟩
  unfold referenceRotatedXYZInteractions
  rw [h]
  exact logicalPauliRotation_exchange_bound U hU (H.exchange e) (hH e) a b

theorem referenceRotatedXYZLocalTerms_isHermitian {m : ℕ} (H : XYZChain (m + 1))
    (U : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin (m + 1)) :
    (referenceRotatedXYZLocalTerms H U i).IsHermitian :=
  matrixPullback_isHermitian Uᴴ (referenceXYZLocalTerms_isHermitian H i)

theorem referenceRotatedXYZLocalTerms_norm_le {m : ℕ} (H : XYZChain (m + 1))
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ * U = 1) (hH : ∀ i a, |H.field i a| ≤ 1) (i : Fin (m + 1)) :
    ‖referenceRotatedXYZLocalTerms H U i‖ ≤ 3 := by
  have hU₀ : (Uᴴ)ᴴ * Uᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hU
  have hU₁ : Uᴴ * (Uᴴ)ᴴ = 1 := by simpa only [Matrix.conjTranspose_conjTranspose] using hU
  unfold referenceRotatedXYZLocalTerms
  exact (matrixPullback_norm_le_of_unitary Uᴴ (referenceXYZLocalTerms H i) hU₀ hU₁).trans
    (referenceXYZLocalTerms_norm_le H hH i)

set_option maxHeartbeats 2600000 in
private theorem rotatedExchange_expansion (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ * U = 1)
    (J : PauliAxis → ℝ) :
    (∑ k : PauliAxis, (J k : ℂ) • (rotatedLogicalPauli U k ⊗ₖ rotatedLogicalPauli U k)) =
      ∑ a : PauliAxis, ∑ b : PauliAxis, ((∑ k : PauliAxis,
        J k * logicalPauliRotation U a k * logicalPauliRotation U b k : ℝ) : ℂ) • (pauliMat a ⊗ₖ pauliMat b) := by
  let R := logicalPauliRotation U
  let P (a b : PauliAxis) := pauliMat a ⊗ₖ pauliMat b
  let F (k a b : PauliAxis) := ((J k * R a k * R b k : ℝ) : ℂ) • P a b
  let T := Matrix.kroneckerMapBilinear (Algebra.lmul ℂ ℂ).toLinearMap
    (l := Fin 2) (m := Fin 2) (n := Fin 2) (p := Fin 2)
  calc
    _ = ∑ k : PauliAxis, ∑ a : PauliAxis, ∑ b : PauliAxis, F k a b := by
      refine Finset.sum_congr rfl fun k _ => ?_
      let S : Matrix (Fin 2) (Fin 2) ℂ := ∑ a : PauliAxis, (R a k : ℂ) • pauliMat a
      have hApply (X : Matrix (Fin 2) (Fin 2) ℂ) :
          T S X = ∑ a : PauliAxis, (R a k : ℂ) • T (pauliMat a) X := by
        dsimp only [S]
        rw [LinearMap.map_sum₂ T]
        exact Finset.sum_congr rfl fun a _ => LinearMap.map_smul₂ T _ _ _
      have hEach (a : PauliAxis) :
          T (pauliMat a) S = ∑ b : PauliAxis, (R b k : ℂ) • T (pauliMat a) (pauliMat b) := by
        dsimp only [S]
        rw [map_sum]
        exact Finset.sum_congr rfl fun b _ => map_smul (T (pauliMat a)) _ _
      change (J k : ℂ) • T (rotatedLogicalPauli U k) (rotatedLogicalPauli U k) = _
      have hS : rotatedLogicalPauli U k = S := rotatedLogicalPauli_expansion U hU k
      rw [hS, hApply]
      simp only [hEach, Finset.smul_sum, smul_smul, F, P, Complex.ofReal_mul, T,
        Matrix.kroneckerMapBilinear_apply_apply, mul_assoc]
      rfl
    _ = ∑ a : PauliAxis, ∑ b : PauliAxis, ∑ k : PauliAxis, F k a b := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := by simp only [F, R, P, Complex.ofReal_sum, Finset.sum_smul]

private theorem referenceRotateBond {n : ℕ} (e : Fin (n - 1))
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ * U = 1)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    matrixPullback (siteTensor (fun _ : Fin n => Uᴴ)) (embedBond e (A ⊗ₖ B)) =
      embedBond e (matrixPullback Uᴴ A ⊗ₖ matrixPullback Uᴴ B) := by
  have he : bondLeft e ≠ bondRight e := by
    intro h
    have hh := congrArg Fin.val h
    change e.val = e.val + 1 at hh
    omega
  have hW : (Uᴴ)ᴴ * Uᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hU
  simp only [← liftSitePair_embedBond e he, matrixPullback_liftSitePair _ _ he _ (fun _ => hW),
    matrixPullback_kronecker]

private theorem referenceRotatedXYZBond_reindex {m : ℕ} (H : XYZChain (m + 1)) (e : Fin m)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ * U = 1) :
    Matrix.reindex (referenceLogicalSpinCoordinates m) (referenceLogicalSpinCoordinates m)
      (∑ a : Fin 9, (referenceRotatedXYZInteractions H U e a : ℂ) •
        referenceEdgeLogicalLift e (responsePauliProduct (responseChartPauliPair a))) =
    matrixPullback (siteTensor (fun _ : Fin (m + 1) => Uᴴ))
      (∑ a : PauliAxis, (H.exchange e a : ℂ) • embedBond (n := m + 1) e (pauliMat a ⊗ₖ pauliMat a)) := by
  let C := Matrix.reindexLinearEquiv ℂ ℂ (referenceLogicalSpinCoordinates m) (referenceLogicalSpinCoordinates m)
  let B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ →ₗ[ℂ] Matrix (SpinConfig 2 (m + 1)) (SpinConfig 2 (m + 1)) ℂ :=
    liftSitePairLinear (ι := fun _ : Fin (m + 1) => Fin 2)
      (bondLeft (n := m + 1) e) (bondRight (n := m + 1) e) (by
      intro he
      have h := congrArg Fin.val he
      change e.val = e.val + 1 at h
      omega)
  have hB (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : B A = embedBond (n := m + 1) e A :=
    liftSitePair_embedBond (n := m + 1) e _ A
  have hTerm (a : PauliAxis) :
      matrixPullback Uᴴ (pauliMat a) = rotatedLogicalPauli U a := by
    rw [matrixPullback_eq_mul, Matrix.conjTranspose_conjTranspose]
    rfl
  change C (∑ a : Fin 9, (referenceRotatedXYZInteractions H U e a : ℂ) •
    referenceEdgeLogicalLift e (responsePauliProduct (responseChartPauliPair a))) = _
  simp only [map_sum, map_smul, referenceRotateBond _ U hU, hTerm]
  rw [← Fintype.sum_equiv responseAxisPairEquiv _ _ (fun ab => rfl), Fintype.sum_prod_type]
  have hJ (a b : PauliAxis) : referenceRotatedXYZInteractions H U e (responseAxisPairEquiv (a, b)) =
      ∑ k : PauliAxis, H.exchange e k * logicalPauliRotation U a k * logicalPauliRotation U b k := by
    unfold referenceRotatedXYZInteractions
    rw [Equiv.symm_apply_apply]
  simp only [C, Matrix.coe_reindexLinearEquiv, referenceLogical_reindex_chartBond, hJ, ← hB]
  simp only [← map_smul, ← map_sum]
  exact congrArg B (rotatedExchange_expansion U hU (H.exchange e)).symm

/-- Reindex the programmed logical Hamiltonian to the common product rotation of the source. -/
theorem referenceLogicalHamiltonian_rotated_xyz {m : ℕ} (H : XYZChain (m + 1)) (hScalar : H.scalar = 0)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ * U = 1) :
    Matrix.reindex (referenceLogicalSpinCoordinates m) (referenceLogicalSpinCoordinates m)
      (referenceLogicalHamiltonian (referenceRotatedXYZInteractions H U) (referenceRotatedXYZLocalTerms H U)) =
    matrixPullback (siteTensor (fun _ : Fin (m + 1) => Uᴴ)) (referenceSpinMatrix H) := by
  let C := Matrix.reindexLinearEquiv ℂ ℂ (referenceLogicalSpinCoordinates m) (referenceLogicalSpinCoordinates m)
  let W := siteTensor (fun _ : Fin (m + 1) => Uᴴ)
  let A (e : Fin m) : ReferenceLogicalMatrix m :=
    ∑ a : Fin 9, (referenceRotatedXYZInteractions H U e a : ℂ) •
      referenceEdgeLogicalLift e (responsePauliProduct (responseChartPauliPair a))
  let B (i : Fin (m + 1)) : ReferenceLogicalMatrix m :=
    referenceLogicalFieldLift i (referenceRotatedXYZLocalTerms H U i)
  let A' (e : Fin m) :=
    ∑ a : PauliAxis, (H.exchange e a : ℂ) • embedBond (n := m + 1) e (pauliMat a ⊗ₖ pauliMat a)
  let B' (i : Fin (m + 1)) := ∑ a : PauliAxis, (H.field i a : ℂ) • embedSite i (pauliMat a)
  have hW : (Uᴴ)ᴴ * Uᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hU
  have hA : C (∑ e, A e) = matrixPullback W (∑ e, A' e) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    exact referenceRotatedXYZBond_reindex H e U hU
  have hB : C (∑ i, B i) = matrixPullback W (∑ i, B' i) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hF : B' i = embedSite i (referenceXYZLocalTerms H i) := by
      ext x y : 1
      simp only [B', ← liftSite_eq_embedSite, liftSite_apply_spectators, referenceXYZLocalTerms, Matrix.sum_apply,
        Matrix.smul_apply]
      split_ifs <;> simp
    rw [hF]
    have hSite : matrixPullback W (embedSite i (referenceXYZLocalTerms H i)) =
        embedSite i (referenceRotatedXYZLocalTerms H U i) := by
      have h := matrixPullback_liftSite (ι := fun _ : Fin (m + 1) => Fin 2)
        (κ := fun _ : Fin (m + 1) => Fin 2) (fun _ => Uᴴ) (fun _ => hW) i (referenceXYZLocalTerms H i)
      rwa [liftSite_eq_embedSite, liftSite_eq_embedSite] at h
    exact (referenceLogical_reindex_liftSite i _).trans hSite.symm
  change C ((∑ e, A e) + ∑ i, B i) =
    matrixPullback W ((H.scalar : ℂ) • 1 + (∑ e, A' e) + ∑ i, B' i)
  rw [hScalar, Complex.ofReal_zero, zero_smul, zero_add, map_add, map_add, hA, hB]

/-- The common logical rotation preserves the source ground energy. -/
theorem referenceLogicalHamiltonian_rotated_xyz_energy {m : ℕ} (H : XYZChain (m + 1)) (hScalar : H.scalar = 0)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ * U = 1) :
    Emin (referenceLogicalHamiltonian (referenceRotatedXYZInteractions H U) (referenceRotatedXYZLocalTerms H U)) =
      Emin H.toMatrix := by
  let W := siteTensor (fun _ : Fin (m + 1) => Uᴴ)
  have hW : Wᴴ * W = 1 := siteTensor_isometry _ (fun _ => by
    rw [Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp hU)
  rw [← emin_reindex (referenceLogicalSpinCoordinates m), referenceLogicalHamiltonian_rotated_xyz H hScalar U hU]
  change Emin (matrixPullback W (referenceSpinMatrix H)) = _
  rw [emin_isometric_coordinates W _ hW (mul_eq_one_comm.mp hW), referenceSpinMatrix_eq_submatrix]
  exact emin_reindex (spinBasis 2 (m + 1)).symm H.toMatrix

end

end QMA1D

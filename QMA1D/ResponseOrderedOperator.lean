import QMA1D.ResponsePhysicalOperator
import QMA1D.ReferenceChainXYZ
import QMA1D.SitePairPullback

/-! The response operator in the physical qubit order used by the sparse certificate. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

/-- The axis of each physical site's basis change. A Z frame is the identity. -/
def responseOrderedAxis : Fin (referenceChainLength 1) → PauliAxis :=
  ![.Z, .Z, .Z, .Z, .Z, .X, .X, .Y, .Y, .Z, .Z, .X, .X, .Z, .Z, .Z]

def responseOrderedLocalFrame (q : Fin (referenceChainLength 1)) : Matrix (Fin 2) (Fin 2) ℂ :=
  mediatorAxisFrame (responseOrderedAxis q)

private theorem responseOrderedLocalFrame_iso (q : Fin (referenceChainLength 1)) :
    (responseOrderedLocalFrame q)ᴴ * responseOrderedLocalFrame q = 1 :=
  mediatorAxisFrame_adjoint_mul _

private theorem responseBlockFrame_eq_tensor (b : ReferenceBlock 1) :
    responseBlockFrame b =
      siteTensor (fun q => responseOrderedLocalFrame (referencePhysicalPosition b q)) := by
  cases b with
  | inl c =>
      change (1 : Matrix (SpinConfig 2 3) (SpinConfig 2 3) ℂ) = _
      rw [← siteTensor_one]
      congr 1
      funext q
      fin_cases c <;> fin_cases q <;> rfl
  | inr e =>
      change responseMediatorFrame = _
      unfold responseMediatorFrame
      congr 1
      funext q
      fin_cases e
      fin_cases q <;> rfl

theorem responsePairFrame_in_physical_order :
    referenceOrderMatrix 1 responsePairFrame = siteTensor responseOrderedLocalFrame := by
  rw [referenceOrderMatrix_apply, responsePairFrame]
  ext x y
  simp only [Matrix.submatrix_apply, siteTensor_apply, responseBlockFrame_eq_tensor]
  change (∏ b : ReferenceBlock 1, ∏ q : Fin (referenceBlockLength b),
    responseOrderedLocalFrame (referencePhysicalPosition b q)
      (x (referencePhysicalPosition b q)) (y (referencePhysicalPosition b q))) = _
  rw [← Fintype.prod_sigma']
  exact (referencePhysicalSiteEquiv 1).prod_comp (fun j => responseOrderedLocalFrame j (x j) (y j))

private theorem responseOrderedFrame_one :
    matrixPullback (siteTensor responseOrderedLocalFrame) (1 : Matrix (SpinConfig 2 (referenceChainLength 1)) _ ℂ) = 1 := by
  change (siteTensor responseOrderedLocalFrame)ᴴ *
    (1 : Matrix (SpinConfig 2 (referenceChainLength 1)) (SpinConfig 2 (referenceChainLength 1)) ℂ) *
    siteTensor responseOrderedLocalFrame = 1
  rw [Matrix.mul_one]
  exact siteTensor_isometry _ responseOrderedLocalFrame_iso

/-- A Pauli matrix after rotation into the local vacuum frame. -/
def responseRotatedPauli (q : Fin (referenceChainLength 1)) (a : PauliAxis) : Matrix (Fin 2) (Fin 2) ℂ :=
  mediatorFramePauli (responseOrderedAxis q) a

private theorem response_pullback_field (q : Fin (referenceChainLength 1)) (a : PauliAxis) :
    matrixPullback (siteTensor responseOrderedLocalFrame) (embedSite q (pauliMat a)) =
      embedSite q (responseRotatedPauli q a) := by
  rw [← liftSite_eq_embedSite, matrixPullback_liftSite _ responseOrderedLocalFrame_iso,
    liftSite_eq_embedSite]
  exact congrArg (embedSite q) (mediatorAxisFrame_pauli _ _)

private theorem response_pullback_bond (e : Fin (referenceChainLength 1 - 1)) (a : PauliAxis) :
    matrixPullback (siteTensor responseOrderedLocalFrame)
      (embedBond e (pauliMat a ⊗ₖ pauliMat a)) =
      embedBond e (responseRotatedPauli (bondLeft e) a ⊗ₖ responseRotatedPauli (bondRight e) a) := by
  have h : bondLeft (n := referenceChainLength 1) e ≠ bondRight e := by
    intro he
    have hh := congrArg Fin.val he
    change e.val = e.val + 1 at hh
    omega
  rw [← liftSitePair_embedBond (d := 2) (n := referenceChainLength 1) e h,
    matrixPullback_liftSitePair _ _ h _ responseOrderedLocalFrame_iso,
    matrixPullback_kronecker, liftSitePair_embedBond (d := 2) (n := referenceChainLength 1) e h]
  unfold responseOrderedLocalFrame responseRotatedPauli
  simp only [mediatorAxisFrame_pauli]

/-- The rotated reference terms with the scalar written using the chosen core energy. -/
def responseOrderedOperator (e : ℝ) : Matrix (SpinConfig 2 (referenceChainLength 1)) (SpinConfig 2 (referenceChainLength 1)) ℂ :=
  ((15 - 2 * e : ℝ) : ℂ) • 1 +
    (∑ b : Fin (referenceChainLength 1 - 1), ∑ a : PauliAxis, ((referenceUnitXYZ 1).exchange b a : ℂ) •
      embedBond b (responseRotatedPauli (bondLeft b) a ⊗ₖ responseRotatedPauli (bondRight b) a)) +
    (∑ q : Fin (referenceChainLength 1), ∑ a : PauliAxis, ((referenceUnitXYZ 1).field q a : ℂ) •
      embedSite q (responseRotatedPauli q a))

private theorem referenceOrder_pullback (m : ℕ)
    (W A : Matrix (ReferenceChainState m) (ReferenceChainState m) ℂ) :
    referenceOrderMatrix m (matrixPullback W A) =
      matrixPullback (referenceOrderMatrix m W) (referenceOrderMatrix m A) :=
  (matrixPullback_reindex (referenceBlockConfig m).symm (referenceBlockConfig m).symm W A).symm

theorem responsePairHamiltonian_in_physical_order :
    referenceOrderMatrix 1 responsePairHamiltonian = responseOrderedOperator coreGroundLevel := by
  rw [responsePairHamiltonian, referenceOrder_pullback, responsePairFrame_in_physical_order]
  have hOrder : referenceOrderMatrix 1 (referenceChainH0 1) = referenceOrderedH0 1 := rfl
  rw [hOrder, referenceOrderedH0_eq_referenceUnit]
  have hZero : (referenceUnitXYZ 1).scalar = 0 := rfl
  have hUnit : referenceSpinMatrix (referenceUnitXYZ 1) =
      (∑ b : Fin (referenceChainLength 1 - 1), ∑ a : PauliAxis, ((referenceUnitXYZ 1).exchange b a : ℂ) •
        embedBond b (pauliMat a ⊗ₖ pauliMat a)) +
      (∑ q : Fin (referenceChainLength 1), ∑ a : PauliAxis, ((referenceUnitXYZ 1).field q a : ℂ) •
        embedSite q (pauliMat a)) := by
    simp only [referenceSpinMatrix, hZero, Complex.ofReal_zero, zero_smul, zero_add]
  rw [hUnit, map_add, map_add]
  simp only [map_sum, map_smul, responseOrderedFrame_one, response_pullback_bond, response_pullback_field]
  have hShift : referenceUnitShift 1 = 15 - 2 * coreGroundLevel := by
    norm_num [referenceUnitShift]
  rw [hShift, responseOrderedOperator]
  exact (add_comm _ _).trans (add_assoc _ _ _).symm

/-- Ordered spin coordinates of a non-vacuum row of the response operator. -/
def responseExcitedCoordinates (x : ResponseExcitedState) : SpinConfig 2 (referenceChainLength 1) :=
  (referenceBlockConfig 1).symm (responseExcitedEmbedding x)

private theorem response_submatrix_order {α β κ : Type*} (A : Matrix α α ℂ)
    (e : β ≃ α) (f : κ → α) :
    (A.submatrix e e).submatrix (e.symm ∘ f) (e.symm ∘ f) = A.submatrix f f := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.submatrix_apply, Function.comp_apply, Equiv.apply_symm_apply]

theorem responseDyadicHamiltonian_in_physical_order (e : ℝ) :
    responseDyadicHamiltonian e =
      (responseOrderedOperator e).submatrix responseExcitedCoordinates responseExcitedCoordinates := by
  have hBase : responseExcitedHamiltonian =
      (responseOrderedOperator coreGroundLevel).submatrix responseExcitedCoordinates
        responseExcitedCoordinates := by
    rw [← responsePairHamiltonian_in_physical_order, referenceOrderMatrix_apply]
    exact (response_submatrix_order responsePairHamiltonian (referenceBlockConfig 1)
      responseExcitedEmbedding).symm
  have hOne : (1 : Matrix (SpinConfig 2 (referenceChainLength 1)) (SpinConfig 2 (referenceChainLength 1)) ℂ).submatrix
      responseExcitedCoordinates responseExcitedCoordinates = 1 := by
    exact Matrix.submatrix_one_embedding
      ⟨responseExcitedCoordinates, (referenceBlockConfig 1).symm.injective.comp Subtype.val_injective⟩
  have hShift : responseOrderedOperator e =
      responseOrderedOperator coreGroundLevel + ((2 * (coreGroundLevel - e) : ℝ) : ℂ) • 1 := by
    simp only [responseOrderedOperator, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
    module
  rw [hShift, Matrix.submatrix_add, Matrix.submatrix_smul, responseDyadicHamiltonian, hBase]
  change _ = _ + ((2 * (coreGroundLevel - e) : ℝ) : ℂ) •
    (1 : Matrix (SpinConfig 2 (referenceChainLength 1)) (SpinConfig 2 (referenceChainLength 1)) ℂ).submatrix
      responseExcitedCoordinates responseExcitedCoordinates
  rw [hOne]

end
end QMA1D

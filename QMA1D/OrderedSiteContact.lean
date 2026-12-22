import QMA1D.PhysicalSiteContacts
import QMA1D.MediatorPathSupport

/-! Separate the one-block and two-block operators in a physical site contact. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

/-- Insertion of a two-block operator is linear in that operator. -/
def liftSitePairLinear {σ : Type*} [Fintype σ] [DecidableEq σ]
    {ι : σ → Type*} [∀ j, DecidableEq (ι j)] (a b : σ) (hab : a ≠ b) :
    Matrix (ι a × ι b) (ι a × ι b) ℂ →ₗ[ℂ] Matrix (∀ j, ι j) (∀ j, ι j) ℂ where
  toFun := liftSitePair a b hab
  map_add' A B := by
    ext x y
    simp only [liftSitePair_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c A := by
    ext x y
    simp only [liftSitePair_apply, Matrix.smul_apply, RingHom.id_apply, smul_ite, smul_zero]

theorem liftSitePair_tensor_one {σ : Type*} [Fintype σ] [DecidableEq σ]
    {ι : σ → Type*} [∀ j, DecidableEq (ι j)] (a b : σ) (hab : a ≠ b)
    (A : Matrix (ι a) (ι a) ℂ) :
    liftSitePair a b hab (A ⊗ₖ (1 : Matrix (ι b) (ι b) ℂ)) = liftSite a A := by
  ext x y
  have h : ((∀ j, j ≠ a → j ≠ b → x j = y j) ∧ x b = y b) ↔
      (∀ j : {j // j ≠ a}, x j = y j) := by
    constructor
    · rintro ⟨hs, hb⟩ ⟨j, hj⟩
      by_cases hjb : j = b
      · subst j
        exact hb
      · exact hs j hj hjb
    · intro hs
      exact ⟨fun j hj _ => hs ⟨j, hj⟩, hs ⟨b, hab.symm⟩⟩
  simp only [liftSitePair_apply, liftSite_apply_spectators, Matrix.kronecker_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ← ite_and, h]

theorem liftSitePair_one_tensor {σ : Type*} [Fintype σ] [DecidableEq σ]
    {ι : σ → Type*} [∀ j, DecidableEq (ι j)] (a b : σ) (hab : a ≠ b)
    (B : Matrix (ι b) (ι b) ℂ) :
    liftSitePair a b hab ((1 : Matrix (ι a) (ι a) ℂ) ⊗ₖ B) = liftSite b B := by
  have h : Matrix.reindex (Equiv.prodComm (ι a) (ι b)) (Equiv.prodComm (ι a) (ι b))
      ((1 : Matrix (ι a) (ι a) ℂ) ⊗ₖ B) = B ⊗ₖ (1 : Matrix (ι a) (ι a) ℂ) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    exact mul_comm _ _
  rw [← liftSitePair_swap, h, liftSitePair_tensor_one]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
/-- The physical square consists of two block-local penalties, two auxiliary
endpoint fields, and two matching-axis contact bonds. -/
theorem auxSitePhysicalSquareOne_expansion (p : Fin 7) (t : ℝ) :
    auxSitePhysicalSquareOne p t =
      (auxLongitudinalFields auxSiteSquareFields.1 auxSiteSquareFields.2 ⊗ₖ (1 : Matrix (Fin 128) _ ℂ)) +
      (t : ℂ) •
        (((2 : ℂ) • (physicalQubitOperator (0 : Fin 63) pauliX ⊗ₖ (1 : Matrix (Fin 128) _ ℂ)) +
          (5 / 4 : ℂ) • (physicalQubitOperator (0 : Fin 63) pauliX ⊗ₖ dataQubitPauli p .X)) +
         ((physicalQubitOperator (0 : Fin 63) pauliY ⊗ₖ (1 : Matrix (Fin 128) _ ℂ)) +
          (3 / 4 : ℂ) • (physicalQubitOperator (0 : Fin 63) pauliY ⊗ₖ dataQubitPauli p .Y))) +
      ((t ^ 2 : ℝ) : ℂ) • ((1 : Matrix (Fin (2 ^ 63)) _ ℂ) ⊗ₖ dataContactSquareChain.toMatrix) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  change
    (((1 : Matrix (Fin 128) (Fin 128) ℂ) ⊗ₖ
        auxLongitudinalFields (q := 63) auxSiteSquareFields.1 auxSiteSquareFields.2) +
      dataAuxBoundary p (0 : Fin 63) t +
      ((t ^ 2 : ℝ) : ℂ) • (dataContactSquareChain.toMatrix ⊗ₖ (1 : Matrix (Fin (2 ^ 63)) (Fin (2 ^ 63)) ℂ)) :
        Matrix (Fin 128 × Fin (2 ^ 63)) (Fin 128 × Fin (2 ^ 63)) ℂ)
      (k, i) (l, j) = _
  simp only [dataAuxBoundary, Matrix.add_apply, Matrix.smul_apply, Matrix.kronecker_apply, smul_eq_mul]
  ring

end
end QMA1D

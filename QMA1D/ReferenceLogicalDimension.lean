import QMA1D.ReferenceGroundEncoding
import QMA1D.ReferenceChainGeometry

/-! The reference chain has one logical qubit per core and no logical mediator labels. -/

namespace QMA1D

noncomputable section

/-- Drop the unique mediator labels and retain the chain of logical spin labels. -/
def referenceLogicalSpinCoordinates (m : ℕ) : ReferenceLogicalState m ≃ SpinConfig 2 (m + 1) where
  toFun x i := x (Sum.inl i)
  invFun x := fun
    | .inl i => x i
    | .inr _ => ()
  left_inv x := by
    funext j
    cases j
    · rfl
    · exact Subsingleton.elim _ _
  right_inv _ := rfl

theorem referenceLogicalState_card (m : ℕ) : Fintype.card (ReferenceLogicalState m) = 2^(m + 1) := by
  rw [Fintype.card_congr (referenceLogicalSpinCoordinates m)]
  simp [SpinConfig]

theorem referenceChainState_card (m : ℕ) :
    Fintype.card (ReferenceChainState m) = 2^(referenceChainLength m) := by
  rw [Fintype.card_congr (referenceBlockConfig m).symm]
  simp [SpinConfig]

theorem referenceLogicalState_card_lt_chainState (m : ℕ) :
    Fintype.card (ReferenceLogicalState m) < Fintype.card (ReferenceChainState m) := by
  rw [referenceLogicalState_card, referenceChainState_card]
  apply Nat.pow_lt_pow_right (by decide)
  unfold referenceChainLength
  omega

end

end QMA1D

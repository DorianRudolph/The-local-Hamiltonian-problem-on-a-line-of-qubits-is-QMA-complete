import QMA1D.ResponsePackedActionBound
import QMA1D.ResponseWitnessComputation
import QMA1D.ResponseResidualCapData

/-! Packed checks of rows of the supplied response witness. -/

namespace QMA1D

open Matrix

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- Apply the bare integer stencil to the packed witness, with one value per row. -/
noncomputable def responseStoredPackedAction (i : Fin 65472) : GaussianInt :=
  responseFastStencilMultiply responseStoredPackedWitness i ()

/-- Read one complex output from a packed stencil action. -/
def responsePackedActionDigit (a : GaussianInt) (j : Fin 24) : GaussianInt :=
  ⟨responseSignedUnpack responseWitnessRadius a.re j,
    responseSignedUnpack responseWitnessRadius a.im j⟩

theorem responseStoredPackedAction_digit (i : Fin 65472) (j : Fin 24) :
    responsePackedActionDigit (responseStoredPackedAction i) j =
      responseFastStencilMultiply responseStoredWitnessNumerator i j := by
  rw [responsePackedActionDigit, responseStoredPackedAction, responseStoredPackedWitness_eq]
  exact responseFastStencilMultiply_unpack _ _ _ _
    (fun k => (responseStoredWitness_action_digit_range i k).1)
    (fun k => (responseStoredWitness_action_digit_range i k).2)

/-- Use a cached packed action to evaluate one residual row. -/
noncomputable def responseResidualFromPackedAction (a : GaussianInt) (i : Fin 65472) (j : Fin 24) :
    GaussianInt :=
  (2 : GaussianInt)^62 * responseNumericalSourceNumerator i j -
    ((2 : GaussianInt)^256 * responsePackedActionDigit a j +
      (responseCertificateShiftNum : GaussianInt) * responseStoredWitnessNumerator i j)

theorem responseResidualFromPackedAction_correct (i : Fin 65472) (j : Fin 24) :
    responseResidualFromPackedAction (responseStoredPackedAction i) i j =
      responseComputedResidual responseStoredWitnessNumerator i j := by
  rw [responseResidualFromPackedAction, responseStoredPackedAction_digit]
  rfl

/-- Split the residual check into one packed sparse product and 24 digit checks per row. -/
theorem responseResidualBlockSquare_from_packed_action (b : Fin 1023) (a : Fin 64 → GaussianInt)
    (ha : ∀ k, responseStoredPackedAction (finProdFinEquiv (b, k)) = a k) :
    responseResidualBlockSquare (responseComputedResidual responseStoredWitnessNumerator) b =
      ∑ k : Fin 64, ∑ j : Fin 24,
        let z := responseResidualFromPackedAction (a k) (finProdFinEquiv (b, k)) j
        z.re^2 + z.im^2 := by
  unfold responseResidualBlockSquare
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← ha k, responseResidualFromPackedAction_correct]

end QMA1D

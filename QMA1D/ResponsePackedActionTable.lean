import QMA1D.ResponsePackedCheck

/-! Exact candidate packed actions for the stored witness. The definition uses
elaboration-time computation; the row equations are certified separately. -/

namespace QMA1D

-- Keep candidate integers in the kernel without emitting a native object of the table.
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private noncomputable def responseCandidateActionRows : Array (Array (Array GaussianInt)) :=
  deriveResponsePackedActions "../data/active_inverse_witness.bin"

/-- Candidate for the packed integer stencil output at the witness row. -/
noncomputable def responsePackedActionCandidate (i : Fin 65472) : GaussianInt :=
  let chunks := responseCandidateActionRows[i.val / 2048]!
  let rows := chunks[i.val / 64 % 32]!
  rows[i.val % 64]!

/-- The candidate gives the true packed stencil output on all 64 rows of a block. -/
def responsePackedActionBlockMatches (b : Fin 1023) : Prop :=
  ∀ k : Fin 64,
    responseStoredPackedAction (finProdFinEquiv (b, k)) =
      responsePackedActionCandidate (finProdFinEquiv (b, k))

noncomputable instance (b : Fin 1023) : Decidable (responsePackedActionBlockMatches b) := by
  unfold responsePackedActionBlockMatches
  infer_instance

/-- This finite check requires no stencil products once the packed row outputs are certified. -/
def responsePackedResidualCapMatches (b : Fin 1023) : Prop :=
  (∑ k : Fin 64, ∑ j : Fin 24,
    let i := finProdFinEquiv (b, k)
    let z := responseResidualFromPackedAction (responsePackedActionCandidate i) i j
    z.re^2 + z.im^2) ≤ responseStoredResidualCap b

noncomputable instance (b : Fin 1023) : Decidable (responsePackedResidualCapMatches b) := by
  unfold responsePackedResidualCapMatches
  infer_instance

theorem responsePackedResidualCapMatches_sound (b : Fin 1023)
    (hAction : responsePackedActionBlockMatches b) (hCap : responsePackedResidualCapMatches b) :
    responseResidualBlockSquare (responseComputedResidual responseStoredWitnessNumerator) b ≤
      responseStoredResidualCap b := by
  rw [responseResidualBlockSquare_from_packed_action b
    (fun k => responsePackedActionCandidate (finProdFinEquiv (b, k))) hAction]
  exact hCap

end QMA1D

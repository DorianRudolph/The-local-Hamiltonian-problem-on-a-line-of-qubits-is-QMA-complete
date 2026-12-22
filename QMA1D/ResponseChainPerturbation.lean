import QMA1D.ReferenceVacuumSectors
import QMA1D.ResponseMediatorFields

/-! Compression of the first-order physical fields in the reference chain. -/

namespace QMA1D

open Matrix

noncomputable section

/-- Put one response field on its mediator block and keep all other blocks fixed. -/
def referenceMediatorFieldLift {m : ℕ} (e : Fin m) (x : Fin 6 → ℂ) :
    Matrix (ReferenceChainState m) (ReferenceChainState m) ℂ :=
  liftSite (Sum.inr e) (responseMediatorFields x)

/-- The first-order perturbation of the reference chain. -/
def referenceMediatorPerturbation {m : ℕ} (x : Fin m → Fin 6 → ℂ) :
    Matrix (ReferenceChainState m) (ReferenceChainState m) ℂ :=
  ∑ e : Fin m, referenceMediatorFieldLift e (x e)

/-- All physical mediator fields together have zero ground-space block. -/
theorem referenceMediatorPerturbation_first_order_zero {m : ℕ} (x : Fin m → Fin 6 → ℂ) :
    referenceChainProjector m * referenceMediatorPerturbation x * referenceChainProjector m = 0 := by
  rw [referenceMediatorPerturbation, Matrix.mul_sum, Matrix.sum_mul]
  simp only [referenceMediatorFieldLift, referenceChain_mediator_first_order_zero,
    responseMediatorFields_vacuum_sandwich, Finset.sum_const_zero]

/-- Only same-edge terms survive in the quadratic compression of the physical fields. -/
theorem referenceMediatorPerturbation_second_order_sum {m : ℕ} (x : Fin m → Fin 6 → ℂ) :
    let P := referenceChainProjector m
    let R := referenceChainReducedResolvent m
    P * referenceMediatorPerturbation x * R * referenceMediatorPerturbation x * P =
      ∑ e : Fin m, P * referenceMediatorFieldLift e (x e) * R * referenceMediatorFieldLift e (x e) * P := by
  intro P R
  let F (e : Fin m) := referenceMediatorFieldLift e (x e)
  calc
    _ = ∑ e : Fin m, ∑ f : Fin m, P * F e * R * F f * P := by
      simp only [referenceMediatorPerturbation, Matrix.mul_sum, Matrix.sum_mul, F]
      exact Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun e _ => ?_
      exact Finset.sum_eq_single e (fun f _ hef =>
        referenceChain_mediator_cross_term_zero e f hef.symm _ _ (responseMediatorFields_vacuum_sandwich (x f)))
        (fun h => (h (Finset.mem_univ e)).elim)

end

end QMA1D

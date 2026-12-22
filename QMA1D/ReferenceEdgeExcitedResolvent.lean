import QMA1D.ReferenceEdgeProductEmbedding
import QMA1D.ResponseExcitedResolvent

/-! The global reduced resolvent on the physical response window of an arbitrary edge. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

abbrev ReferenceEdgeExcitedState {m : ℕ} (e : Fin m) :=
  ResponseExcitedState × ReferenceEdgeSpectatorState e

noncomputable instance {m : ℕ} (e : Fin m) : DecidableEq (ReferenceEdgeExcitedState e) :=
  Classical.decEq _

/-- Inject the pair's excited mediator sector and the spectator ground labels into the chain. -/
def referenceEdgeExcitedEncoding {m : ℕ} (e : Fin m) :
    Matrix (ReferenceChainState m) (ReferenceEdgeExcitedState e) ℂ :=
  referenceEdgeProductEncoding e * (responsePairExcitedCode ⊗ₖ 1)

theorem referenceEdgeExcitedEncoding_isometry {m : ℕ} (e : Fin m) :
    (referenceEdgeExcitedEncoding e)ᴴ * referenceEdgeExcitedEncoding e = 1 := by
  let J := referenceEdgeProductEncoding e
  let X := responsePairExcitedCode
  let I : Matrix (ReferenceEdgeSpectatorState e) (ReferenceEdgeSpectatorState e) ℂ := 1
  let K := X ⊗ₖ I
  change (J * K)ᴴ * (J * K) = 1
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ,
    show Jᴴ * J = 1 from referenceEdgeProductEncoding_isometry e, Matrix.one_mul]
  change (X ⊗ₖ I)ᴴ * (X ⊗ₖ I) = 1
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    show Iᴴ = 1 from Matrix.conjTranspose_one,
    Matrix.one_mul, show Xᴴ * X = 1 from responsePairExcitedCode_isometry, Matrix.one_kronecker_one]
  ext i j : 1
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem referenceEdgeExcitedEncoding_intertwines {m : ℕ} (e : Fin m) :
    referenceChainH0 m * referenceEdgeExcitedEncoding e =
      referenceEdgeExcitedEncoding e *
        (responseExcitedHamiltonian ⊗ₖ
          (1 : Matrix (ReferenceEdgeSpectatorState e) (ReferenceEdgeSpectatorState e) ℂ)) := by
  let I : Matrix (ReferenceEdgeSpectatorState e) (ReferenceEdgeSpectatorState e) ℂ := 1
  let J := referenceEdgeProductEncoding e
  let X := responsePairExcitedCode
  change referenceChainH0 m * (J * (X ⊗ₖ I)) =
    (J * (X ⊗ₖ I)) * (responseExcitedHamiltonian ⊗ₖ I)
  rw [← Matrix.mul_assoc, referenceEdgeProductEncoding_intertwines, Matrix.mul_assoc J, Matrix.mul_assoc J,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    show referenceChainH0 1 * X = X * responseExcitedHamiltonian from responsePairExcitedCode_intertwines]

private theorem responsePairExcitedCode_vacuum_zero :
    referenceMediatorVacuumAt (0 : Fin 1) * responsePairExcitedCode = 0 := by
  let X := responsePairExcitedCode
  have h : referenceMediatorVacuumAt (0 : Fin 1) = 1 - X * Xᴴ := by
    rw [responsePairExcitedCode_range, sub_sub_cancel]
  rw [h, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
    show Xᴴ * X = 1 from responsePairExcitedCode_isometry, Matrix.mul_one, sub_self]

theorem referenceEdgeExcitedEncoding_vacuum_zero {m : ℕ} (e : Fin m) :
    referenceMediatorVacuumAt e * referenceEdgeExcitedEncoding e = 0 := by
  let I : Matrix (ReferenceEdgeSpectatorState e) (ReferenceEdgeSpectatorState e) ℂ := 1
  let J := referenceEdgeProductEncoding e
  let X := responsePairExcitedCode
  have h : referenceMediatorVacuumAt e * J = J * (referenceMediatorVacuumAt (0 : Fin 1) ⊗ₖ I) :=
    referenceEdgeProductEncoding_liftMediator e referenceMediatorVacuum
  change referenceMediatorVacuumAt e * (J * (X ⊗ₖ I)) = 0
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc J, ← Matrix.mul_kronecker_mul,
    show referenceMediatorVacuumAt (0 : Fin 1) * X = 0 from responsePairExcitedCode_vacuum_zero,
    Matrix.zero_kronecker, Matrix.mul_zero]

theorem referenceEdgeExcitedEncoding_projector_zero {m : ℕ} (e : Fin m) :
    referenceChainProjector m * referenceEdgeExcitedEncoding e = 0 := by
  have h : referenceChainProjector m * referenceMediatorVacuumAt e = referenceChainProjector m :=
    (referenceMediatorVacuumAt_commute_projector e).eq.symm.trans (referenceMediatorVacuumAt_mul_projector e)
  calc
    _ = (referenceChainProjector m * referenceMediatorVacuumAt e) * referenceEdgeExcitedEncoding e := by rw [h]
    _ = _ := by
      rw [Matrix.mul_assoc, referenceEdgeExcitedEncoding_vacuum_zero, Matrix.mul_zero]

/-- On each excited edge window, the chain resolvent is the chart inverse tensored with identity. -/
theorem referenceEdgeExcitedEncoding_resolvent {m : ℕ} (e : Fin m) :
    referenceChainReducedResolvent m * referenceEdgeExcitedEncoding e =
      referenceEdgeExcitedEncoding e * (responseExcitedHamiltonian⁻¹ ⊗ₖ
        (1 : Matrix (ReferenceEdgeSpectatorState e) (ReferenceEdgeSpectatorState e) ℂ)) := by
  let D := responseExcitedHamiltonian
  let I : Matrix (ReferenceEdgeSpectatorState e) (ReferenceEdgeSpectatorState e) ℂ := 1
  have hD : D * D⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det D).1 responseExcitedHamiltonian_inverse.1)
  let B : Matrix (ReferenceEdgeExcitedState e) (ReferenceEdgeExcitedState e) ℂ := D ⊗ₖ I
  let C : Matrix (ReferenceEdgeExcitedState e) (ReferenceEdgeExcitedState e) ℂ := D⁻¹ ⊗ₖ I
  have hRight : B * C = 1 := by
    change (D ⊗ₖ I) * (D⁻¹ ⊗ₖ I) = _
    rw [← Matrix.mul_kronecker_mul, hD, show I * I = 1 by exact Matrix.one_mul _,
      Matrix.one_kronecker_one]
    ext i j : 1
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hU : IsUnit B := isUnit_iff_exists_inv.mpr ⟨C, hRight⟩
  have hInv : B⁻¹ = C := Matrix.inv_eq_right_inv hRight
  have hR := referenceChainReducedResolvent_mul_embed (referenceEdgeExcitedEncoding e)
    B (referenceEdgeExcitedEncoding_intertwines e)
    (referenceEdgeExcitedEncoding_projector_zero e) hU
  rw [hInv] at hR
  exact hR

end

end QMA1D

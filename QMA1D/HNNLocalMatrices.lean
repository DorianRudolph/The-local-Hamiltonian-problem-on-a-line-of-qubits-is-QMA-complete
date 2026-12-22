import QMA1D.HNNConfigurationRewrite
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! Local energy terms for the eight-state Hamiltonian, in the configuration basis. -/

namespace QMA1D

open Matrix

def HNNBasis.qubitContent : HNNBasis → Option Bool
  | .data b | .active b => some b
  | _ => none

abbrev HNNPairBasis := HNNBasis × HNNBasis

def hnnPairLabel (x : HNNPairBasis) : HNNPair := (x.1.label, x.2.label)

def hnnPairContent (x : HNNPairBasis) : List Bool :=
  x.1.qubitContent.toList ++ x.2.qubitContent.toList

theorem hnnPairContent_length (x : HNNPairBasis) :
    (hnnPairContent x).length = hnnPairQubits (hnnPairLabel x) := by
  rcases x with ⟨x,y⟩
  cases x <;> cases y <;> rfl

def hnnPairGateIndex (x : HNNPairBasis) : Fin 4 :=
  ⟨2*(x.1.qubitContent.getD false).toNat + (x.2.qubitContent.getD false).toNat, by
    cases x.1.qubitContent.getD false <;> cases x.2.qubitContent.getD false <;> decide⟩

/-- Two-site off-diagonal transition in the forward direction. Only rule 1 applies a gate. -/
noncomputable def hnnRuleTransition (r : HNNRule) (G : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix HNNPairBasis HNNPairBasis ℂ := fun y x =>
  if hnnPairLabel x = r.rewrite.fromPair ∧ hnnPairLabel y = r.rewrite.toPair then
    if r = .gate then G (hnnPairGateIndex y) (hnnPairGateIndex x)
    else if hnnPairContent y = hnnPairContent x then 1 else 0
  else 0

theorem hnnRuleTransition_preserves_qubit_count (r : HNNRule)
    (G : Matrix (Fin 4) (Fin 4) ℂ) (x y : HNNPairBasis)
    (h : hnnRuleTransition r G y x ≠ 0) : (hnnPairContent y).length = (hnnPairContent x).length := by
  have hl : hnnPairLabel x = r.rewrite.fromPair ∧ hnnPairLabel y = r.rewrite.toPair := by
    by_contra hn
    exact h (by simp [hnnRuleTransition, hn])
  rw [hnnPairContent_length, hnnPairContent_length, hl.1, hl.2, hnnRewrite_qubits]

noncomputable def hnnPropagationHop (r : HNNRule) (G : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix HNNPairBasis HNNPairBasis ℂ :=
  -(hnnRuleTransition r G + (hnnRuleTransition r G)ᴴ)

theorem hnnPropagationHop_hermitian (r : HNNRule) (G : Matrix (Fin 4) (Fin 4) ℂ) :
    (hnnPropagationHop r G).IsHermitian :=
  (Matrix.isHermitian_add_transpose_self _).neg

noncomputable def hnnLocalProjector {ι : Type*} [DecidableEq ι] (test : ι → Bool) : Matrix ι ι ℂ :=
  Matrix.diagonal fun x => if test x then 1 else 0

theorem hnnLocalProjector_hermitian {ι : Type*} [DecidableEq ι] (test : ι → Bool) :
    (hnnLocalProjector test).IsHermitian := by
  rw [hnnLocalProjector, Matrix.isHermitian_diagonal_iff]
  intro i
  cases test i <;> simp

noncomputable def hnnForbiddenPairProjector (pos : HNNBondPosition) :
    Matrix HNNPairBasis HNNPairBasis ℂ :=
  hnnLocalProjector fun x => !hnnAllowedPair pos (hnnPairLabel x)

noncomputable def hnnLeftPenaltyProjector : Matrix HNNBasis HNNBasis ℂ :=
  hnnLocalProjector fun x => !hnnLeftAllowed x.label

noncomputable def hnnRightPenaltyProjector : Matrix HNNBasis HNNBasis ℂ :=
  hnnLocalProjector fun x => !hnnRightAllowed x.label

noncomputable def hnnAncillaProjector (first : Bool) : Matrix HNNBasis HNNBasis ℂ :=
  hnnLocalProjector fun x => x == if first then .active true else .data true

noncomputable def hnnRejectProjector : Matrix HNNBasis HNNBasis ℂ :=
  hnnLocalProjector fun x => x == .active false

theorem hnnForbiddenPairProjector_zero_iff (pos : HNNBondPosition) (x : HNNPairBasis) :
    hnnForbiddenPairProjector pos x x = 0 ↔ hnnAllowedPair pos (hnnPairLabel x) = true := by
  rw [hnnForbiddenPairProjector, hnnLocalProjector, Matrix.diagonal_apply_eq]
  cases hnnAllowedPair pos (hnnPairLabel x) <;> simp

end QMA1D

import QMA1D.HNNLocalMatrices
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! Each allowed local transition is unitary between the corresponding data fibers. -/

namespace QMA1D

open Matrix

abbrev HNNPairFiber (p : HNNPair) := {x : HNNPairBasis // hnnPairLabel x=p}

private theorem hnnPairContent_from_to : ∀ (r : HNNRule) (x : HNNPairFiber r.rewrite.fromPair),
    ∃! y : HNNPairFiber r.rewrite.toPair, hnnPairContent y.val=hnnPairContent x.val := by
  simp only [ExistsUnique]
  decide +kernel

private theorem hnnPairContent_to_from : ∀ (r : HNNRule) (y : HNNPairFiber r.rewrite.toPair),
    ∃! x : HNNPairFiber r.rewrite.fromPair, hnnPairContent y.val=hnnPairContent x.val := by
  simp only [ExistsUnique]
  decide +kernel

noncomputable section

def hnnPairTransport (r : HNNRule) : HNNPairFiber r.rewrite.fromPair ≃ HNNPairFiber r.rewrite.toPair where
  toFun x := Classical.choose (hnnPairContent_from_to r x).exists
  invFun y := Classical.choose (hnnPairContent_to_from r y).exists
  left_inv x := by
    let y := Classical.choose (hnnPairContent_from_to r x).exists
    exact (hnnPairContent_to_from r y).unique
      (Classical.choose_spec (hnnPairContent_to_from r y).exists)
      (Classical.choose_spec (hnnPairContent_from_to r x).exists)
  right_inv y := by
    let x := Classical.choose (hnnPairContent_to_from r y).exists
    exact (hnnPairContent_from_to r x).unique
      (Classical.choose_spec (hnnPairContent_from_to r x).exists)
      (Classical.choose_spec (hnnPairContent_to_from r y).exists)

theorem hnnPairTransport_spec (r : HNNRule) (x : HNNPairFiber r.rewrite.fromPair)
    (y : HNNPairFiber r.rewrite.toPair) :
    y = hnnPairTransport r x ↔ hnnPairContent y.val=hnnPairContent x.val := by
  have h := Classical.choose_spec (hnnPairContent_from_to r x).exists
  constructor
  · intro hY
    rw [hY]
    exact h
  · intro hY
    exact (hnnPairContent_from_to r x).unique hY h

private def hnnGateLeftBit (i : Fin 4) : Bool := i.val/2==1
private def hnnGateRightBit (i : Fin 4) : Bool := i.val%2==1

def hnnGateSourceIndex : HNNPairFiber HNNRule.gate.rewrite.fromPair ≃ Fin 4 where
  toFun x := hnnPairGateIndex x.val
  invFun i := ⟨(.active (hnnGateLeftBit i),.data (hnnGateRightBit i)),rfl⟩
  left_inv := by decide
  right_inv := by decide

def hnnGateTargetIndex : HNNPairFiber HNNRule.gate.rewrite.toPair ≃ Fin 4 where
  toFun x := hnnPairGateIndex x.val
  invFun i := ⟨(.data (hnnGateLeftBit i),.active (hnnGateRightBit i)),rfl⟩
  left_inv := by decide
  right_inv := by decide

def hnnPairTransitionBlock (r : HNNRule) (G : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (HNNPairFiber r.rewrite.toPair) (HNNPairFiber r.rewrite.fromPair) ℂ :=
  (hnnRuleTransition r G).submatrix Subtype.val Subtype.val

theorem hnnPairTransitionBlock_gate (G : Matrix (Fin 4) (Fin 4) ℂ) :
    hnnPairTransitionBlock .gate G = G.submatrix hnnGateTargetIndex hnnGateSourceIndex := by
  ext i j : 1
  simp only [hnnPairTransitionBlock,Matrix.submatrix_apply,hnnRuleTransition,i.property,j.property,
    and_self,ite_true]
  rfl

theorem hnnPairTransitionBlock_move {r : HNNRule} (hr : r≠.gate) (G : Matrix (Fin 4) (Fin 4) ℂ) :
    hnnPairTransitionBlock r G = (1 : Matrix (HNNPairFiber r.rewrite.toPair) _ ℂ).submatrix id (hnnPairTransport r) := by
  ext i j : 1
  simp only [hnnPairTransitionBlock,Matrix.submatrix_apply,hnnRuleTransition,i.property,j.property,
    and_self,ite_true,hr,ite_false,Matrix.one_apply,id_eq,← hnnPairTransport_spec]

theorem hnnPairTransitionBlock_isometries (r : HNNRule) (G : Matrix (Fin 4) (Fin 4) ℂ) (hG : Gᴴ*G=1) :
    (hnnPairTransitionBlock r G)ᴴ * hnnPairTransitionBlock r G = 1 ∧
      hnnPairTransitionBlock r G * (hnnPairTransitionBlock r G)ᴴ = 1 := by
  by_cases hr : r=.gate
  · subst r
    rw [hnnPairTransitionBlock_gate, Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv,hG,mul_eq_one_comm.mp hG,Matrix.submatrix_one_equiv,Matrix.submatrix_one_equiv]
    exact ⟨rfl,rfl⟩
  · rw [hnnPairTransitionBlock_move hr,Matrix.conjTranspose_submatrix,Matrix.conjTranspose_one]
    constructor
    · change (1 : Matrix (HNNPairFiber r.rewrite.toPair) _ ℂ).submatrix (hnnPairTransport r) (Equiv.refl _) *
        (1 : Matrix (HNNPairFiber r.rewrite.toPair) _ ℂ).submatrix (Equiv.refl _) (hnnPairTransport r)=1
      rw [Matrix.submatrix_mul_equiv,Matrix.one_mul,Matrix.submatrix_one_equiv]
    · rw [Matrix.submatrix_mul_equiv,Matrix.one_mul,Matrix.submatrix_id_id]

end
end QMA1D

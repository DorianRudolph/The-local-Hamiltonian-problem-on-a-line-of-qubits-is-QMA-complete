import QMA1D.HNNHamiltonianEnergyTerms
import QMA1D.HNNPropagationEnergy

/-! The initialization and final measurement terms are diagonal in physical basis states. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000

def hnnViolatesInitialization {length : ℕ} (ancillas : ℕ) (x : HNNPhysicalBasis length) (i : Fin length) : Bool :=
  if i.val%2=0 ∧ i.val/2<ancillas then
    x i == (if i.val=0 then HNNBasis.active true else HNNBasis.data true)
  else false

def hnnInvalidAncillaCount {length : ℕ} (ancillas : ℕ) (x : HNNPhysicalBasis length) : ℕ :=
  ∑ i, (hnnViolatesInitialization ancillas x i).toNat

def hnnReadoutRejects {n : ℕ} (x : HNNPhysicalBasis (n+2)) : Bool :=
  x (Fin.last (n+1)) == HNNBasis.active false

noncomputable section

theorem hnnInitializationMatrix_diagonal (length ancillas : ℕ) :
    hnnInitializationMatrix length ancillas =
      Matrix.diagonal (fun x : HNNPhysicalBasis length => (hnnInvalidAncillaCount ancillas x : ℂ)) := by
  ext x y : 1
  simp only [hnnInitializationMatrix,hnnAncillaProjector,hnnPhysicalSiteLift_projector,Matrix.sum_apply]
  by_cases h : x=y
  · subst y
    simp only [Matrix.diagonal_apply_eq,hnnInvalidAncillaCount,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hI : i.val%2=0 ∧ i.val/2<ancillas
    · rw [ite_eq_left hI,Matrix.diagonal_apply_eq,hnnViolatesInitialization,ite_eq_left hI]
      have hBit (b : Bool) : (if b then (1:ℂ) else 0)=(b.toNat:ℂ) := by cases b <;> rfl
      by_cases h0 : i.val=0 <;> simpa only [h0,beq_iff_eq,ite_true,ite_false] using
        hBit (x i == if i.val=0 then HNNBasis.active true else HNNBasis.data true)
    · rw [ite_eq_right hI,hnnViolatesInitialization,ite_eq_right hI]
      rfl
  · rw [Matrix.diagonal_apply_ne _ h]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hI : i.val%2=0 ∧ i.val/2<ancillas
    · rw [ite_eq_left hI,Matrix.diagonal_apply_ne _ h]
    · rw [ite_eq_right hI]
      rfl

theorem hnnReadoutMatrix_diagonal (n : ℕ) :
    hnnReadoutMatrix n = Matrix.diagonal fun x => ((hnnReadoutRejects x).toNat : ℂ) := by
  rw [hnnReadoutMatrix,hnnRejectProjector,hnnPhysicalSiteLift_projector]
  have hBit (b : Bool) : (if b then (1:ℂ) else 0)=(b.toNat:ℂ) := by cases b <;> rfl
  exact congrArg Matrix.diagonal (funext fun x => hBit (hnnReadoutRejects x))

theorem hnnInvalidAncillaCount_one_le_of_violation {length ancillas : ℕ} {x : HNNPhysicalBasis length}
    (i : Fin length) (h : hnnViolatesInitialization ancillas x i) :
    1 ≤ hnnInvalidAncillaCount ancillas x := by
  have hCount : (hnnViolatesInitialization ancillas x i).toNat ≤ hnnInvalidAncillaCount ancillas x :=
    Finset.single_le_sum (f := fun j => (hnnViolatesInitialization ancillas x j).toNat)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  simpa only [h,Bool.toNat_true] using hCount

theorem hnnReadoutRejects_final_active {n : ℕ} (x : HNNPhysicalBasis (n+2))
    (h : hnnReadoutRejects x) : hnnPhysicalLabel x (n+2-1)=.active := by
  have hX : x (Fin.last (n+1))=.active false := of_decide_eq_true h
  have hL := hnnPhysicalLabel_in_range x (Fin.last (n+1))
  rw [hX] at hL
  exact hL

theorem hnnInitializationMatrix_rayleigh (length ancillas : ℕ) (v : HNNPhysicalBasis length → ℂ) :
    rayleigh (hnnInitializationMatrix length ancillas) v =
    ∑ x, (hnnInvalidAncillaCount ancillas x : ℝ) * Complex.normSq (v x) := by
  rw [hnnInitializationMatrix_diagonal]
  push_cast
  exact rayleigh_diagonal_real _ v

theorem hnnReadoutMatrix_rayleigh (n : ℕ) (v : HNNPhysicalBasis (n+2) → ℂ) :
    rayleigh (hnnReadoutMatrix n) v =
    ∑ x, ((hnnReadoutRejects x).toNat : ℝ) * Complex.normSq (v x) := by
  rw [hnnReadoutMatrix_diagonal]
  push_cast
  exact rayleigh_diagonal_real _ v

end
end QMA1D

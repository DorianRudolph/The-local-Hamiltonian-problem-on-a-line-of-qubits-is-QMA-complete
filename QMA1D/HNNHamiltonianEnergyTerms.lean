import QMA1D.HNNHamiltonianDecomposition

/-! Separate the forbidden-bond, propagation, initialization and readout weights. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

noncomputable section

def hnnInitializationMatrix (length ancillas : ℕ) :
    Matrix (HNNPhysicalBasis length) (HNNPhysicalBasis length) ℂ :=
  ∑ i : Fin length, if i.val%2=0 ∧ i.val/2<ancillas
    then liftSite (ι := fun _ => HNNBasis) i (hnnAncillaProjector (i.val==0)) else 0

def hnnReadoutMatrix (n : ℕ) : Matrix (HNNPhysicalBasis (n+2)) (HNNPhysicalBasis (n+2)) ℂ :=
  liftSite (ι := fun _ => HNNBasis) (Fin.last (n+1)) hnnRejectProjector

private theorem hnnPhysicalBondLift_smul {length : ℕ} (i : Fin (length-1)) (c : ℂ)
    (A : Matrix HNNPairBasis HNNPairBasis ℂ) :
    hnnPhysicalBondLift i (c • A)=c • hnnPhysicalBondLift i A := by
  ext x y : 1
  simp only [hnnPhysicalBondLift,liftSitePair_apply,Matrix.smul_apply]
  split <;> simp

private theorem hnnSiteLift_add {length : ℕ} (i : Fin length) (A B : Matrix HNNBasis HNNBasis ℂ) :
    liftSite (ι := fun _ => HNNBasis) i (A+B)=liftSite i A+liftSite i B := by
  ext x y : 1
  simp only [liftSite_apply_spectators,Matrix.add_apply]
  split <;> simp

private theorem hnnSiteLift_zero {length : ℕ} (i : Fin length) :
    liftSite (ι := fun _ => HNNBasis) i (0 : Matrix HNNBasis HNNBasis ℂ)=0 := by
  ext x y : 1
  simp only [liftSite_apply_spectators,Matrix.zero_apply,ite_self]

private theorem hnnLiftEndpoints_exact (n ancillas : ℕ) (Jpen Jin : ℝ) :
    (∑ i : Fin (n+2), liftSite (ι := fun _ => HNNBasis) i
      (hnnPhysicalSiteBlock (n+2) ancillas i.val Jpen Jin)) =
    (Jpen : ℂ) • (liftSite (ι := fun _ => HNNBasis) (0 : Fin (n+2)) hnnLeftPenaltyProjector +
      liftSite (ι := fun _ => HNNBasis) (Fin.last (n+1)) hnnRightPenaltyProjector) +
      (Jin : ℂ) • hnnInitializationMatrix (n+2) ancillas + hnnReadoutMatrix n := by
  have hL (i : Fin (n+2)) : (i.val=0) ↔ i=0 := by
    constructor
    · intro h
      exact Fin.ext h
    · intro h
      rw [h]
      rfl
  have hR (i : Fin (n+2)) : i.val+1=n+2 ↔ i=Fin.last (n+1) := by
    constructor
    · intro h
      apply Fin.ext
      change i.val=n+1
      omega
    · intro h
      rw [h]
      rfl
  have hLift (i : Fin (n+2)) (P : Prop) [Decidable P] (M : Matrix HNNBasis HNNBasis ℂ) :
      liftSite (ι := fun _ => HNNBasis) i (if P then M else 0) =
        if P then liftSite (ι := fun _ => HNNBasis) i M else 0 := by
    split <;> simp [*,hnnSiteLift_zero]
  have hScale (P : Prop) [Decidable P] (c : ℂ)
      (A : Matrix (HNNPhysicalBasis (n+2)) (HNNPhysicalBasis (n+2)) ℂ) :
      (if P then c • A else 0)=c • (if P then A else 0) := by
    split <;> simp [*]
  simp only [hnnPhysicalSiteBlock,hnnSiteLift_add,hLift,liftSite_smul,hL,hR,hnnInitializationMatrix,
    hnnReadoutMatrix,hScale,Finset.sum_add_distrib,← Finset.smul_sum]
  have hLeft : (∑ i : Fin (n+2), if i=0 then
      liftSite (ι := fun _ => HNNBasis) i hnnLeftPenaltyProjector else 0) =
      liftSite (ι := fun _ => HNNBasis) (0 : Fin (n+2)) hnnLeftPenaltyProjector := by simp
  have hRight :
      (∑ i : Fin (n+2), if i=Fin.last (n+1) then
        (Jpen : ℂ) • liftSite (ι := fun _ => HNNBasis) i hnnRightPenaltyProjector +
          liftSite (ι := fun _ => HNNBasis) i hnnRejectProjector else 0) =
      (Jpen : ℂ) • liftSite (ι := fun _ => HNNBasis) (Fin.last (n+1)) hnnRightPenaltyProjector +
        liftSite (ι := fun _ => HNNBasis) (Fin.last (n+1)) hnnRejectProjector := by simp
  rw [hLeft,hRight,smul_add]
  abel

theorem hnnPenaltyMatrix_local (width n : ℕ) :
    hnnPenaltyMatrix width (n+2) =
      (∑ e : Fin (n+1), hnnPhysicalBondLift e (hnnForbiddenPairProjector (hnnBondPosition width e.val))) +
      (liftSite (ι := fun _ => HNNBasis) (0 : Fin (n+2)) hnnLeftPenaltyProjector +
        liftSite (ι := fun _ => HNNBasis) (Fin.last (n+1)) hnnRightPenaltyProjector) := by
  have hBit (b : Bool) : (if b then (1:ℂ) else 0)=(b.toNat:ℂ) := by cases b <;> rfl
  ext x y : 1
  simp only [hnnPenaltyMatrix,hnnLeftPenaltyProjector,hnnRightPenaltyProjector,
    hnnForbiddenPairProjector,hnnPhysicalBondLift_projector,hnnPhysicalSiteLift_projector,Matrix.add_apply,
    Matrix.sum_apply]
  by_cases h : x=y
  · subst y
    simp only [Matrix.diagonal_apply_eq,hBit]
    rw [hnnPenaltyCount,Nat.cast_add,Nat.cast_add,Nat.cast_sum,← Fin.sum_univ_eq_sum_range]
    have hL := hnnPhysicalLabel_in_range x (0 : Fin (n+2))
    have hR := hnnPhysicalLabel_in_range x (Fin.last (n+1))
    change hnnPhysicalLabel x 0=(x 0).label at hL
    change hnnPhysicalLabel x (n+2-1)=(x (Fin.last (n+1))).label at hR
    rw [hL,hR,add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    have ha := hnnPhysicalLabel_in_range x (bondLeft e)
    have hb := hnnPhysicalLabel_in_range x (bondRight e)
    change hnnPhysicalLabel x e.val=(x (bondLeft e)).label at ha
    change hnnPhysicalLabel x (e.val+1)=(x (bondRight e)).label at hb
    rw [ha,hb]
    rfl
  · simp only [Matrix.diagonal_apply_ne _ h,Finset.sum_const_zero,add_zero]

theorem hnnRawHamiltonian_energyTerms (width ancillas n : ℕ) (Jpen Jprop Jin a b : ℝ) (hab : a<b)
    (gate : Fin (n+1) → Matrix (Fin 4) (Fin 4) ℂ) :
    (hnnRawHamiltonian width ancillas n Jpen Jprop Jin a b hab gate).toMatrix.submatrix
      (hnnPhysicalIndex (n+2)) (hnnPhysicalIndex (n+2)) =
      (Jpen : ℂ) • hnnPenaltyMatrix width (n+2) +
      ((Jprop : ℂ) • hnnPhysicalPropagationMatrix width (n+2) gate +
        (Jin : ℂ) • hnnInitializationMatrix (n+2) ancillas + hnnReadoutMatrix n) := by
  rw [hnnRawHamiltonian_terms,hnnLiftEndpoints_exact,hnnPenaltyMatrix_local,smul_add]
  simp only [hnnPhysicalBondBlock,hnnPhysicalBondLift_add,hnnPhysicalBondLift_smul,
    Finset.sum_add_distrib,← Finset.smul_sum]
  erw [hnnPhysicalPropagationMatrix_exact (width := width) (length := n+2) gate]
  simp only [smul_add]
  abel

end
end QMA1D

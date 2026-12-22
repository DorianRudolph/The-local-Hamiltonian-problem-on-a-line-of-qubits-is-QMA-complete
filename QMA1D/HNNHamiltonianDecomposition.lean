import QMA1D.HNNHamiltonianClockSupport
import QMA1D.SitePairPullback

/-! Expand the physical verifier Hamiltonian into its clock, ancilla, and output terms. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

noncomputable section

theorem hnnPhysicalBondLift_projector {length : ℕ} (e : Fin (length-1))
    (test : HNNPairBasis → Bool) :
    hnnPhysicalBondLift e (hnnLocalProjector test) = Matrix.diagonal fun x =>
      if test (x (bondLeft e),x (bondRight e)) then 1 else 0 := by
  ext x y : 1
  rw [hnnPhysicalBondLift,liftSitePair_apply]
  by_cases h : x=y
  · subst y
    simp [hnnLocalProjector]
  · rw [Matrix.diagonal_apply_ne _ h]
    by_cases hRest : ∀ j, j≠bondLeft e → j≠bondRight e → x j=y j
    · rw [ite_eq_left hRest,hnnLocalProjector,Matrix.diagonal_apply_ne]
      intro he
      apply h
      funext j
      by_cases hl : j=bondLeft e
      · subst j
        exact congrArg Prod.fst he
      · by_cases hr : j=bondRight e
        · subst j
          exact congrArg Prod.snd he
        · exact hRest j hl hr
    · rw [ite_eq_right hRest]

theorem hnnPhysicalSiteLift_projector {length : ℕ} (j : Fin length) (test : HNNBasis → Bool) :
    liftSite (ι := fun _ => HNNBasis) j (hnnLocalProjector test) = Matrix.diagonal fun x =>
      if test (x j) then 1 else 0 := by
  ext x y : 1
  rw [liftSite_apply_spectators]
  by_cases h : x=y
  · subst y
    simp [hnnLocalProjector]
  · rw [Matrix.diagonal_apply_ne _ h]
    split
    · rename_i hRest
      rw [hnnLocalProjector,Matrix.diagonal_apply_ne]
      intro hj
      apply h
      funext k
      by_cases hk : k=j
      · subst k
        exact hj
      · exact hRest ⟨k,hk⟩
    · rfl

theorem hnnPhysicalBondLift_add {length : ℕ} (i : Fin (length-1))
    (A B : Matrix HNNPairBasis HNNPairBasis ℂ) :
    hnnPhysicalBondLift i (A+B)=hnnPhysicalBondLift i A+hnnPhysicalBondLift i B := by
  ext x y : 1
  simp only [hnnPhysicalBondLift,liftSitePair_apply,Matrix.add_apply]
  split <;> simp

private theorem hnnPhysicalBondLift_neg {length : ℕ} (i : Fin (length-1))
    (A : Matrix HNNPairBasis HNNPairBasis ℂ) :
    hnnPhysicalBondLift i (-A)=-hnnPhysicalBondLift i A := by
  ext x y : 1
  simp only [hnnPhysicalBondLift,liftSitePair_apply,Matrix.neg_apply]
  split <;> simp

private theorem hnnPhysicalBondLift_adjoint {length : ℕ} (i : Fin (length-1))
    (A : Matrix HNNPairBasis HNNPairBasis ℂ) :
    hnnPhysicalBondLift i Aᴴ=(hnnPhysicalBondLift i A)ᴴ := by
  ext x y : 1
  simp only [hnnPhysicalBondLift,liftSitePair_apply,Matrix.conjTranspose_apply]
  by_cases h : ∀ j, j≠bondLeft i → j≠bondRight i → x j=y j
  · have h' : ∀ j, j≠bondLeft i → j≠bondRight i → y j=x j := fun j hl hr => (h j hl hr).symm
    simp only [ite_eq_left h,ite_eq_left h']
  · have h' : ¬ ∀ j, j≠bondLeft i → j≠bondRight i → y j=x j := fun hp => h fun j hl hr => (hp j hl hr).symm
    simp only [ite_eq_right h,ite_eq_right h',star_zero]

private theorem hnnPhysicalBondLift_sum {length : ℕ} (i : Fin (length-1)) {ι : Type*} (s : Finset ι)
    (A : ι → Matrix HNNPairBasis HNNPairBasis ℂ) :
    hnnPhysicalBondLift i (∑ j ∈ s, A j)=∑ j ∈ s, hnnPhysicalBondLift i (A j) := by
  ext x y : 1
  simp only [hnnPhysicalBondLift,liftSitePair_apply,Matrix.sum_apply]
  split <;> simp

theorem hnnPhysicalPropagationMatrix_exact {width length : ℕ}
    (gate : Fin (length-1) → Matrix (Fin 4) (Fin 4) ℂ) :
    (∑ i, hnnPhysicalBondLift i (hnnPropagationBondBlock width i.val (gate i))) =
      hnnPhysicalPropagationMatrix width length gate := by
  let forward (i : Fin (length-1)) (r : HNNRule) :=
    if r.atBond width i.val then hnnPhysicalForwardHop i r (gate i) else 0
  have hLocal (i : Fin (length-1)) (r : HNNRule) : hnnPhysicalBondLift i
      (if r.atBond width i.val then hnnPropagationHop r (gate i) else 0) =
      -(forward i r + (forward i r)ᴴ) := by
    by_cases h : r.atBond width i.val
    · simp [hnnPropagationHop,hnnPhysicalForwardHop,forward,h,hnnPhysicalBondLift_add,
        hnnPhysicalBondLift_neg,hnnPhysicalBondLift_adjoint]
    · ext x y : 1
      simp [hnnPhysicalBondLift,liftSitePair_apply,forward,h]
  have hDC (x : HNNPhysicalBasis length) :
      ∑ i : Fin (length-1), ((if hnnForwardDiagonalAt (hnnBondPosition width i.val) (hnnPairLabel
        (x (bondLeft i),x (bondRight i))) then 1 else 0 : ℂ) +
        (if hnnBackwardDiagonalAt (hnnBondPosition width i.val) (hnnPairLabel
        (x (bondLeft i),x (bondRight i))) then 1 else 0 : ℂ)) =
        ((hnnForwardDiagonalCount width length (hnnPhysicalLabel x)+
          hnnBackwardDiagonalCount width length (hnnPhysicalLabel x) : ℕ) : ℂ) := by
    rw [hnnForwardDiagonalCount,hnnBackwardDiagonalCount,← Fin.sum_univ_eq_sum_range,
      ← Fin.sum_univ_eq_sum_range,Nat.cast_add,Nat.cast_sum,Nat.cast_sum,Finset.sum_add_distrib]
    have hBit (b : Bool) : (if b then (1 : ℂ) else 0)=(b.toNat : ℂ) := by cases b <;> rfl
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _
    · change _ = ((hnnForwardDiagonalAt (hnnBondPosition width i.val)
        (hnnPhysicalLabel x (bondLeft i).val,hnnPhysicalLabel x (bondRight i).val)).toNat : ℂ)
      rw [hnnPhysicalLabel_in_range,hnnPhysicalLabel_in_range]
      simp only [hnnPairLabel]
      exact hBit _
    · change _ = ((hnnBackwardDiagonalAt (hnnBondPosition width i.val)
        (hnnPhysicalLabel x (bondLeft i).val,hnnPhysicalLabel x (bondRight i).val)).toNat : ℂ)
      rw [hnnPhysicalLabel_in_range,hnnPhysicalLabel_in_range]
      simp only [hnnPairLabel]
      exact hBit _
  simp only [hnnPropagationBondBlock,hnnPropagationDiagonalBlock,hnnPhysicalBondLift_add,
    hnnPhysicalBondLift_projector,hnnPhysicalBondLift_sum,hLocal,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  have hDiag :
      ((∑ i : Fin (length-1), Matrix.diagonal (fun x : HNNPhysicalBasis length =>
        if hnnForwardDiagonalAt (hnnBondPosition width i.val) (hnnPairLabel (x (bondLeft i),x (bondRight i)))
        then (1 : ℂ) else 0)) +
       (∑ i : Fin (length-1), Matrix.diagonal (fun x : HNNPhysicalBasis length =>
        if hnnBackwardDiagonalAt (hnnBondPosition width i.val) (hnnPairLabel (x (bondLeft i),x (bondRight i)))
        then (1 : ℂ) else 0))) =
      Matrix.diagonal fun x : HNNPhysicalBasis length =>
        ((hnnForwardDiagonalCount width length (hnnPhysicalLabel x)+
          hnnBackwardDiagonalCount width length (hnnPhysicalLabel x) : ℕ) : ℂ) := by
    ext x y : 1
    by_cases h : x=y
    · subst y
      simp only [Matrix.add_apply,Matrix.sum_apply,Matrix.diagonal_apply_eq]
      rw [← Finset.sum_add_distrib]
      exact hDC x
    · simp [h,Matrix.add_apply,Matrix.sum_apply,Matrix.diagonal_apply_ne]
  rw [hDiag,hnnPhysicalPropagationMatrix,hnnPhysicalForwardMatrix]
  simp only [Matrix.conjTranspose_sum,← Finset.sum_neg_distrib]
  rfl

def hnnPhysicalSpins (length : ℕ) : HNNPhysicalBasis length ≃ SpinConfig 8 length :=
  Equiv.piCongrRight fun _ => hnnBasisIndexEquiv

def hnnPhysicalIndex (length : ℕ) : HNNPhysicalBasis length ≃ Fin (8^length) :=
  (hnnPhysicalSpins length).trans (spinBasis 8 length)

private theorem hnnPhysicalSpins_bond {length : ℕ} (e : Fin (length-1))
    (M : Matrix HNNPairBasis HNNPairBasis ℂ) :
    (embedBond e (M.submatrix (hnnBasisIndexEquiv.symm.prodCongr hnnBasisIndexEquiv.symm)
      (hnnBasisIndexEquiv.symm.prodCongr hnnBasisIndexEquiv.symm))).submatrix
      (hnnPhysicalSpins length) (hnnPhysicalSpins length) = hnnPhysicalBondLift e M := by
  ext x y : 1
  have h : (∀ j ∉ ({bondLeft e,bondRight e} : Finset (Fin length)),
      hnnPhysicalSpins length x j=hnnPhysicalSpins length y j) ↔
      (∀ j, j≠bondLeft e → j≠bondRight e → x j=y j) := by
    simp [hnnPhysicalSpins,Finset.mem_insert,Finset.mem_singleton,not_or,and_imp,Equiv.apply_eq_iff_eq]
  rw [Matrix.submatrix_apply,hnnPhysicalBondLift,liftSitePair_apply]
  simp only [embedBond,localMatrix,Matrix.of_apply,h]
  split
  · simp only [Matrix.submatrix_apply,Equiv.prodCongr_apply,hnnPhysicalSpins,Equiv.piCongrRight_apply,
      Pi.map,Prod.map,Equiv.symm_apply_apply]
  · rfl

private theorem hnnPhysicalSpins_site {length : ℕ} (e : Fin length) (M : Matrix HNNBasis HNNBasis ℂ) :
    (embedSite e (M.submatrix hnnBasisIndexEquiv.symm hnnBasisIndexEquiv.symm)).submatrix
      (hnnPhysicalSpins length) (hnnPhysicalSpins length) = liftSite (ι := fun _ => HNNBasis) e M := by
  ext x y : 1
  have h : (∀ j ∉ ({e} : Finset (Fin length)), hnnPhysicalSpins length x j=hnnPhysicalSpins length y j) ↔
      ∀ j : {i : Fin length // i≠e}, x j.val=y j.val := by
    simp [hnnPhysicalSpins,Finset.mem_singleton,Subtype.forall,Equiv.apply_eq_iff_eq]
  rw [Matrix.submatrix_apply,liftSite_apply_spectators]
  simp only [embedSite,localMatrix,Matrix.of_apply,h]
  split
  · simp only [Matrix.submatrix_apply,hnnPhysicalSpins,Equiv.piCongrRight_apply,Pi.map,Equiv.symm_apply_apply]
  · rfl

theorem hnnRawHamiltonian_terms (width ancillas n : ℕ) (Jpen Jprop Jin a b : ℝ) (hab : a<b)
    (gate : Fin (n+1) → Matrix (Fin 4) (Fin 4) ℂ) :
    (hnnRawHamiltonian width ancillas n Jpen Jprop Jin a b hab gate).toMatrix.submatrix
      (hnnPhysicalIndex (n+2)) (hnnPhysicalIndex (n+2)) =
      (∑ e : Fin (n+1), hnnPhysicalBondLift e (hnnPhysicalBondBlock width e.val Jpen Jprop (gate e))) +
      ∑ i : Fin (n+2), liftSite (ι := fun _ => HNNBasis) i (hnnPhysicalSiteBlock (n+2) ancillas i.val Jpen Jin) := by
  let L (i : Fin (n+2)) := hnnHamiltonianSiteBlock (n+2) ancillas i.val Jpen Jin
  let B (i : Fin (n+1)) := hnnHamiltonianBondBlock width i.val Jpen Jprop (gate i)
  have hLocal (i : Fin (n+1)) :
      Matrix.reindex (finProdFinEquiv (m := 8) (n := 8)).symm (finProdFinEquiv (m := 8) (n := 8)).symm
        (hnnGroupedHamiltonianBlock width ancillas n Jpen Jprop Jin gate i) = hnnGroupSiteTerms L B i := by
    ext x y : 1
    simp [Matrix.reindex_apply,hnnGroupedHamiltonianBlock,L,B]
  have hSpin :
      (hnnRawHamiltonian width ancillas n Jpen Jprop Jin a b hab gate).toMatrix.submatrix
        (spinBasis 8 (n+2)) (spinBasis 8 (n+2)) =
        (∑ e : Fin (n+1), embedBond (n := n+2) e (B e)) + ∑ j : Fin (n+2), embedSite j (L j) := by
    rw [← hnnGroupSiteTerms_exact L B]
    ext x y : 1
    simp only [RawHNNBondInput.toMatrix,hnnRawHamiltonian,Matrix.submatrix_apply,hLocal]
    let M : Matrix (SpinConfig 8 (n+2)) (SpinConfig 8 (n+2)) ℂ :=
      ∑ e : Fin (n+1), embedBond e (hnnGroupSiteTerms L B e)
    change (Matrix.reindex (spinBasis 8 (n+2)) (spinBasis 8 (n+2)) M)
      (spinBasis 8 (n+2) x) (spinBasis 8 (n+2) y) = M x y
    rw [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  have hCoord : (hnnRawHamiltonian width ancillas n Jpen Jprop Jin a b hab gate).toMatrix.submatrix
        (hnnPhysicalIndex (n+2)) (hnnPhysicalIndex (n+2)) =
      ((hnnRawHamiltonian width ancillas n Jpen Jprop Jin a b hab gate).toMatrix.submatrix
        (spinBasis 8 (n+2)) (spinBasis 8 (n+2))).submatrix (hnnPhysicalSpins _) (hnnPhysicalSpins _) := by
    rfl
  rw [hCoord,hSpin,Matrix.submatrix_add]
  ext x y : 1
  change ((∑ e : Fin (n+1), embedBond (n := n+2) e (B e)) (hnnPhysicalSpins (n+2) x) (hnnPhysicalSpins (n+2) y)) +
    ((∑ j : Fin (n+2), embedSite j (L j)) (hnnPhysicalSpins (n+2) x) (hnnPhysicalSpins (n+2) y)) = _
  simp only [Matrix.add_apply,Matrix.sum_apply]
  apply congrArg₂ (·+·)
  · apply Finset.sum_congr rfl
    intro e _
    exact congrFun (congrFun (hnnPhysicalSpins_bond e (hnnPhysicalBondBlock width e.val Jpen Jprop (gate e))) x) y
  · apply Finset.sum_congr rfl
    intro j _
    exact congrFun (congrFun (hnnPhysicalSpins_site j (hnnPhysicalSiteBlock (n+2) ancillas j.val Jpen Jin)) x) y

end
end QMA1D

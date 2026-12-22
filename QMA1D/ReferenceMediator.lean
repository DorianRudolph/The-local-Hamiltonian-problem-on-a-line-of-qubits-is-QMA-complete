import QMA1D.MediatorReferenceTerms
import QMA1D.SitePair

/-! The ten-qubit interior reference mediator and its product vacuum. -/

namespace QMA1D

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

private theorem reference_liftPair_posSemidef {σ : Type*} [Fintype σ] [DecidableEq σ]
    {ι : σ → Type*} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (a b : σ) (hab : a ≠ b) {A : Matrix (ι a × ι b) (ι a × ι b) ℂ} (hA : A.PosSemidef) :
    (liftSitePair a b hab A).PosSemidef := by
  unfold liftSitePair liftSiteSupport
  simp only [Matrix.reindex_apply, Matrix.posSemidef_submatrix_equiv]
  exact (hA.submatrix (sitePairEquiv a b hab ι)).kronecker Matrix.PosSemidef.one

private theorem reference_liftPair_annihilates {σ : Type*} [Fintype σ] [DecidableEq σ]
    {ι : σ → Type*} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (a b : σ) (hab : a ≠ b) (P : ∀ j, Matrix (ι j) (ι j) ℂ)
    {A : Matrix (ι a × ι b) (ι a × ι b) ℂ} (hA : A * (P a ⊗ₖ P b) = 0) :
    liftSitePair a b hab A * siteTensor P = 0 := by
  rw [liftSitePair, liftSiteSupport, siteTensor_split (fun j => j = a ∨ j = b) P]
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [siteTensor_pair a b hab P]
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, hA]
  ext x y
  simp [Matrix.submatrix_apply, Matrix.kronecker_apply]

/-- The mediator pairs have the orientations Z, X, Y, Z, X. -/
def referencePairAxis (p : Fin 5) : PauliAxis := ![.Z, .X, .Y, .Z, .X] p

/-- Each pair assigns its orientation to both of its spins. -/
def referenceSiteAxis (q : Fin 10) : PauliAxis :=
  referencePairAxis ⟨q.val / 2, by have := q.isLt; omega⟩

private def referencePairBond (p : Fin 5) : Fin (10 - 1) :=
  ⟨2 * p.val, by have := p.isLt; omega⟩

private def referenceTurnBond (p : Fin 4) : Fin (10 - 1) :=
  ⟨2 * p.val + 1, by have := p.isLt; omega⟩

private theorem referencePair_positions (p : Fin 5) :
    referenceSiteAxis (bondLeft (referencePairBond p)) = referencePairAxis p ∧
      referenceSiteAxis (bondRight (referencePairBond p)) = referencePairAxis p := by
  fin_cases p <;> decide

private theorem referenceTurn_positions (p : Fin 4) :
    referenceSiteAxis (bondLeft (referenceTurnBond p)) = referencePairAxis p.castSucc ∧
      referenceSiteAxis (bondRight (referenceTurnBond p)) = referencePairAxis p.succ := by
  fin_cases p <;> decide

private theorem referenceMediatorBond_ne (e : Fin (10 - 1)) : bondLeft e ≠ bondRight e := by
  intro h
  have he := congrArg Fin.val h
  change e.val = e.val + 1 at he
  omega

/-- The interior mediator, with its endpoint pins reserved for the neighboring cores. -/
def referenceMediatorE : Matrix (SpinConfig 2 10) (SpinConfig 2 10) ℂ :=
  (∑ p : Fin 5, embedBond (referencePairBond p) referencePairPenalty) +
    ∑ p : Fin 4, embedBond (referenceTurnBond p) (referencePinnedTurn (referencePairAxis p.castSucc) (referencePairAxis p.succ))

/-- The product of the ten positive-axis projectors. -/
def referenceMediatorVacuum : Matrix (SpinConfig 2 10) (SpinConfig 2 10) ℂ :=
  siteTensor fun q => referencePlus (referenceSiteAxis q)

theorem referenceMediatorVacuum_adjoint_mul :
    referenceMediatorVacuumᴴ * referenceMediatorVacuum = referenceMediatorVacuum := by
  simp only [referenceMediatorVacuum, siteTensor_conjTranspose, siteTensor_mul, referenceAxisProjector_adjoint_mul]

theorem referenceMediatorVacuum_trace : referenceMediatorVacuum.trace = 1 := by
  have h (a : PauliAxis) : (referencePlus a).trace = 1 := by
    cases a <;> norm_num [referenceAxisProjector, Matrix.trace, Fin.sum_univ_two,
      pauliMat, pauliX, pauliY, pauliZ]
  calc
    _ = ∏ q : Fin 10, (referencePlus (referenceSiteAxis q)).trace := by
      simp only [referenceMediatorVacuum, Matrix.trace, Matrix.diag, siteTensor_apply]
      exact (Fintype.prod_sum (fun q i => referencePlus (referenceSiteAxis q) i i)).symm
    _ = _ := by simp only [h, Finset.prod_const_one]

theorem referenceMediatorE_posSemidef : referenceMediatorE.PosSemidef := by
  unfold referenceMediatorE
  apply Matrix.PosSemidef.add
  · apply Matrix.posSemidef_sum
    intro p _
    rw [← liftSitePair_embedBond (referencePairBond p) (referenceMediatorBond_ne _)]
    exact reference_liftPair_posSemidef _ _ _ referencePairPenalty_posSemidef
  · apply Matrix.posSemidef_sum
    intro p _
    rw [← liftSitePair_embedBond (referenceTurnBond p) (referenceMediatorBond_ne _)]
    exact reference_liftPair_posSemidef _ _ _ (referencePinnedTurn_posSemidef _ _)

theorem referenceMediatorE_annihilates_vacuum : referenceMediatorE * referenceMediatorVacuum = 0 := by
  unfold referenceMediatorE
  rw [Matrix.add_mul, Matrix.sum_mul, Matrix.sum_mul]
  have hPair (p : Fin 5) : embedBond (referencePairBond p) referencePairPenalty * referenceMediatorVacuum = 0 := by
    rw [← liftSitePair_embedBond (referencePairBond p) (referenceMediatorBond_ne _)]
    unfold referenceMediatorVacuum
    apply reference_liftPair_annihilates
    simpa only [(referencePair_positions p).1, (referencePair_positions p).2] using
      referencePairPenalty_vacuum (referencePairAxis p)
  have hTurn (p : Fin 4) : embedBond (referenceTurnBond p)
      (referencePinnedTurn (referencePairAxis p.castSucc) (referencePairAxis p.succ)) * referenceMediatorVacuum = 0 := by
    rw [← liftSitePair_embedBond (referenceTurnBond p) (referenceMediatorBond_ne _)]
    unfold referenceMediatorVacuum
    apply reference_liftPair_annihilates
    simpa only [(referenceTurn_positions p).1, (referenceTurn_positions p).2] using
      referencePinnedTurn_vacuum (referencePairAxis p.castSucc) (referencePairAxis p.succ)
  simp only [hPair, hTurn, Finset.sum_const_zero, add_zero]

end
end QMA1D

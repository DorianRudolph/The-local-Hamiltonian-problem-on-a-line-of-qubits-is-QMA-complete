import QMA1D.PathClifford
import QMA1D.PhysicalSiteContacts

/-! Ordered exchange terms at the physical data–auxiliary boundaries. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

/-- Rewrite number-operator fields as a scalar and single-qubit Z fields. -/
theorem auxLongitudinalFields_pauliZ {q : ℕ} (c₀ : ℝ) (c : Fin q → ℝ) :
    auxLongitudinalFields c₀ c =
      ((c₀ + ∑ p, c p / 2 : ℝ) : ℂ) • 1 +
        ∑ p, ((-(c p / 2) : ℝ) : ℂ) • physicalQubitOperator p pauliZ := by
  simp only [auxLongitudinalFields, physicalAuxNumber, qubitNumber_eq, map_smul,
    map_sub, physicalQubitOperator_one, smul_sub, smul_smul, Finset.sum_sub_distrib,
    Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_ofNat, add_smul, Finset.sum_smul, neg_smul, Finset.sum_neg_distrib,
    div_eq_mul_inv, one_mul]
  abel

abbrev pathAuxContactBlock {n : ℕ} (e : Fin (n - 1)) (side : Bool) : PathParentBlock n :=
  .inr (.inr (e, side))

abbrev pathDataContactBlock {n : ℕ} (e : Fin (n - 1)) (side : Bool) : PathParentBlock n :=
  .inl (pathContactSite e side)

private theorem pathDataAuxAdjacent {n : ℕ} (hn : 1 ≤ n) (e : Fin (n - 1)) (side : Bool) :
    let p := pathBlockQubit hn (pathAuxContactBlock e side) 0
    let q := pathBlockQubit hn (pathDataContactBlock e side) (pathContactDataSpin side)
    p.val + 1 = q.val ∨ q.val + 1 = p.val := by
  cases side
  · exact Or.inr (pathParentQubitEquiv_contacts hn e).1
  · exact Or.inl (pathParentQubitEquiv_contacts hn e).2.2.2

/-- The nearest-neighbor bond at the selected data–auxiliary interface. -/
def pathDataAuxBond {n : ℕ} (hn : 1 ≤ n) (e : Fin (n - 1)) (side : Bool) : Fin (nPath n - 1) :=
  pathAdjacentBond (pathBlockQubit hn (pathAuxContactBlock e side) 0)
    (pathBlockQubit hn (pathDataContactBlock e side) (pathContactDataSpin side))
    (pathDataAuxAdjacent hn e side)

theorem pathOrdered_dataAux_matchingBond {n : ℕ} (hn : 1 ≤ n) (e : Fin (n - 1)) (side : Bool)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.reindex (pathPhysicalSpinEquiv hn) (pathPhysicalSpinEquiv hn)
      (liftSitePair (ι := fun d : PathParentBlock n => Fin (2 ^ pathParentBlockLength d))
        (pathAuxContactBlock e side) (pathDataContactBlock e side) Sum.inr_ne_inl
        (physicalQubitOperator 0 A ⊗ₖ physicalQubitOperator (pathContactDataSpin side) A)) =
      embedBond (pathDataAuxBond hn e side) (A ⊗ₖ A) := by
  rw [pathOrdered_liftSitePair_qubitOperator]
  exact localMatrix_matching_eq_embedBond _ _ (pathDataAuxAdjacent hn e side) A

/-- Both sides of the data–auxiliary interface have the data site's Clifford rotation. -/
theorem pathQubitKind_dataAuxBond {n : ℕ} (hn : 1 ≤ n) (e : Fin (n - 1)) (side : Bool) :
    pathQubitKind hn (bondLeft (pathDataAuxBond hn e side)) = pathBlockKind (pathDataContactBlock e side) ∧
      pathQubitKind hn (bondRight (pathDataAuxBond hn e side)) = pathBlockKind (pathDataContactBlock e side) := by
  have ha : pathBlockKind (pathAuxContactBlock e side) = pathBlockKind (pathDataContactBlock e side) := rfl
  rcases pathAdjacentBond_endpoints (pathBlockQubit hn (pathAuxContactBlock e side) 0)
      (pathBlockQubit hn (pathDataContactBlock e side) (pathContactDataSpin side))
      (pathDataAuxAdjacent hn e side) with ⟨hl, hr⟩ | ⟨hl, hr⟩
  all_goals
    change bondLeft (pathDataAuxBond hn e side) = _ at hl
    change bondRight (pathDataAuxBond hn e side) = _ at hr
    rw [hl, hr]
    exact ⟨(pathQubitKind_apply hn _ _).trans (by exact ha),
      (pathQubitKind_apply hn _ _).trans (by exact ha)⟩

theorem pathCliffordConjugation_dataAuxBond {n : ℕ} (hn : 1 ≤ n) (e : Fin (n - 1))
    (side : Bool) (a : PauliAxis) :
    let b := (cliffordPerm (pathBlockKind (pathDataContactBlock e side)) a).axis
    pathCliffordConjugation (pathQubitKind hn) (embedBond (pathDataAuxBond hn e side) (pauliMat a ⊗ₖ pauliMat a)) =
      embedBond (pathDataAuxBond hn e side) (pauliMat b ⊗ₖ pauliMat b) := by
  obtain ⟨hl, hr⟩ := pathQubitKind_dataAuxBond hn e side
  simpa only [hl] using pathCliffordConjugation_matchingBond (pathQubitKind hn) (pathDataAuxBond hn e side)
    (hl.trans hr.symm) a

end
end QMA1D

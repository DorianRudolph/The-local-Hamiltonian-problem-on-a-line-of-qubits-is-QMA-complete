import QMA1D.XYZAssembly
import QMA1D.OrderedSiteContact

/-! Explicit rotated XYZ coefficients of the physical data–auxiliary site penalty. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

private theorem liftSitePair_contact_expansion {σ : Type*} [Fintype σ] [DecidableEq σ]
    {ι : σ → Type*} [∀ j, DecidableEq (ι j)] (aux data : σ) (hne : aux ≠ data)
    (Q AX AY : Matrix (ι aux) (ι aux) ℂ) (D DX DY : Matrix (ι data) (ι data) ℂ) (t : ℝ) :
    liftSitePair aux data hne
      ((Q ⊗ₖ 1) +
        (t : ℂ) • (((2 : ℂ) • (AX ⊗ₖ 1) + (5 / 4 : ℂ) • (AX ⊗ₖ DX)) +
          ((AY ⊗ₖ 1) + (3 / 4 : ℂ) • (AY ⊗ₖ DY))) +
        ((t ^ 2 : ℝ) : ℂ) • (1 ⊗ₖ D)) =
      liftSite aux Q +
        (t : ℂ) • (((2 : ℂ) • liftSite aux AX + (5 / 4 : ℂ) • liftSitePair aux data hne (AX ⊗ₖ DX)) +
          (liftSite aux AY + (3 / 4 : ℂ) • liftSitePair aux data hne (AY ⊗ₖ DY))) +
        ((t ^ 2 : ℝ) : ℂ) • liftSite data D := by
  let L := liftSitePairLinear (ι := ι) aux data hne
  have hL (A : Matrix (ι aux × ι data) (ι aux × ι data) ℂ) : L A = liftSitePair aux data hne A := rfl
  rw [← hL]
  simp only [map_add, map_smul]
  simp only [hL, liftSitePair_tensor_one, liftSitePair_one_tensor]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
private theorem pathPhysicalSiteContact_expansion {n : ℕ} (e : Fin (n - 1)) (side : Bool) (t : ℝ) :
    let ι := fun d : PathParentBlock n => Fin (2 ^ pathParentBlockLength d)
    let aux := pathAuxContactBlock e side
    let data := pathDataContactBlock e side
    let F (a : PauliAxis) := liftSite (ι := ι) aux (physicalQubitOperator 0 (pauliMat a))
    let J (a : PauliAxis) := liftSitePair (ι := ι) aux data Sum.inr_ne_inl
      (physicalQubitOperator 0 (pauliMat a) ⊗ₖ dataQubitPauli (pathContactDataSpin side) a)
    pathPhysicalSiteContact e side t =
      liftSite (ι := ι) aux (auxLongitudinalFields auxSiteSquareFields.1 auxSiteSquareFields.2) +
      (t : ℂ) • (((2 : ℂ) • F .X + (5 / 4 : ℂ) • J .X) + (F .Y + (3 / 4 : ℂ) • J .Y)) +
      ((t ^ 2 : ℝ) : ℂ) • liftSite (ι := ι) data dataContactSquareChain.toMatrix := by
  let ι := fun d : PathParentBlock n => Fin (2 ^ pathParentBlockLength d)
  let aux := pathAuxContactBlock e side
  let data := pathDataContactBlock e side
  let L := liftSitePair (ι := ι) aux data Sum.inr_ne_inl
  let p := pathContactDataSpin side
  have h := congrArg L (auxSitePhysicalSquareOne_expansion p t)
  exact h.trans (liftSitePair_contact_expansion (ι := ι) aux data Sum.inr_ne_inl
    (auxLongitudinalFields auxSiteSquareFields.1 auxSiteSquareFields.2)
    (physicalQubitOperator 0 pauliX) (physicalQubitOperator 0 pauliY) dataContactSquareChain.toMatrix
    (dataQubitPauli p .X) (dataQubitPauli p .Y) t)

private def pathRotatedDataAuxBondXYZ {n : ℕ} (hn : 1 ≤ n) (e : Fin (n - 1))
    (side : Bool) (a : PauliAxis) (J : ℝ) : XYZChain (nPath n) :=
  xyzChainBond (pathDataAuxBond hn e side) (cliffordPerm (pathBlockKind (pathDataContactBlock e side)) a).axis J

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
private theorem pathRotatedDataAuxBondXYZ_toMatrix {n : ℕ} (hn : 1 ≤ n) (e : Fin (n - 1))
    (side : Bool) (a : PauliAxis) (J : ℝ) :
    (pathRotatedDataAuxBondXYZ hn e side a J).toMatrix =
      pathRotatedPhysicalMatrix hn ((J : ℂ) •
        liftSitePair (ι := fun d : PathParentBlock n => Fin (2 ^ pathParentBlockLength d))
          (pathAuxContactBlock e side) (pathDataContactBlock e side) Sum.inr_ne_inl
          (physicalQubitOperator 0 (pauliMat a) ⊗ₖ dataQubitPauli (pathContactDataSpin side) a)) := by
  rw [pathRotatedDataAuxBondXYZ, xyzChainBond_toMatrix, pathRotatedPhysicalMatrix_apply]
  let eSpin := pathPhysicalSpinEquiv hn
  change _ = Matrix.reindex (spinBasis 2 (nPath n)) (spinBasis 2 (nPath n))
    (pathCliffordConjugation (pathQubitKind hn) (Matrix.reindexLinearEquiv ℂ ℂ eSpin eSpin
      ((J : ℂ) • liftSitePair (ι := fun d : PathParentBlock n => Fin (2 ^ pathParentBlockLength d))
        (pathAuxContactBlock e side) (pathDataContactBlock e side) Sum.inr_ne_inl
        (physicalQubitOperator 0 (pauliMat a) ⊗ₖ physicalQubitOperator (pathContactDataSpin side) (pauliMat a)))))
  simp only [map_smul, Matrix.coe_reindexLinearEquiv, eSpin]
  rw [pathOrdered_dataAux_matchingBond hn e side (pauliMat a), pathCliffordConjugation_dataAuxBond]

/-- Rotate and add the two block-local terms, two fields, and two bonds of a site contact. -/
def pathRotatedSiteContactXYZ {n : ℕ} (hn : 1 ≤ n) (e : Fin (n - 1)) (side : Bool) (t : ℝ) :
    XYZChain (nPath n) :=
  let aux := pathAuxContactBlock e side
  let data := pathDataContactBlock e side
  let F := pathRotatedFieldXYZ hn aux 0
  let J := pathRotatedDataAuxBondXYZ hn e side
  xyzChainAdd
    (xyzChainAdd (pathRotatedBlockXYZ hn aux (longitudinalXYZ auxSiteSquareFields))
      (xyzChainScale t
        (xyzChainAdd (xyzChainAdd (F .X 2) (J .X (5 / 4))) (xyzChainAdd (F .Y 1) (J .Y (3 / 4))))))
    (xyzChainScale (t ^ 2) (pathRotatedBlockXYZ hn data dataContactSquareChain))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem pathRotatedSiteContactXYZ_toMatrix {n : ℕ} (hn : 1 ≤ n) (e : Fin (n - 1)) (side : Bool) (t : ℝ) :
    (pathRotatedSiteContactXYZ hn e side t).toMatrix =
      pathRotatedPhysicalMatrix hn (pathPhysicalSiteContact e side t) := by
  rw [pathPhysicalSiteContact_expansion]
  simp only [pathRotatedSiteContactXYZ, xyzChainAdd_toMatrix, xyzChainScale_toMatrix,
    pathRotatedBlockXYZ_toMatrix, longitudinalXYZ_toMatrix, pathRotatedFieldXYZ_toMatrix,
    pathRotatedDataAuxBondXYZ_toMatrix, map_add, map_smul, Complex.ofReal_ofNat,
    Complex.ofReal_div, Complex.ofReal_one, one_smul]

/-- Gather the weighted site contacts over the whole qubit path. -/
def pathRotatedSitePenaltyXYZ {n : ℕ} (hn : 1 ≤ n) (t s : ℝ) : XYZChain (nPath n) :=
  xyzChainSum fun e : Fin (n - 1) × Bool =>
    let d := pathSiteDrive t s (pathContactSite e.1 e.2)
    xyzChainScale (1 / d ^ 127) (pathRotatedSiteContactXYZ hn e.1 e.2 d)

theorem pathRotatedSitePenaltyXYZ_toMatrix {n : ℕ} (hn : 1 ≤ n) (t s : ℝ) :
    (pathRotatedSitePenaltyXYZ hn t s).toMatrix =
      pathRotatedPhysicalMatrix hn (pathPhysicalSitePenalty n t s) := by
  simp only [pathRotatedSitePenaltyXYZ, xyzChainSum_toMatrix, xyzChainScale_toMatrix,
    pathRotatedSiteContactXYZ_toMatrix, pathPhysicalSitePenalty, map_sum, map_smul]

end
end QMA1D

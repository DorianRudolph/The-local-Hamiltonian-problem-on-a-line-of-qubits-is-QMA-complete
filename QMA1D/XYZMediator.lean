import QMA1D.XYZAssembly
import QMA1D.OrderedMediatorContact

/-! Rotated XYZ coefficients of the mediator drive and lookup-table fields. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

set_option exponentiation.threshold 8192

private abbrev PhysicalBlockIndex {n : ℕ} (b : PathParentBlock n) := Fin (2 ^ pathParentBlockLength b)

private def pathRotatedMediatorLeftXYZ {n : ℕ} (hn : 1 ≤ n) (e : Fin (n - 1)) : XYZChain (nPath n) :=
  xyzChainBond (pathMediatorLeftBond hn e) (if pathSiteIsOdd (bondLeft e) then .X else .Y) 1

private def pathRotatedMediatorRightXYZ {n : ℕ} (hn : 1 ≤ n) (e : Fin (n - 1)) : XYZChain (nPath n) :=
  xyzChainBond (pathMediatorRightBond hn e) (if pathSiteIsOdd (bondLeft e) then .Y else .X)
    (if pathSiteIsOdd (bondLeft e) then 1 else -1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
private theorem pathRotatedMediatorLeftXYZ_toMatrix {n : ℕ} (hn : 1 ≤ n) (e : Fin (n - 1)) :
    (pathRotatedMediatorLeftXYZ hn e).toMatrix =
      pathRotatedPhysicalMatrix hn
        (liftSitePair (ι := PhysicalBlockIndex) (pathAuxContactBlock e false) (pathMediatorBlock e) (by simp)
          (physicalQubitOperator (Fin.last 62) pauliZ ⊗ₖ physicalQubitOperator 0 pauliX)) := by
  have hl : bondLeft (pathMediatorLeftBond hn e) = pathBlockQubit hn (pathAuxContactBlock e false) (Fin.last 62) :=
    (pathMediatorLeftBond_endpoints hn e).1
  have hr : bondRight (pathMediatorLeftBond hn e) = pathBlockQubit hn (pathMediatorBlock e) 0 :=
    (pathMediatorLeftBond_endpoints hn e).2
  rw [pathRotatedMediatorLeftXYZ, xyzChainBond_toMatrix, pathRotatedPhysicalMatrix_apply,
    pathOrdered_liftSitePair_qubitOperator, ← hl, ← hr]
  change _ = Matrix.reindex (spinBasis 2 (nPath n)) (spinBasis 2 (nPath n))
    (pathCliffordConjugation (pathQubitKind hn) (embedBond (pathMediatorLeftBond hn e) (pauliZ ⊗ₖ pauliX)))
  rw [pathCliffordConjugation_mediatorLeft]
  cases h : pathSiteIsOdd (bondLeft e) <;> simp [h, pauliMat]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
private theorem pathRotatedMediatorRightXYZ_toMatrix {n : ℕ} (hn : 1 ≤ n) (e : Fin (n - 1)) :
    (pathRotatedMediatorRightXYZ hn e).toMatrix =
      pathRotatedPhysicalMatrix hn
        (liftSitePair (ι := PhysicalBlockIndex) (pathMediatorBlock e) (pathAuxContactBlock e true) (by simp)
          (physicalQubitOperator (Fin.last 4095) pauliY ⊗ₖ physicalQubitOperator (Fin.last 62) pauliZ)) := by
  have hl : bondLeft (pathMediatorRightBond hn e) = pathBlockQubit hn (pathMediatorBlock e) (Fin.last 4095) :=
    (pathMediatorRightBond_endpoints hn e).1
  have hr : bondRight (pathMediatorRightBond hn e) = pathBlockQubit hn (pathAuxContactBlock e true) (Fin.last 62) :=
    (pathMediatorRightBond_endpoints hn e).2
  rw [pathRotatedMediatorRightXYZ, xyzChainBond_toMatrix, pathRotatedPhysicalMatrix_apply,
    pathOrdered_liftSitePair_qubitOperator, ← hl, ← hr]
  change _ = Matrix.reindex (spinBasis 2 (nPath n)) (spinBasis 2 (nPath n))
    (pathCliffordConjugation (pathQubitKind hn) (embedBond (pathMediatorRightBond hn e) (pauliY ⊗ₖ pauliZ)))
  rw [pathCliffordConjugation_mediatorRight]
  cases h : pathSiteIsOdd (bondLeft e) <;> simp [h, pauliMat]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
private theorem pathPhysicalMediatorLift_cluster {n : ℕ} (e : Fin (n - 1)) (τ : ℝ)
    (left right : ℝ × (Fin 63 → ℝ)) (center : ℝ × (Fin medD → ℝ)) :
    pathPhysicalMediatorLift e (mediatorClusterOperator τ left right center) =
      liftSite (ι := PhysicalBlockIndex) (pathAuxContactBlock e false) (auxLongitudinalFields left.1 left.2) +
      liftSite (ι := PhysicalBlockIndex) (pathAuxContactBlock e true) (auxLongitudinalFields right.1 right.2) +
      liftSite (ι := PhysicalBlockIndex) (pathMediatorBlock e) (auxLongitudinalFields center.1 center.2) +
      (τ : ℂ) •
        ((2 : ℂ) • liftSite (ι := PhysicalBlockIndex) (pathMediatorBlock e) (physicalQubitOperator 0 pauliX) +
          liftSitePair (ι := PhysicalBlockIndex) (pathAuxContactBlock e false) (pathMediatorBlock e) (by simp)
            (physicalQubitOperator (Fin.last 62) pauliZ ⊗ₖ physicalQubitOperator 0 pauliX)) +
      ((τ * betaSep : ℝ) : ℂ) •
        ((2 : ℂ) • liftSite (ι := PhysicalBlockIndex) (pathMediatorBlock e)
            (physicalQubitOperator (Fin.last 4095) pauliY) +
          liftSitePair (ι := PhysicalBlockIndex) (pathMediatorBlock e) (pathAuxContactBlock e true) (by simp)
            (physicalQubitOperator (Fin.last 4095) pauliY ⊗ₖ physicalQubitOperator (Fin.last 62) pauliZ)) := by
  simp only [mediatorClusterOperator, auxFarAddressOperator, Matrix.add_kronecker, Matrix.kronecker_add,
    Matrix.smul_kronecker, Matrix.kronecker_smul, map_add, map_smul,
    pathPhysicalMediatorLift_left_pair, pathPhysicalMediatorLift_right_pair,
    liftSitePair_tensor_one, liftSitePair_one_tensor]
  rfl

/-- Rotate and gather the real scalar, longitudinal fields, and two couplings of a mediator sector. -/
def pathRotatedMediatorSectorXYZ {n : ℕ} (hn : 1 ≤ n) (e : Fin (n - 1)) (τ : ℝ)
    (left right : ℝ × (Fin 63 → ℝ)) (center : ℝ × (Fin medD → ℝ)) : XYZChain (nPath n) :=
  let m := pathMediatorBlock e
  xyzChainAdd
    (xyzChainAdd
      (xyzChainAdd
        (xyzChainAdd (pathRotatedBlockXYZ hn (pathAuxContactBlock e false) (longitudinalXYZ left))
          (pathRotatedBlockXYZ hn (pathAuxContactBlock e true) (longitudinalXYZ right)))
        (pathRotatedBlockXYZ hn m (longitudinalXYZ center)))
      (xyzChainScale τ (xyzChainAdd (pathRotatedFieldXYZ hn m 0 .X 2) (pathRotatedMediatorLeftXYZ hn e))))
    (xyzChainScale (τ * betaSep)
      (xyzChainAdd (pathRotatedFieldXYZ hn m (Fin.last 4095) .Y 2) (pathRotatedMediatorRightXYZ hn e)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem pathRotatedMediatorSectorXYZ_toMatrix {n : ℕ} (hn : 1 ≤ n) (e : Fin (n - 1)) (τ : ℝ)
    (left right : ℝ × (Fin 63 → ℝ)) (center : ℝ × (Fin medD → ℝ)) :
    (pathRotatedMediatorSectorXYZ hn e τ left right center).toMatrix =
      pathRotatedPhysicalMatrix hn (pathPhysicalMediatorLift e (mediatorClusterOperator τ left right center)) := by
  rw [pathPhysicalMediatorLift_cluster]
  simp only [pathRotatedMediatorSectorXYZ, xyzChainAdd_toMatrix, xyzChainScale_toMatrix,
    pathRotatedBlockXYZ_toMatrix, longitudinalXYZ_toMatrix, pathRotatedFieldXYZ_toMatrix,
    pathRotatedMediatorLeftXYZ_toMatrix, pathRotatedMediatorRightXYZ_toMatrix,
    map_add, map_smul, Complex.ofReal_ofNat, pauliMat]

/-- Sum the driven mediator sectors over the path. -/
def pathRotatedMediatorDriveXYZ {n : ℕ} (hn : 1 ≤ n) (τ : ℝ)
    (left right : ℝ × (Fin 63 → ℝ)) (center : ℝ × (Fin medD → ℝ)) : XYZChain (nPath n) :=
  xyzChainSum fun e : Fin (n - 1) => pathRotatedMediatorSectorXYZ hn e τ left right center

theorem pathRotatedMediatorDriveXYZ_toMatrix {n : ℕ} (hn : 1 ≤ n) (τ : ℝ)
    (left right : ℝ × (Fin 63 → ℝ)) (center : ℝ × (Fin medD → ℝ)) :
    (pathRotatedMediatorDriveXYZ hn τ left right center).toMatrix =
      pathRotatedPhysicalMatrix hn (pathPhysicalMediatorLifts (fun _ => mediatorClusterOperator τ left right center)) := by
  simp only [pathRotatedMediatorDriveXYZ, pathPhysicalMediatorLifts_sum, xyzChainSum_toMatrix,
    pathRotatedMediatorSectorXYZ_toMatrix, map_sum]

/-- Rotate the instance-dependent longitudinal readout of each mediator. -/
def pathRotatedMediatorReadoutXYZ {n : ℕ} (hn : 1 ≤ n) (τ : ℝ)
    (u : Fin (n - 1) → Fin medD → ℝ) : XYZChain (nPath n) :=
  xyzChainSum fun e : Fin (n - 1) =>
    pathRotatedBlockXYZ hn (pathMediatorBlock e) (longitudinalXYZ (mediatorPhysicalFields τ (u e)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem pathRotatedMediatorReadoutXYZ_toMatrix {n : ℕ} (hn : 1 ≤ n) (τ : ℝ)
    (u : Fin (n - 1) → Fin medD → ℝ) :
    (pathRotatedMediatorReadoutXYZ hn τ u).toMatrix =
      pathRotatedPhysicalMatrix hn (pathPhysicalMediatorLifts (fun e => mediatorPhysicalTable τ (u e))) := by
  simp only [pathRotatedMediatorReadoutXYZ, xyzChainSum_toMatrix, pathRotatedBlockXYZ_toMatrix,
    longitudinalXYZ_toMatrix, pathPhysicalMediatorLifts_sum, mediatorPhysicalTable, mediatorPhysicalControl,
    pathPhysicalMediatorLift_left_pair, liftSitePair_one_tensor, map_sum]

theorem pathRotatedMediatorReadoutXYZ_exchange {n : ℕ} (hn : 1 ≤ n) (τ : ℝ)
    (u : Fin (n - 1) → Fin medD → ℝ) (e : Fin (nPath n - 1)) (a : PauliAxis) :
    (pathRotatedMediatorReadoutXYZ hn τ u).exchange e a = 0 := by
  simp [pathRotatedMediatorReadoutXYZ, xyzChainSum, pathRotatedBlockXYZ, longitudinalXYZ, xyzChainOfTerms]

end
end QMA1D

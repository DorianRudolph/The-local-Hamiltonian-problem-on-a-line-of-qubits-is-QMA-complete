import QMA1D.XYZSitePenalty
import QMA1D.XYZMediator

/-! The complete physical XYZ chain before coefficient rounding. -/

namespace QMA1D

open Matrix

noncomputable section

/-- Assemble the parent penalty, mediator drive, site squares, and mediator readout. -/
def pathPhysicalXYZ {n : ℕ} (hn : 1 ≤ n) (Δp : ℕ) (t s τ : ℝ)
    (left right : ℝ × (Fin 63 → ℝ)) (center : ℝ × (Fin medD → ℝ))
    (u : Fin (n - 1) → Fin medD → ℝ) : XYZChain (nPath n) :=
  xyzChainAdd (xyzChainScale (Δp : ℝ) (pathRotatedParentXYZ hn))
    (xyzChainAdd (xyzChainScale (1 / τ ^ 8191) (pathRotatedMediatorDriveXYZ hn τ (τ ^ 2 • left) (τ ^ 2 • right) center))
      (xyzChainAdd (pathRotatedSitePenaltyXYZ hn t s) (pathRotatedMediatorReadoutXYZ hn τ u)))

/-- The coefficient table reproduces the entire ordered and rotated physical Hamiltonian. -/
theorem pathPhysicalXYZ_toMatrix {n : ℕ} (hn : 1 ≤ n) (Δp : ℕ) (t s τ : ℝ)
    (left right : ℝ × (Fin 63 → ℝ)) (center : ℝ × (Fin medD → ℝ))
    (u : Fin (n - 1) → Fin medD → ℝ) :
    (pathPhysicalXYZ hn Δp t s τ left right center u).toMatrix =
      pathRotatedPhysicalMatrix hn (pathPhysicalBlockHamiltonian Δp t s τ left right center u) := by
  simp only [pathPhysicalXYZ, xyzChainAdd_toMatrix, xyzChainScale_toMatrix,
    pathRotatedParentXYZ_toMatrix, pathRotatedMediatorDriveXYZ_toMatrix,
    pathRotatedSitePenaltyXYZ_toMatrix, pathRotatedMediatorReadoutXYZ_toMatrix,
    pathPhysicalBlockHamiltonian, pathPhysicalPerturbation, map_add, map_smul]

theorem pathPhysicalXYZ_energy {n : ℕ} (hn : 1 ≤ n) (Δp : ℕ) (t s τ : ℝ)
    (left right : ℝ × (Fin 63 → ℝ)) (center : ℝ × (Fin medD → ℝ))
    (u : Fin (n - 1) → Fin medD → ℝ) :
    Emin (pathPhysicalXYZ hn Δp t s τ left right center u).toMatrix =
      Emin (pathPhysicalBlockHamiltonian Δp t s τ left right center u) := by
  rw [pathPhysicalXYZ_toMatrix, pathRotatedPhysicalMatrix_energy]

/-- At fixed scales the only instance-dependent terms are the mediator readout. -/
theorem pathPhysicalXYZ_exchange_indep {n : ℕ} (hn : 1 ≤ n) (Δp : ℕ) (t s τ : ℝ)
    (left right : ℝ × (Fin 63 → ℝ)) (center : ℝ × (Fin medD → ℝ))
    (u v : Fin (n - 1) → Fin medD → ℝ) (e : Fin (nPath n - 1)) (a : PauliAxis) :
    (pathPhysicalXYZ hn Δp t s τ left right center u).exchange e a =
      (pathPhysicalXYZ hn Δp t s τ left right center v).exchange e a := by
  simp only [pathPhysicalXYZ, xyzChainAdd, pathRotatedMediatorReadoutXYZ_exchange]

/-- The paper's asymmetric energy interval for an explicit, unrounded XYZ coefficient table. -/
theorem exists_pathPhysicalXYZ_energy (inp : HNNInput) {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∃ H : XYZChain (nPath inp.n),
      Emin inp.totalHamiltonian - 5 * η ≤ Emin H.toMatrix ∧
        Emin H.toMatrix ≤ Emin inp.totalHamiltonian + 3 * η := by
  obtain ⟨Δp, t, s, τ, left, right, center, u, h⟩ := exists_pathRotatedPhysical_energy inp hη hη₁
  have hn : 1 ≤ inp.n := inp.hn.trans' (by decide)
  refine ⟨pathPhysicalXYZ hn Δp t s τ left right center u, ?_⟩
  rw [pathPhysicalXYZ_toMatrix]
  exact h

end
end QMA1D

import QMA1D.PathClifford
import QMA1D.PhysicalPathEnergy

/-! Gathering ordered field and exchange terms into the XYZ-chain coefficients. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

/-- Add all contributions addressed to the same field or exchange coefficient. -/
def xyzChainOfTerms {N : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ℝ)
    (bond : ι → Fin (N - 1) × PauliAxis) (J : ι → ℝ)
    (site : κ → Fin N × PauliAxis) (h : κ → ℝ) : XYZChain N where
  scalar := c
  exchange e a := ∑ i, if bond i = (e, a) then J i else 0
  field q a := ∑ i, if site i = (q, a) then h i else 0

private theorem sum_addressed_terms {ι σ α : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]
    (addr : ι → σ) (c : ι → ℝ) (A : σ → Matrix α α ℂ) :
    (∑ p : σ, ((∑ i : ι, if addr i = p then c i else 0 : ℝ) : ℂ) • A p) =
      ∑ i : ι, (c i : ℂ) • A (addr i) := by
  simp_rw [Complex.ofReal_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ p : σ, if p = addr i then (c i : ℂ) • A p else 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h : p = addr i
      · subst p
        simp
      · simp [h, Ne.symm h]
    _ = _ := by simp

/-- Gathering terms leaves the ordered Hamiltonian matrix unchanged. -/
theorem xyzChainOfTerms_toMatrix {N : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ℝ)
    (bond : ι → Fin (N - 1) × PauliAxis) (J : ι → ℝ)
    (site : κ → Fin N × PauliAxis) (h : κ → ℝ) :
    (xyzChainOfTerms c bond J site h).toMatrix =
      Matrix.reindex (spinBasis 2 N) (spinBasis 2 N)
        ((c : ℂ) • 1 +
          (∑ i, (J i : ℂ) • embedBond (bond i).1 (pauliMat (bond i).2 ⊗ₖ pauliMat (bond i).2)) +
          (∑ i, (h i : ℂ) • embedSite (site i).1 (pauliMat (site i).2))) := by
  have hBond := sum_addressed_terms bond J
    (fun p => embedBond p.1 (pauliMat p.2 ⊗ₖ pauliMat p.2))
  have hSite := sum_addressed_terms site h (fun p => embedSite p.1 (pauliMat p.2))
  rw [Fintype.sum_prod_type] at hBond hSite
  simp only [XYZChain.toMatrix, xyzChainOfTerms, hBond, hSite]

private abbrev ParentBondTerm (n : ℕ) := Σ b : PathParentBlock n, Fin (pathParentBlockLength b - 1) × PauliAxis
private abbrev ParentFieldTerm (n : ℕ) := Σ b : PathParentBlock n, Fin (pathParentBlockLength b) × PauliAxis

/-- Put a physical block matrix in the computational basis of the ordered and rotated qubit path. -/
def pathRotatedPhysicalMatrix {n : ℕ} (hn : 1 ≤ n) :
    Matrix (PathPhysicalConfig n) (PathPhysicalConfig n) ℂ →ₗ[ℂ]
      Matrix (Fin (2 ^ nPath n)) (Fin (2 ^ nPath n)) ℂ :=
  let e := pathPhysicalSpinEquiv hn
  let f := spinBasis 2 (nPath n)
  (Matrix.reindexLinearEquiv ℂ ℂ f f).toLinearMap.comp
    ((pathCliffordConjugation (pathQubitKind hn)).comp (Matrix.reindexLinearEquiv ℂ ℂ e e).toLinearMap)

theorem pathRotatedPhysicalMatrix_apply {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (PathPhysicalConfig n) (PathPhysicalConfig n) ℂ) :
    pathRotatedPhysicalMatrix hn A =
      Matrix.reindex (spinBasis 2 (nPath n)) (spinBasis 2 (nPath n))
        (pathCliffordConjugation (pathQubitKind hn)
          (Matrix.reindex (pathPhysicalSpinEquiv hn) (pathPhysicalSpinEquiv hn) A)) := rfl

theorem pathRotatedPhysicalMatrix_energy {n : ℕ} (hn : 1 ≤ n) (A : Matrix (PathPhysicalConfig n) (PathPhysicalConfig n) ℂ) :
    Emin (pathRotatedPhysicalMatrix hn A) = Emin A := by
  rw [pathRotatedPhysicalMatrix_apply, emin_reindex, pathCliffordConjugation_energy, emin_reindex]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
/-- The first reduction's energy bounds hold in the ordered and rotated qubit basis. -/
theorem exists_pathRotatedPhysical_energy (inp : HNNInput) {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∃ (Δp : ℕ) (t s τ : ℝ) (left right : ℝ × (Fin 63 → ℝ))
      (center : ℝ × (Fin medD → ℝ)) (u : Fin (inp.n - 1) → Fin medD → ℝ),
      let hn : 1 ≤ inp.n := le_trans (by decide : 1 ≤ 2) inp.hn
      let H := pathRotatedPhysicalMatrix hn (pathPhysicalBlockHamiltonian Δp t s τ left right center u)
      Emin inp.totalHamiltonian - 5 * η ≤ Emin H ∧ Emin H ≤ Emin inp.totalHamiltonian + 3 * η := by
  obtain ⟨G, Cparent, Cread, B, _, _, left, right, center, _, _, _, _, _, _, hBlock⟩ :=
    exists_pathPhysicalBlock_energy
  obtain ⟨k, j, u, h⟩ := hBlock inp hη hη₁
  dsimp only at h
  let s := (1 / 2 : ℝ) ^ k
  let t := s ^ 253
  let τ := (1 / 2 : ℝ) ^ j
  let R := (inp.n : ℝ) * ((Cparent : ℝ) / t ^ 127)
  let Gtab := (G : ℝ) / (t ^ 126 * s ^ 126)
  let N := ((inp.n - 1 : ℕ) : ℝ)
  let M := N * ((B : ℝ) / τ ^ 8191) + (R + N * ((Cread : ℝ) * Gtab / τ ^ mStar))
  refine ⟨parentPenaltyScale pathParentGap M η, t, s, τ, left, right, center, u, ?_⟩
  simpa only [pathRotatedPhysicalMatrix_energy] using h.2.2.2.2.2

/-- The explicit XYZ chain of the ordered and rotated physical parent penalty. -/
def pathRotatedParentXYZ {n : ℕ} (hn : 1 ≤ n) : XYZChain (nPath n) :=
  xyzChainOfTerms
    (∑ b : PathParentBlock n, (pathParentBlockChain b).scalar)
    (fun z : ParentBondTerm n => (pathBlockBond hn z.1 z.2.1, (cliffordPerm (pathBlockKind z.1) z.2.2).axis))
    (fun z : ParentBondTerm n => (pathParentBlockChain z.1).exchange z.2.1 z.2.2)
    (fun z : ParentFieldTerm n => (pathBlockQubit hn z.1 z.2.1, (cliffordPerm (pathBlockKind z.1) z.2.2).axis))
    (fun z : ParentFieldTerm n => (pathParentBlockChain z.1).field z.2.1 z.2.2 *
      ((cliffordPerm (pathBlockKind z.1) z.2.2).sign : ℝ))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem pathRotatedParentXYZ_toMatrix {n : ℕ} (hn : 1 ≤ n) :
    (pathRotatedParentXYZ hn).toMatrix = pathRotatedPhysicalMatrix hn (pathParentHamiltonian n) := by
  unfold pathRotatedParentXYZ
  rw [xyzChainOfTerms_toMatrix, pathRotatedPhysicalMatrix_apply, pathCliffordConjugation_ordered_parent]
  apply congrArg (Matrix.reindex (spinBasis 2 (nPath n)) (spinBasis 2 (nPath n)))
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast,
    Finset.sum_smul, Fintype.sum_sigma, Fintype.sum_prod_type, ← Finset.sum_add_distrib]

theorem pathRotatedParentXYZ_energy {n : ℕ} (hn : 1 ≤ n) :
    Emin (pathRotatedParentXYZ hn).toMatrix = Emin (pathParentHamiltonian n) := by
  rw [pathRotatedParentXYZ_toMatrix, pathRotatedPhysicalMatrix_energy]

end
end QMA1D

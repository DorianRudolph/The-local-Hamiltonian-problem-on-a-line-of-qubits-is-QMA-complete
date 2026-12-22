import QMA1D.ResponsePackedOuter
import QMA1D.ResponsePackedCheck
import QMA1D.ResponseGramBlocks

/-! Compute every Gram entry simultaneously from two products per witness row. -/

namespace QMA1D

open Matrix

/-- Each complex component of a Gram coefficient gets a signed radix digit. -/
def responseGramPackingRadius : ℕ := 2^447

/-- The two outer products use the witness and integer residual at one row. -/
def responsePackedGramRowWithResidual (x e : Fin 24 → GaussianInt) (r : Fin 65472) : GaussianInt :=
  (2 : GaussianInt)^62 * responsePackedOuter responseGramPackingRadius
    (fun j => star (responseNumericalSourceNumerator r j)) x +
  responsePackedOuter responseGramPackingRadius (fun j => star (x j)) e

theorem responsePackedGramRowWithResidual_correct (X : Matrix (Fin 65472) (Fin 24) GaussianInt)
    (r : Fin 65472) :
    responsePackedGramRowWithResidual (X r) (responseComputedResidual X r) r =
      responsePackMatrix responseGramPackingRadius (responseGramRowContribution X (responseComputedAction X) r) := by
  let B := responseNumericalSourceNumerator r
  let D := responseComputedAction X r
  let c : GaussianInt := (2 : GaussianInt)^62
  have h : responseGramRowContribution X (responseComputedAction X) r =
      c • (Matrix.of fun i j => star (B i) * X r j) +
      (Matrix.of fun i j => star (X r i) * (c * B j - D j)) := by
    apply Matrix.ext
    intro i j
    simp only [responseGramRowContribution, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, B, D, c]
    ring
  rw [h, responsePackMatrix_add, responsePackMatrix_smul]
  unfold responsePackedGramRowWithResidual
  rw [← responsePackMatrix_outer, ← responsePackMatrix_outer]
  rfl

noncomputable def responsePackedGramRow (a : GaussianInt) (r : Fin 65472) : GaussianInt :=
  responsePackedGramRowWithResidual (responseStoredWitnessNumerator r)
    (responseResidualFromPackedAction a r) r

theorem responsePackedGramRow_correct (r : Fin 65472) :
    responsePackedGramRow (responseStoredPackedAction r) r =
      responsePackMatrix responseGramPackingRadius
        (responseGramRowContribution responseStoredWitnessNumerator
          (responseComputedAction responseStoredWitnessNumerator) r) := by
  have hResidual :
      responseResidualFromPackedAction (responseStoredPackedAction r) r =
        responseComputedResidual responseStoredWitnessNumerator r :=
    funext (responseResidualFromPackedAction_correct r)
  rw [responsePackedGramRow, hResidual, responsePackedGramRowWithResidual_correct]

theorem responsePackMatrix_sum {ι : Type*} [Fintype ι] {m n : ℕ} (r : ℕ)
    (A : ι → Matrix (Fin m) (Fin n) GaussianInt) :
    responsePackMatrix r (∑ i, A i) = ∑ i, responsePackMatrix r (A i) := by
  classical
  unfold responsePackMatrix
  simp only [Matrix.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The block pack can use one checked sparse action per witness row. -/
theorem responsePackedGramBlock_correct (b : Fin 1023) (a : Fin 64 → GaussianInt)
    (ha : ∀ k, responseStoredPackedAction (finProdFinEquiv (b, k)) = a k) :
    (∑ k, responsePackedGramRow (a k) (finProdFinEquiv (b, k))) =
      responsePackMatrix responseGramPackingRadius
        (responseGramBlock responseStoredWitnessNumerator
          (responseComputedAction responseStoredWitnessNumerator) b) := by
  rw [responseGramBlock, responsePackMatrix_sum]
  exact Finset.sum_congr rfl fun k _ => (ha k) ▸ responsePackedGramRow_correct _

end QMA1D

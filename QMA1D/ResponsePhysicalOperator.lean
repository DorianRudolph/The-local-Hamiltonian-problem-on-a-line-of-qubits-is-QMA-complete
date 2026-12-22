import QMA1D.ReferenceChain
import QMA1D.ResponseInverseBound

/-! The physical inverse-action operator on the non-vacuum mediator sector. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

set_option maxRecDepth 4096

noncomputable section

/-- Computational coordinates on the mediator with the product vacuum rotated to zero. -/
def responseMediatorFrame : Matrix (SpinConfig 2 10) (SpinConfig 2 10) ℂ :=
  siteTensor fun q => mediatorAxisFrame (referenceSiteAxis q)

theorem responseMediatorFrame_isometry : responseMediatorFrameᴴ * responseMediatorFrame = 1 :=
  siteTensor_isometry _ (fun q => mediatorAxisFrame_adjoint_mul (referenceSiteAxis q))

private theorem response_zero_projector (a : PauliAxis) :
    matrixPullback (mediatorAxisFrame a) (referencePlus a) =
      (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [mediatorAxisFrame_projector, mediatorAxisFrame_sameAxis]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pauliZ, Matrix.one_apply, Matrix.single_apply, smul_eq_mul]

theorem responseMediatorFrame_vacuum :
    matrixPullback responseMediatorFrame referenceMediatorVacuum =
      (Matrix.single 0 0 1 : Matrix (SpinConfig 2 10) (SpinConfig 2 10) ℂ) := by
  rw [responseMediatorFrame, referenceMediatorVacuum, matrixPullback_siteTensor]
  ext x y
  simp only [siteTensor_apply, response_zero_projector, Matrix.single_apply,
    Fintype.prod_ite_zero, Finset.prod_const_one, forall_and]
  have h0 (a : SpinConfig 2 10) : (∀ q, (0 : Fin 2) = a q) ↔ 0 = a := by
    rw [funext_iff]
    rfl
  simp only [h0]

/-- Rotate only the mediator, keeping the complete physical Hilbert spaces of both cores. -/
def responseBlockFrame (b : ReferenceBlock 1) :
    Matrix (ReferenceBlockState b) (ReferenceBlockState b) ℂ :=
  match b with
  | .inl _ => 1
  | .inr _ => responseMediatorFrame

def responsePairFrame : Matrix (ReferenceChainState 1) (ReferenceChainState 1) ℂ :=
  siteTensor responseBlockFrame

theorem responsePairFrame_isometry : responsePairFrameᴴ * responsePairFrame = 1 := by
  apply siteTensor_isometry
  intro b
  cases b
  · simp [responseBlockFrame]
  · exact responseMediatorFrame_isometry

abbrev ResponsePairState := ReferenceChainState 1

/-- Basis states with at least one mediator spin outside its positive-axis state. -/
abbrev ResponseExcitedState := {x : ResponsePairState // x (Sum.inr (0 : Fin 1)) ≠ 0}

def responseExcitedEmbedding : ResponseExcitedState ↪ ResponsePairState :=
  ⟨Subtype.val, Subtype.val_injective⟩

instance : Nonempty ResponseExcitedState := by
  let x : ResponsePairState := fun _ _ => 1
  refine ⟨⟨x, ?_⟩⟩
  intro hx
  have hh := congrFun hx (0 : Fin 10)
  exact (by decide : (1 : Fin 2) ≠ 0) hh

/-- The two-core reference Hamiltonian in the mediator vacuum frame. -/
def responsePairHamiltonian : Matrix ResponsePairState ResponsePairState ℂ :=
  matrixPullback responsePairFrame (referenceChainH0 1)

/-- The restriction (D) used in the response chart. -/
def responseExcitedHamiltonian : Matrix ResponseExcitedState ResponseExcitedState ℂ :=
  responsePairHamiltonian.submatrix responseExcitedEmbedding responseExcitedEmbedding

private theorem responsePairGroundProjector_zero (x y : ResponseExcitedState) :
    matrixPullback responsePairFrame (referenceChainProjector 1) x.val y.val = 0 := by
  rw [responsePairFrame, referenceChainProjector_tensor, matrixPullback_siteTensor,
    siteTensor_apply]
  apply Finset.prod_eq_zero (Finset.mem_univ (Sum.inr (0 : Fin 1)))
  change (matrixPullback responseMediatorFrame referenceMediatorVacuum)
    (x.val (Sum.inr (0 : Fin 1))) (y.val (Sum.inr (0 : Fin 1))) = 0
  rw [responseMediatorFrame_vacuum, Matrix.single_apply]
  simp [Ne.symm x.property]

private theorem response_gap_compress {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (U : Matrix α α ℂ) (e : β ↪ α)
    (H P : Matrix α α ℂ) (g : ℝ) (hU : Uᴴ * U = 1)
    (hH : (H - (g : ℂ) • (1 - P)).PosSemidef)
    (hP : (matrixPullback U P).submatrix e e = 0) :
    ((matrixPullback U H).submatrix e e - (g : ℂ) • 1).PosSemidef := by
  have hOne : matrixPullback U (1 : Matrix α α ℂ) = 1 := by
    change Uᴴ * 1 * U = 1
    rwa [Matrix.mul_one]
  have hBase : (matrixPullback U (H - (g : ℂ) • (1 - P))).PosSemidef :=
    hH.conjTranspose_mul_mul_same U
  rw [map_sub, map_smul, map_sub, hOne] at hBase
  have hs := hBase.submatrix e
  change (((matrixPullback U H).submatrix e e) - (g : ℂ) •
    ((1 : Matrix α α ℂ).submatrix e e - (matrixPullback U P).submatrix e e)).PosSemidef at hs
  rwa [Matrix.submatrix_one_embedding, hP, sub_zero] at hs

set_option maxRecDepth 16384 in
private theorem responsePairGroundProjector_compressed :
    (matrixPullback responsePairFrame (referenceChainProjector 1)).submatrix
      responseExcitedEmbedding responseExcitedEmbedding = 0 := by
  apply Matrix.ext
  intro x y
  simpa only [Matrix.submatrix_apply, Matrix.zero_apply, responseExcitedEmbedding,
    Function.Embedding.coeFn_mk] using responsePairGroundProjector_zero x y

set_option maxRecDepth 16384 in
/-- The reference-chain gap bounds the response operator on every excited mediator configuration. -/
theorem responseExcitedHamiltonian_gap :
    (responseExcitedHamiltonian - (referenceChainGap : ℂ) • 1).PosSemidef :=
  response_gap_compress responsePairFrame responseExcitedEmbedding
    (referenceChainH0 1) (referenceChainProjector 1) referenceChainGap responsePairFrame_isometry
    (referenceChainH0_gap 1) responsePairGroundProjector_compressed

theorem responseExcitedHamiltonian_isHermitian : responseExcitedHamiltonian.IsHermitian := by
  have h : responsePairHamiltonian.IsHermitian :=
    matrixPullback_isHermitian responsePairFrame (referenceChainH0_posSemidef 1).isHermitian
  exact h.submatrix responseExcitedEmbedding

theorem responseExcitedHamiltonian_inverse :
    IsUnit responseExcitedHamiltonian ∧ ‖responseExcitedHamiltonian⁻¹‖ ≤ (64 / 5 : ℝ) := by
  have h := response_inverse_bound_of_gap responseExcitedHamiltonian
    (show 0 < referenceChainGap by norm_num [referenceChainGap]) responseExcitedHamiltonian_gap
  simpa [referenceChainGap] using h

/-- The dyadic calibration of the response operator changes the uniform scalar shift by twice
the change in the energy of a single core. -/
def responseDyadicHamiltonian (e : ℝ) : Matrix ResponseExcitedState ResponseExcitedState ℂ :=
  responseExcitedHamiltonian + ((2 * (coreGroundLevel - e) : ℝ) : ℂ) • 1

theorem responseDyadicHamiltonian_gap (e : ℝ) (he : |coreGroundLevel - e| ≤ 1 / 128) :
    (responseDyadicHamiltonian e - ((1 / 16 : ℝ) : ℂ) • 1).PosSemidef := by
  have hPos : 0 ≤ referenceChainGap + 2 * (coreGroundLevel - e) - 1 / 16 := by
    have hh := (abs_le.mp he).1
    norm_num [referenceChainGap]
    linarith
  have hs := (Matrix.PosSemidef.one : (1 : Matrix ResponseExcitedState ResponseExcitedState ℂ).PosSemidef).smul hPos
  have hsmul (c : ℝ) : c • (1 : Matrix ResponseExcitedState ResponseExcitedState ℂ) = (c : ℂ) • 1 := by
    ext x y
    exact Complex.real_smul
  rw [hsmul] at hs
  convert responseExcitedHamiltonian_gap.add hs using 1
  unfold responseDyadicHamiltonian
  simp only [Complex.ofReal_add, Complex.ofReal_sub]
  module

theorem responseDyadicHamiltonian_inverse (e : ℝ) (he : |coreGroundLevel - e| ≤ 1 / 128) :
    IsUnit (responseDyadicHamiltonian e) ∧ ‖(responseDyadicHamiltonian e)⁻¹‖ ≤ (16 : ℝ) := by
  have h := response_inverse_bound_of_gap (responseDyadicHamiltonian e)
    (show 0 < (1 / 16 : ℝ) by norm_num) (responseDyadicHamiltonian_gap e he)
  simpa using h

end
end QMA1D

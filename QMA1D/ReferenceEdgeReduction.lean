import QMA1D.ReferenceGroundEncoding
import QMA1D.PartialSiteCompression

/-! Restriction of the chain to one physical mediator and its two neighboring cores. -/

namespace QMA1D

open Matrix

universe u

noncomputable section

set_option maxHeartbeats 800000
set_option maxRecDepth 8192

/-- Freeze every block except the chosen mediator and its two neighboring cores. -/
def referenceEdgeSpectator {m : ℕ} (e : Fin m) (b : ReferenceBlock m) : Bool :=
  decide (b ≠ Sum.inl e.castSucc ∧ b ≠ Sum.inl e.succ ∧ b ≠ Sum.inr e)

abbrev ReferenceEdgeLocalState {m : ℕ} (e : Fin m) (b : ReferenceBlock m) :=
  partialSiteIndex (ReferenceBlockState b) (ReferenceLogicalBlock b) (referenceEdgeSpectator e b)

abbrev ReferenceEdgeState {m : ℕ} (e : Fin m) := ∀ b : ReferenceBlock m, ReferenceEdgeLocalState e b

def referenceEdgeBlockCode {m : ℕ} (e : Fin m) (b : ReferenceBlock m) :
    Matrix (ReferenceBlockState b) (ReferenceEdgeLocalState e b) ℂ :=
  partialSiteFirst (referenceGroundBlockCode b) (referenceEdgeSpectator e b)

theorem referenceEdgeBlockCode_isometry {m : ℕ} (e : Fin m) (b : ReferenceBlock m) :
    (referenceEdgeBlockCode e b)ᴴ * referenceEdgeBlockCode e b = 1 :=
  partialSiteFirst_isometry _ (referenceGroundBlockCode_isometry b) _

def referenceEdgeEncoding {m : ℕ} (e : Fin m) :
    Matrix (ReferenceChainState m) (ReferenceEdgeState e) ℂ :=
  siteTensor (referenceEdgeBlockCode e)

theorem referenceEdgeEncoding_isometry {m : ℕ} (e : Fin m) :
    (referenceEdgeEncoding e)ᴴ * referenceEdgeEncoding e = 1 :=
  siteTensor_isometry _ (referenceEdgeBlockCode_isometry e)

theorem partialSiteFirst_intertwines_local {ι κ : Type u} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (W : Matrix ι κ ℂ) (hW : Wᴴ * W = 1) (A : Matrix ι ι ℂ) (spectator : Bool)
    (hLocal : spectator = true → A * W = 0 ∨ A = 1) :
    let J := partialSiteFirst W spectator
    A * J = J * matrixPullback J A := by
  cases spectator
  · simp [partialSiteFirst, matrixPullback_eq_mul]
  · change A * W = W * (Wᴴ * A * W)
    rcases hLocal rfl with h | h
    · rw [Matrix.mul_assoc, h, Matrix.mul_zero, Matrix.mul_zero]
    · rw [h, Matrix.one_mul, Matrix.mul_one, hW, Matrix.mul_one]

theorem liftSite_intertwines_block {σ : Type*} [Fintype σ] [DecidableEq σ]
    {ι κ : σ → Type*} [∀ b, Fintype (ι b)] [∀ b, Fintype (κ b)]
    [∀ b, DecidableEq (ι b)] [∀ b, DecidableEq (κ b)]
    (W : ∀ b, Matrix (ι b) (κ b) ℂ) (j : σ)
    (A : Matrix (ι j) (ι j) ℂ) (B : Matrix (κ j) (κ j) ℂ) (h : A * W j = W j * B) :
    liftSite j A * siteTensor W = siteTensor W * liftSite j B := by
  simp only [liftSite, siteTensor_mul]
  apply congrArg siteTensor
  funext b
  by_cases hb : b = j
  · subst b
    simpa only [Function.update_self] using h
  · rw [Function.update_of_ne hb, Function.update_of_ne hb, Matrix.one_mul, Matrix.mul_one]

theorem referenceEdgeSpectator_contact_one {m : ℕ} (e : Fin m) (right : Bool)
    (b : ReferenceBlock m) (h : referenceEdgeSpectator e b = true) :
    referenceContactLocal e right b = 1 := by
  cases b with
  | inl c =>
    have hc : c ≠ e.castSucc ∧ c ≠ e.succ := by simpa [referenceEdgeSpectator] using h
    have hn : c ≠ referenceNeighborCore e right := by
      cases right
      · exact hc.1
      · exact hc.2
    simp [referenceContactLocal, hn]
  | inr f =>
    have hfe : f ≠ e := by simpa [referenceEdgeSpectator] using h
    simp [referenceContactLocal, hfe]

def referenceEdgeContactReduction {m : ℕ} (e : Fin m) (right : Bool) :
    Matrix (ReferenceEdgeState e) (ReferenceEdgeState e) ℂ :=
  (4 : ℝ) • siteTensor fun b => matrixPullback (referenceEdgeBlockCode e b) (referenceContactLocal e right b)

private theorem referenceEdgeContact_intertwines {m : ℕ} (e : Fin m) (right : Bool) :
    referenceContact e right * referenceEdgeEncoding e = referenceEdgeEncoding e * referenceEdgeContactReduction e right := by
  rw [referenceContact, referenceEdgeEncoding, referenceEdgeContactReduction, Matrix.smul_mul, Matrix.mul_smul,
    siteTensor_mul, siteTensor_mul]
  apply congrArg ((4 : ℝ) • ·)
  apply congrArg siteTensor
  funext b
  exact partialSiteFirst_intertwines_local _ (referenceGroundBlockCode_isometry b) _ _
    (fun h => Or.inr (referenceEdgeSpectator_contact_one e right b h))

private theorem referenceEdgeContact_other_zero {m : ℕ} (e f : Fin m) (hfe : f ≠ e) (right : Bool) :
    referenceContact f right * referenceEdgeEncoding e = 0 := by
  rw [referenceContact, referenceEdgeEncoding, Matrix.smul_mul, siteTensor_mul]
  suffices hh : siteTensor (fun b => referenceContactLocal f right b * referenceEdgeBlockCode e b) = 0 by
    rw [hh, smul_zero]
  ext x y : 1
  rw [siteTensor_apply, Matrix.zero_apply]
  apply Finset.prod_eq_zero (Finset.mem_univ (Sum.inr f))
  suffices h : referenceContactLocal f right (Sum.inr f) * referenceEdgeBlockCode e (Sum.inr f) = 0 by
    rw [h, Matrix.zero_apply]
  have hS : referenceEdgeSpectator e (.inr f) = true := by simp [referenceEdgeSpectator, hfe]
  have hZero (spectator : Bool) (hs : spectator = true) :
      embedSite (referenceContactMediatorSite right) (referenceMinus (referenceContactAxis right)) *
        partialSiteFirst referenceMediatorVacuumCode spectator = 0 := by
    subst spectator
    exact referenceContactMediator_mul_vacuumCode right
  simpa only [referenceContactLocal, ite_true, referenceEdgeBlockCode, referenceGroundBlockCode] using
    hZero (referenceEdgeSpectator e (.inr f)) hS

/-- The restriction acts on the active mediator window with spectators in their ground spaces. -/
def referenceEdgeHamiltonian {m : ℕ} (e : Fin m) : Matrix (ReferenceEdgeState e) (ReferenceEdgeState e) ℂ :=
  (∑ b : ReferenceBlock m, liftSite b (matrixPullback (referenceEdgeBlockCode e b) (referenceBlockHamiltonian b))) +
    (referenceEdgeContactReduction e false + referenceEdgeContactReduction e true)

/-- Applying the global reference Hamiltonian preserves the chosen edge window. -/
theorem referenceEdgeEncoding_intertwines {m : ℕ} (e : Fin m) :
    referenceChainH0 m * referenceEdgeEncoding e = referenceEdgeEncoding e * referenceEdgeHamiltonian e := by
  rw [referenceChainH0, referenceEdgeHamiltonian, Matrix.add_mul, Matrix.mul_add]
  congr 1
  · rw [Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact liftSite_intertwines_block (referenceEdgeBlockCode e) b _ _
      (partialSiteFirst_intertwines_local _ (referenceGroundBlockCode_isometry b) _ _
        (fun _ => Or.inl (referenceGroundBlockCode_annihilated b)))
  · rw [Matrix.sum_mul, Finset.sum_eq_single e, Matrix.mul_add, Matrix.add_mul,
      referenceEdgeContact_intertwines, referenceEdgeContact_intertwines]
    · intro f _ hfe
      rw [Matrix.add_mul, referenceEdgeContact_other_zero e f hfe,
        referenceEdgeContact_other_zero e f hfe, zero_add]
    · simp

end

end QMA1D

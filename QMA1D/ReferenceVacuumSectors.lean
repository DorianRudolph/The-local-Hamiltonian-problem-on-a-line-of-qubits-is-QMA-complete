import QMA1D.ReferenceChain
import QMA1D.ResponseInverseBound

/-! Mediator vacuum sectors and the reduced resolvent of the reference chain. -/

namespace QMA1D

open Matrix
open scoped ComplexOrder

noncomputable section

set_option maxHeartbeats 1500000

private theorem siteTensor_commute {σ : Type*} [Fintype σ] [DecidableEq σ]
    {ι : σ → Type*} [∀ j, Fintype (ι j)] (A B : ∀ j, Matrix (ι j) (ι j) ℂ)
    (h : ∀ j, Commute (A j) (B j)) : Commute (siteTensor A) (siteTensor B) := by
  change siteTensor A * siteTensor B = siteTensor B * siteTensor A
  rw [siteTensor_mul, siteTensor_mul]
  exact congrArg siteTensor (funext fun j => (h j).eq)

private theorem liftSite_commute_tensor {σ : Type*} [Fintype σ] [DecidableEq σ]
    {ι : σ → Type*} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (j : σ) (A : Matrix (ι j) (ι j) ℂ) (B : ∀ i, Matrix (ι i) (ι i) ℂ)
    (h : Commute A (B j)) : Commute (liftSite j A) (siteTensor B) := by
  apply siteTensor_commute
  intro i
  by_cases hi : i = j
  · subst i
    rwa [Function.update_self]
  · rw [Function.update_of_ne hi]
    exact Commute.one_left _

private theorem commute_of_right_annihilates {ι : Type*} [Fintype ι]
    {A V : Matrix ι ι ℂ} (hA : A.IsHermitian) (hV : V.IsHermitian) (h : A * V = 0) :
    Commute V A := by
  have hg := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul, hA.eq, hV.eq, Matrix.conjTranspose_zero] at hg
  exact hg.trans h.symm

private theorem referenceMediatorVacuum_hermitian : referenceMediatorVacuum.IsHermitian := by
  rw [← referenceMediatorVacuum_adjoint_mul]
  exact Matrix.isHermitian_conjTranspose_mul_self _

private theorem referenceMediatorVacuum_sq :
    referenceMediatorVacuum * referenceMediatorVacuum = referenceMediatorVacuum := by
  simpa only [referenceMediatorVacuum_hermitian.eq] using referenceMediatorVacuum_adjoint_mul

/-- Project onto the vacuum of one mediator, with identity on every other block. -/
def referenceMediatorVacuumAt {m : ℕ} (e : Fin m) :
    Matrix (ReferenceChainState m) (ReferenceChainState m) ℂ :=
  liftSite (Sum.inr e) referenceMediatorVacuum

theorem referenceMediatorVacuumAt_mul_projector {m : ℕ} (e : Fin m) :
    referenceMediatorVacuumAt e * referenceChainProjector m = referenceChainProjector m := by
  rw [referenceMediatorVacuumAt, referenceChainProjector_tensor, liftSite, siteTensor_mul]
  apply congrArg siteTensor
  funext b
  by_cases hb : b = Sum.inr e
  · subst b
    rw [Function.update_self]
    exact referenceMediatorVacuum_sq
  · rw [Function.update_of_ne hb, Matrix.one_mul]

private theorem referenceMediatorVacuumAt_commute_block {m : ℕ} (e : Fin m) (b : ReferenceBlock m) :
    Commute (referenceMediatorVacuumAt e) (liftSite b (referenceBlockHamiltonian b)) := by
  unfold referenceMediatorVacuumAt liftSite
  apply siteTensor_commute
  intro i
  by_cases hi : i = Sum.inr e
  · subst i
    rw [Function.update_self]
    by_cases hb : Sum.inr e = b
    · subst b
      rw [Function.update_self]
      exact commute_of_right_annihilates referenceMediatorE_posSemidef.isHermitian
        referenceMediatorVacuum_hermitian referenceMediatorE_annihilates_vacuum
    · rw [Function.update_of_ne hb]
      exact Commute.one_right _
  · rw [Function.update_of_ne hi]
    exact Commute.one_left _

private theorem referenceMediatorVacuum_commute_contact (right : Bool) :
    Commute referenceMediatorVacuum
      (embedSite (referenceContactMediatorSite right) (referenceMinus (referenceContactAxis right))) := by
  have hAxis : referenceSiteAxis (referenceContactMediatorSite right) = referenceContactAxis right := by
    cases right <;> decide
  rw [← liftSite_eq_embedSite, referenceMediatorVacuum]
  apply Commute.symm
  apply liftSite_commute_tensor
  rw [hAxis]
  exact (commute_of_right_annihilates (referenceAxisProjector_posSemidef _ false).isHermitian
    (referenceAxisProjector_posSemidef _ true).isHermitian (referenceMinus_mul_plus _)).symm

private theorem referenceMediatorVacuumAt_commute_contact {m : ℕ} (e f : Fin m) (right : Bool) :
    Commute (referenceMediatorVacuumAt e) (referenceContact f right) := by
  have h : Commute (referenceMediatorVacuumAt e) (siteTensor (referenceContactLocal f right)) := by
    unfold referenceMediatorVacuumAt liftSite
    apply siteTensor_commute
    intro i
    by_cases hi : i = Sum.inr e
    · subst i
      rw [Function.update_self]
      change Commute referenceMediatorVacuum (if e = f then
        embedSite (referenceContactMediatorSite right) (referenceMinus (referenceContactAxis right)) else 1)
      split_ifs
      · exact referenceMediatorVacuum_commute_contact right
      · exact Commute.one_right _
    · rw [Function.update_of_ne hi]
      exact Commute.one_left _
  exact h.smul_right (4 : ℝ)

/-- The shifted chain preserves all mediator-vacuum sectors. -/
theorem referenceMediatorVacuumAt_commute_hamiltonian {m : ℕ} (e : Fin m) :
    Commute (referenceMediatorVacuumAt e) (referenceChainH0 m) := by
  apply Commute.add_right
  · exact Commute.sum_right _ _ _ fun b _ => referenceMediatorVacuumAt_commute_block e b
  · exact Commute.sum_right _ _ _ fun f _ =>
      (referenceMediatorVacuumAt_commute_contact e f false).add_right
        (referenceMediatorVacuumAt_commute_contact e f true)

theorem referenceMediatorVacuumAt_commute_projector {m : ℕ} (e : Fin m) :
    Commute (referenceMediatorVacuumAt e) (referenceChainProjector m) := by
  rw [referenceMediatorVacuumAt, referenceChainProjector_tensor]
  apply liftSite_commute_tensor
  exact Commute.refl _

private theorem referenceChain_regularized_isUnit (m : ℕ) :
    IsUnit (referenceChainH0 m + referenceChainProjector m) := by
  let P := referenceChainProjector m
  have hP : P.PosSemidef := by
    have hPH : Pᴴ = P := (referenceChainProjector_hermitian m).eq
    have hPP : P * P = P := referenceChainProjector_sq m
    have h := Matrix.posSemidef_conjTranspose_mul_self P
    rwa [hPH, hPP] at h
  have hg : 0 < referenceChainGap := by norm_num [referenceChainGap]
  have hg₁ : 0 ≤ 1 - referenceChainGap := by norm_num [referenceChainGap]
  have hSum := (referenceChainH0_gap m).add (hP.smul hg₁)
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at hSum
  have hEq : referenceChainH0 m - (referenceChainGap : ℂ) • (1 - P) +
      ((1 - referenceChainGap : ℝ) : ℂ) • P =
      referenceChainH0 m + P - (referenceChainGap : ℂ) • 1 := by
    push_cast
    module
  have hSource : (referenceChainH0 m - (referenceChainGap : ℂ) • (1 - P) +
      ((1 - referenceChainGap : ℝ) : ℂ) • P).PosSemidef := hSum
  have hGap : (referenceChainH0 m + P - (referenceChainGap : ℂ) • 1).PosSemidef := hEq ▸ hSource
  exact (response_inverse_bound_of_gap _ hg hGap).1

/-- The inverse on the excited subspace, extended by zero on the kernel. -/
def referenceChainReducedResolvent (m : ℕ) :
    Matrix (ReferenceChainState m) (ReferenceChainState m) ℂ :=
  (1 - referenceChainProjector m) * (referenceChainH0 m + referenceChainProjector m)⁻¹

/-- The reduced resolvent preserves the same mediator-vacuum sectors as the Hamiltonian. -/
theorem referenceMediatorVacuumAt_commute_resolvent {m : ℕ} (e : Fin m) :
    Commute (referenceMediatorVacuumAt e) (referenceChainReducedResolvent m) := by
  letI : Invertible (referenceChainH0 m + referenceChainProjector m) :=
    (referenceChain_regularized_isUnit m).invertible
  have hP := referenceMediatorVacuumAt_commute_projector e
  have hH := referenceMediatorVacuumAt_commute_hamiltonian e
  have hInv := (hH.add_right hP).invOf_right
  rw [Matrix.invOf_eq_nonsing_inv] at hInv
  exact ((Commute.one_right _).sub_right hP).mul_right hInv

/-- Restricting the reduced resolvent to an invariant excited space inverts the
restriction of the Hamiltonian on that space. -/
theorem referenceChainReducedResolvent_mul_embed {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Matrix (ReferenceChainState m) ι ℂ) (D : Matrix ι ι ℂ)
    (hH : referenceChainH0 m * J = J * D) (hP : referenceChainProjector m * J = 0)
    (hD : IsUnit D) : referenceChainReducedResolvent m * J = J * D⁻¹ := by
  let M := referenceChainH0 m + referenceChainProjector m
  let P := referenceChainProjector m
  have hM : IsUnit M := referenceChain_regularized_isUnit m
  have hReg : M * J = J * D := by
    rw [show M = referenceChainH0 m + referenceChainProjector m from rfl, Matrix.add_mul, hH, hP, add_zero]
  have hLeft : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).1 hM)
  have hRight : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det D).1 hD)
  have hInv : M⁻¹ * J = J * D⁻¹ := by
    calc
      _ = M⁻¹ * (J * D) * D⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc J, hRight, Matrix.mul_one]
      _ = _ := by rw [← hReg, ← Matrix.mul_assoc M⁻¹ M J, hLeft, Matrix.one_mul]
  change ((1 - P) * M⁻¹) * J = J * D⁻¹
  have hQ : (1 - P) * J = J := by
    rw [Matrix.sub_mul, Matrix.one_mul, show P * J = 0 from hP, sub_zero]
  rw [Matrix.mul_assoc, hInv, ← Matrix.mul_assoc (1 - P), hQ]

private theorem liftSite_mul_same {σ : Type*} [Fintype σ] [DecidableEq σ]
    {ι : σ → Type*} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (j : σ) (A B : Matrix (ι j) (ι j) ℂ) :
    liftSite j A * liftSite j B = liftSite j (A * B) := by
  simp only [liftSite, siteTensor_mul]
  apply congrArg siteTensor
  funext i
  by_cases hi : i = j
  · subst i
    simp only [Function.update_self]
  · simp only [Function.update_of_ne hi, Matrix.one_mul]

private theorem liftSite_zero_local {σ : Type*} [Fintype σ] [DecidableEq σ]
    {ι : σ → Type*} [∀ j, DecidableEq (ι j)] (j : σ) :
    liftSite j (0 : Matrix (ι j) (ι j) ℂ) = 0 := by
  ext x y
  rw [liftSite, siteTensor_apply, Matrix.zero_apply]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rw [Function.update_self, Matrix.zero_apply]

theorem referenceMediatorVacuumAt_mul_local_mul_projector {m : ℕ} (e : Fin m)
    (V : Matrix (SpinConfig 2 10) (SpinConfig 2 10) ℂ)
    (hV : referenceMediatorVacuum * V * referenceMediatorVacuum = 0) :
    referenceMediatorVacuumAt e * liftSite (Sum.inr e) V * referenceChainProjector m = 0 := by
  calc
    _ = (referenceMediatorVacuumAt e * liftSite (Sum.inr e) V * referenceMediatorVacuumAt e) *
          referenceChainProjector m := by
      rw [mul_assoc (_ * _) (referenceMediatorVacuumAt e), referenceMediatorVacuumAt_mul_projector]
    _ = _ := by
      simp only [referenceMediatorVacuumAt, liftSite_mul_same, hV, liftSite_zero_local, zero_mul]

/-- A mediator perturbation with vanishing vacuum expectation compresses to zero. -/
theorem referenceChain_mediator_first_order_zero {m : ℕ} (e : Fin m)
    (V : Matrix (SpinConfig 2 10) (SpinConfig 2 10) ℂ)
    (hV : referenceMediatorVacuum * V * referenceMediatorVacuum = 0) :
    referenceChainProjector m * liftSite (Sum.inr e) V * referenceChainProjector m = 0 := by
  have hPV : referenceChainProjector m * referenceMediatorVacuumAt e = referenceChainProjector m :=
    (referenceMediatorVacuumAt_commute_projector e).eq.symm.trans (referenceMediatorVacuumAt_mul_projector e)
  calc
    _ = (referenceChainProjector m * referenceMediatorVacuumAt e) *
          liftSite (Sum.inr e) V * referenceChainProjector m := by rw [hPV]
    _ = _ := by
      rw [mul_assoc (referenceChainProjector m), mul_assoc (referenceChainProjector m),
        referenceMediatorVacuumAt_mul_local_mul_projector e V hV, mul_zero]

private theorem mixed_sandwich_zero {A : Type*} [MonoidWithZero A] {P E U R V : A}
    (hp : P * E = P) (hu : Commute E U) (hr : Commute E R) (hz : E * V * P = 0) :
    P * U * R * V * P = 0 := by
  calc
    _ = P * (E * (U * (R * (V * P)))) := by
      rw [← mul_assoc P E, hp]
      simp only [mul_assoc]
    _ = P * (U * (R * ((E * V) * P))) := by
      rw [← mul_assoc E U, hu.eq, mul_assoc U, ← mul_assoc E R, hr.eq, mul_assoc R,
        ← mul_assoc E V]
    _ = 0 := by rw [hz, mul_zero, mul_zero, mul_zero]

/-- Perturbations on different mediators have zero mixed second-order compression. -/
theorem referenceChain_mediator_cross_term_zero {m : ℕ} (e f : Fin m) (hef : e ≠ f)
    (Vₑ V𝒻 : Matrix (SpinConfig 2 10) (SpinConfig 2 10) ℂ)
    (hV𝒻 : referenceMediatorVacuum * V𝒻 * referenceMediatorVacuum = 0) :
    referenceChainProjector m * liftSite (Sum.inr e) Vₑ * referenceChainReducedResolvent m *
      liftSite (Sum.inr f) V𝒻 * referenceChainProjector m = 0 := by
  let P := referenceChainProjector m
  let E := referenceMediatorVacuumAt f
  let R := referenceChainReducedResolvent m
  let U := liftSite (ι := ReferenceBlockState (m := m)) (Sum.inr e) Vₑ
  let V := liftSite (ι := ReferenceBlockState (m := m)) (Sum.inr f) V𝒻
  have hp : P * E = P := (referenceMediatorVacuumAt_commute_projector f).eq.symm.trans
    (referenceMediatorVacuumAt_mul_projector f)
  have hu : Commute E U := by
    unfold E U referenceMediatorVacuumAt liftSite
    apply siteTensor_commute
    intro i
    by_cases hi : i = Sum.inr f
    · subst i
      have hfe : (Sum.inr f : ReferenceBlock m) ≠ Sum.inr e := fun h => hef (Sum.inr.inj h).symm
      rw [Function.update_self, Function.update_of_ne hfe]
      exact Commute.one_right _
    · rw [Function.update_of_ne hi]
      exact Commute.one_left _
  have hr : Commute E R := referenceMediatorVacuumAt_commute_resolvent f
  have hz : (E * V) * P = 0 := referenceMediatorVacuumAt_mul_local_mul_projector f V𝒻 hV𝒻
  exact mixed_sandwich_zero hp hu hr hz

end

end QMA1D

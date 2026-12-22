import QMA1D.ReferenceEdgeReduction

/-! The invariant edge Hamiltonian acts by identity on all spectator code labels. -/

namespace QMA1D

open Matrix

noncomputable section

set_option maxHeartbeats 800000
set_option maxRecDepth 8192

section TensorSupport

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {ι : σ → Type*} [∀ j, DecidableEq (ι j)]

private def liftSiteSupportLinear (p : σ → Prop) [DecidablePred p] :
    Matrix (∀ j : {i // p i}, ι j) (∀ j : {i // p i}, ι j) ℂ →ₗ[ℂ]
      Matrix (∀ j, ι j) (∀ j, ι j) ℂ where
  toFun := liftSiteSupport p
  map_add' A B := by
    ext x y : 1
    simp only [liftSiteSupport_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c A := by
    ext x y : 1
    simp only [liftSiteSupport_apply, Matrix.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

private theorem supported_siteTensor_eq (p : σ → Prop) [DecidablePred p]
    (B : ∀ j, Matrix (ι j) (ι j) ℂ) (h : ∀ j, ¬p j → B j = 1) :
    siteTensor B = liftSiteSupport p (siteTensor (fun j : {i // p i} => B j)) := by
  have hOne : siteTensor (fun j : {i // ¬p i} => B j) = 1 := by
    have hf : (fun j : {i // ¬p i} => B j) = (fun _ => 1) := funext fun j => h j j.property
    rw [hf, siteTensor_one]
  rw [siteTensor_split p B, hOne, liftSiteSupport]

theorem supported_liftSite_eq (p : σ → Prop) [DecidablePred p]
    (j : {i // p i}) (A : Matrix (ι j) (ι j) ℂ) :
    liftSite j.val A = liftSiteSupport p (liftSite j A) := by
  let B : (i : σ) → Matrix (ι i) (ι i) ℂ := Function.update (fun _ => 1) j.val A
  have h (i : σ) (hi : ¬p i) : B i = 1 := by
    apply Function.update_of_ne
    exact fun e => hi (e.symm ▸ j.property)
  have hf : (fun i : {k // p k} => B i) = Function.update (fun _ => 1) j A := by
    funext i
    by_cases hi : i.val = j.val
    · have he : i = j := Subtype.ext hi
      subst i
      simp only [B, Function.update_self]
    · simp only [B, Function.update_of_ne hi, Function.update_of_ne (fun he : i = j => hi (congrArg Subtype.val he))]
  change siteTensor B = _
  rw [supported_siteTensor_eq p B h, hf]
  rfl

private theorem liftSite_zero_local (j : σ) : liftSite j (0 : Matrix (ι j) (ι j) ℂ) = 0 := by
  ext x y : 1
  rw [liftSite, siteTensor_apply, Matrix.zero_apply]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rw [Function.update_self, Matrix.zero_apply]

end TensorSupport

/-- Sites of the chosen mediator and its two neighboring cores in the restricted basis. -/
abbrev referenceEdgeActivePredicate {m : ℕ} (e : Fin m) (b : ReferenceBlock m) : Prop :=
  referenceEdgeSpectator e b = false

abbrev ReferenceEdgeActiveState {m : ℕ} (e : Fin m) :=
  ∀ b : {b // referenceEdgeActivePredicate e b}, ReferenceEdgeLocalState e b.val

private theorem spectator_boolean_true {m : ℕ} (e : Fin m) (b : ReferenceBlock m)
    (hb : ¬referenceEdgeActivePredicate e b) : referenceEdgeSpectator e b = true := by
  have h : referenceEdgeSpectator e b ≠ false := hb
  cases he : referenceEdgeSpectator e b
  · exact (h he).elim
  · rfl

private theorem spectator_block_zero {m : ℕ} (e : Fin m) (b : ReferenceBlock m)
    (hb : ¬referenceEdgeActivePredicate e b) :
    matrixPullback (referenceEdgeBlockCode e b) (referenceBlockHamiltonian b) = 0 := by
  have hLocal (s : Bool) (hs : s = true) :
      matrixPullback (partialSiteFirst (referenceGroundBlockCode b) s) (referenceBlockHamiltonian b) = 0 := by
    subst s
    rw [matrixPullback_eq_mul, Matrix.mul_assoc]
    change (referenceGroundBlockCode b)ᴴ * (referenceBlockHamiltonian b * referenceGroundBlockCode b) = 0
    rw [referenceGroundBlockCode_annihilated, Matrix.mul_zero]
  exact hLocal _ (spectator_boolean_true e b hb)

private theorem spectator_contact_one {m : ℕ} (e : Fin m) (right : Bool) (b : ReferenceBlock m)
    (hb : ¬referenceEdgeActivePredicate e b) :
    matrixPullback (referenceEdgeBlockCode e b) (referenceContactLocal e right b) = 1 := by
  rw [referenceEdgeSpectator_contact_one e right b (spectator_boolean_true e b hb),
    matrixPullback_eq_mul, Matrix.mul_one, referenceEdgeBlockCode_isometry]

def referenceEdgeActiveContact {m : ℕ} (e : Fin m) (right : Bool) :
    Matrix (ReferenceEdgeActiveState e) (ReferenceEdgeActiveState e) ℂ :=
  (4 : ℂ) • siteTensor fun b : {b // referenceEdgeActivePredicate e b} =>
    matrixPullback (referenceEdgeBlockCode e b) (referenceContactLocal e right b)

/-- The edge Hamiltonian after discarding all spectator identity factors. -/
def referenceEdgeActiveHamiltonian {m : ℕ} (e : Fin m) :
    Matrix (ReferenceEdgeActiveState e) (ReferenceEdgeActiveState e) ℂ :=
  (∑ b : {b // referenceEdgeActivePredicate e b}, liftSite b
    (matrixPullback (referenceEdgeBlockCode e b.val) (referenceBlockHamiltonian (m := m) b.val))) +
    (referenceEdgeActiveContact e false + referenceEdgeActiveContact e true)

/-- On the invariant window, only the three active blocks carry nontrivial operators. -/
theorem referenceEdgeHamiltonian_eq_liftActive {m : ℕ} (e : Fin m) :
    referenceEdgeHamiltonian e = liftSiteSupport (referenceEdgeActivePredicate e) (referenceEdgeActiveHamiltonian e) := by
  let p := referenceEdgeActivePredicate e
  let L : Matrix (ReferenceEdgeActiveState e) (ReferenceEdgeActiveState e) ℂ →ₗ[ℂ]
      Matrix (ReferenceEdgeState e) (ReferenceEdgeState e) ℂ := liftSiteSupportLinear p
  have hBlocks :
      (∑ b : ReferenceBlock m, liftSite b (matrixPullback (referenceEdgeBlockCode e b) (referenceBlockHamiltonian b))) =
        L (∑ b : {b // p b}, liftSite b
          (matrixPullback (referenceEdgeBlockCode e b.val) (referenceBlockHamiltonian (m := m) b.val))) := by
    let f (b : ReferenceBlock m) := liftSite b (matrixPullback (referenceEdgeBlockCode e b) (referenceBlockHamiltonian b))
    change (∑ b, f b) = _
    rw [← Fintype.sum_subtype_add_sum_subtype p f]
    have hZ (b : {b // ¬p b}) : f b = 0 := by
      dsimp only [f]
      rw [spectator_block_zero e b b.property, liftSite_zero_local]
    simp only [hZ, Finset.sum_const_zero, add_zero, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact supported_liftSite_eq p b _
  have hContact (right : Bool) : referenceEdgeContactReduction e right = L (referenceEdgeActiveContact e right) := by
    let B : (b : ReferenceBlock m) → Matrix (ReferenceEdgeLocalState e b) (ReferenceEdgeLocalState e b) ℂ :=
      fun b => matrixPullback (referenceEdgeBlockCode e b) (referenceContactLocal e right b)
    have hB (b : ReferenceBlock m) (hb : ¬p b) : B b = 1 := spectator_contact_one e right b hb
    have hFactor := supported_siteTensor_eq (ι := ReferenceEdgeLocalState e) p B hB
    calc
      _ = (4 : ℂ) • siteTensor B := by
        change (4 : ℝ) • siteTensor B = _
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
        rfl
      _ = (4 : ℂ) • liftSiteSupport p (siteTensor (fun b : {b // p b} => B b.val)) :=
        congrArg ((4 : ℂ) • ·) hFactor
      _ = _ := by
        change (4 : ℂ) • L (siteTensor (fun b : {b // p b} => B b.val)) =
          L ((4 : ℂ) • siteTensor (fun b : {b // p b} => B b.val))
        exact (L.map_smul _ _).symm
  change referenceEdgeHamiltonian e = L (referenceEdgeActiveHamiltonian e)
  rw [referenceEdgeHamiltonian, referenceEdgeActiveHamiltonian, map_add, map_add, hBlocks, hContact, hContact]

end

end QMA1D

import QMA1D.ReferenceChainGeometry
import QMA1D.ReferenceLocalXYZ

/-! The two core–mediator contacts as operators on adjacent physical spins. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

/-- The bond across the selected end of a mediator. -/
def referenceContactBond {m : ℕ} (e : Fin m) (right : Bool) : Fin (referenceChainLength m - 1) :=
  ⟨13 * e.val + (if right then 12 else 2), by
    have he := e.isLt
    unfold referenceChainLength
    cases right <;> simp <;> omega⟩

theorem referenceContact_left_core {m : ℕ} (e : Fin m) :
    bondLeft (referenceContactBond e false) = referencePhysicalPosition (.inl e.castSucc) (2 : Fin 3) := rfl

theorem referenceContact_left_mediator {m : ℕ} (e : Fin m) :
    bondRight (referenceContactBond e false) = referencePhysicalPosition (.inr e) (0 : Fin 10) := by
  apply Fin.ext
  rfl

theorem referenceContact_right_mediator {m : ℕ} (e : Fin m) :
    bondLeft (referenceContactBond e true) = referencePhysicalPosition (.inr e) (9 : Fin 10) := by
  apply Fin.ext
  rfl

theorem referenceContact_right_core {m : ℕ} (e : Fin m) :
    bondRight (referenceContactBond e true) = referencePhysicalPosition (.inl e.succ) (0 : Fin 3) := by
  apply Fin.ext
  change 13 * e.val + 12 + 1 = 13 * (e.val + 1) + 0
  omega

private theorem referenceContact_eq_product {m : ℕ} (e : Fin m) (right : Bool) :
    referenceContact e right =
      (4 : ℝ) •
        (liftSite (ι := @ReferenceBlockState m) (.inl (referenceNeighborCore e right))
          (embedSite (referenceContactCoreSite right) (referenceContactCoreProjector right)) *
        liftSite (ι := @ReferenceBlockState m) (.inr e)
          (embedSite (referenceContactMediatorSite right) (referenceMinus (referenceContactAxis right)))) := by
  unfold referenceContact liftSite
  rw [siteTensor_mul]
  congr 2
  funext b
  cases b with
  | inl c =>
      by_cases h : c = referenceNeighborCore e right
      · subst c
        simp [referenceContactLocal]
      · simp [referenceContactLocal, h]
  | inr k =>
      by_cases h : k = e
      · subst k
        simp [referenceContactLocal]
      · simp [referenceContactLocal, h]

private theorem liftSitePair_mul_ref {σ : Type*} [Fintype σ] [DecidableEq σ]
    {ι : σ → Type*} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] (a b : σ) (hab : a ≠ b)
    (A B : Matrix (ι a × ι b) (ι a × ι b) ℂ) :
    liftSitePair a b hab A * liftSitePair a b hab B = liftSitePair a b hab (A * B) := by
  simp only [liftSitePair, liftSiteSupport, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]

set_option maxHeartbeats 600000 in
private theorem embedSite_mul_endpoint {N : ℕ} (e : Fin (N - 1))
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    embedSite (bondLeft e) A * embedSite (bondRight e) B = embedBond e (A ⊗ₖ B) ∧
    embedSite (bondRight e) B * embedSite (bondLeft e) A = embedBond e (A ⊗ₖ B) := by
  let a := bondLeft e
  let b := bondRight e
  have hab : a ≠ b := by
    intro h
    have hh := congrArg Fin.val h
    change e.val = e.val + 1 at hh
    omega
  have hl : embedSite a A = liftSitePair (ι := fun _ => Fin 2) a b hab (A ⊗ₖ 1) :=
    ((liftSitePair_tensor_one (ι := fun _ => Fin 2) a b hab A).trans (liftSite_eq_embedSite a A)).symm
  have hr : embedSite b B = liftSitePair (ι := fun _ => Fin 2) a b hab (1 ⊗ₖ B) :=
    ((liftSitePair_one_tensor (ι := fun _ => Fin 2) a b hab B).trans (liftSite_eq_embedSite b B)).symm
  change embedSite a A * embedSite b B = _ ∧ embedSite b B * embedSite a A = _
  rw [hl, hr]
  constructor
  · rw [liftSitePair_mul_ref a b hab, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    exact liftSitePair_embedBond e hab _
  · rw [liftSitePair_mul_ref a b hab, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    exact liftSitePair_embedBond e hab _

private theorem referenceOrderMatrix_contact_product {m : ℕ} (e : Fin m) (right : Bool) :
    referenceOrderMatrix m (referenceContact e right) =
      (4 : ℂ) •
      (embedSite (referencePhysicalPosition (.inl (referenceNeighborCore e right)) (referenceContactCoreSite right))
        (referenceContactCoreProjector right) *
        embedSite (referencePhysicalPosition (.inr e) (referenceContactMediatorSite right))
          (referenceMinus (referenceContactAxis right))) := by
  have h4 (A : Matrix (ReferenceChainState m) (ReferenceChainState m) ℂ) :
      (4 : ℝ) • A = (4 : ℂ) • A := by
    ext x y
    norm_num [Complex.real_smul]
  have hMul (A B : Matrix (ReferenceChainState m) (ReferenceChainState m) ℂ) :
      referenceOrderMatrix m (A * B) = referenceOrderMatrix m A * referenceOrderMatrix m B := by
    simp only [referenceOrderMatrix_apply, Matrix.submatrix_mul_equiv]
  rw [referenceContact_eq_product, h4, map_smul, hMul, referenceOrder_liftSite_embedSite,
    referenceOrder_liftSite_embedSite]

theorem referenceOrder_contact_left {m : ℕ} (e : Fin m) :
    referenceOrderMatrix m (referenceContact e false) =
      (4 : ℂ) • embedBond (referenceContactBond e false) (referencePlus .Z ⊗ₖ referenceMinus .Z) := by
  rw [referenceOrderMatrix_contact_product]
  change (4 : ℂ) • (embedSite (referencePhysicalPosition (.inl e.castSucc) (2 : Fin 3)) (referencePlus .Z) *
    embedSite (referencePhysicalPosition (.inr e) (0 : Fin 10)) (referenceMinus .Z)) = _
  rw [← referenceContact_left_core, ← referenceContact_left_mediator, (embedSite_mul_endpoint _ _ _).1]

theorem referenceOrder_contact_right {m : ℕ} (e : Fin m) :
    referenceOrderMatrix m (referenceContact e true) =
      (4 : ℂ) • embedBond (referenceContactBond e true) (referenceMinus .X ⊗ₖ referenceMinus .X) := by
  rw [referenceOrderMatrix_contact_product]
  change (4 : ℂ) • (embedSite (referencePhysicalPosition (.inl e.succ) (0 : Fin 3)) (referenceMinus .X) *
    embedSite (referencePhysicalPosition (.inr e) (9 : Fin 10)) (referenceMinus .X)) = _
  rw [← referenceContact_right_core, ← referenceContact_right_mediator, (embedSite_mul_endpoint _ _ _).2]

end
end QMA1D

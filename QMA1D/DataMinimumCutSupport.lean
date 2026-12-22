import QMA1D.SitePairPullback
import QMA1D.SitePenaltyBounds
import QMA1D.MediatorPathSupport

/-! Relabel a spin configuration into the two segments at a cut. -/

namespace QMA1D

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

abbrev CutConfig (p : σ → Prop) := (Subtype p → Fin 2) × (Subtype (fun i => ¬p i) → Fin 2)

def cutConfigEquiv (p : σ → Prop) [DecidablePred p] : (σ → Fin 2) ≃ CutConfig p :=
  Equiv.piEquivPiSubtypeProd p (fun _ => Fin 2)

private theorem cutConfig_left {p : σ → Prop} [DecidablePred p] (x : CutConfig p) {i : σ} (hi : p i) :
    (cutConfigEquiv p).symm x i = x.1 ⟨i, hi⟩ :=
  congrFun (congrArg Prod.fst ((cutConfigEquiv p).apply_symm_apply x)) ⟨i, hi⟩

private theorem cutConfig_right {p : σ → Prop} [DecidablePred p] (x : CutConfig p) {i : σ} (hi : ¬p i) :
    (cutConfigEquiv p).symm x i = x.2 ⟨i, hi⟩ :=
  congrFun (congrArg Prod.snd ((cutConfigEquiv p).apply_symm_apply x)) ⟨i, hi⟩

private abbrev CutRight (p : σ → Prop) := (Subtype fun i => ¬p i) → Fin 2
private abbrev CutLeft (p : σ → Prop) := Subtype p → Fin 2

theorem cutConfig_liftSite_left (p : σ → Prop) [DecidablePred p] {j : σ} (hj : p j)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.reindex (cutConfigEquiv p) (cutConfigEquiv p) (liftSite (ι := fun _ => Fin 2) j A) =
      liftSite (ι := fun _ => Fin 2) (⟨j, hj⟩ : Subtype p) A ⊗ₖ (1 : Matrix (CutRight p) _ ℂ) := by
  classical
  ext x y : 1
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, liftSite_apply_spectators, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, mul_ite, mul_one, mul_zero, zero_mul, cutConfig_left _ hj, Subtype.forall, ← ite_and]
  have h : (∀ i, i ≠ j → (cutConfigEquiv p).symm x i = (cutConfigEquiv p).symm y i) ↔
      (∀ i : Subtype p, i ≠ ⟨j, hj⟩ → x.1 i = y.1 i) ∧ x.2 = y.2 := by
    constructor
    · intro h
      refine ⟨fun i hi => ?_, funext fun i => ?_⟩
      · simpa only [cutConfig_left _ i.property] using h i (fun he => hi (Subtype.ext he))
      · simpa only [cutConfig_right _ i.property] using h i (fun he => i.property (he.symm ▸ hj))
    · rintro ⟨h, hr⟩ i hi
      by_cases hp : p i
      · rw [cutConfig_left _ hp, cutConfig_left _ hp]
        exact h ⟨i, hp⟩ (fun he => hi (congrArg Subtype.val he))
      · rw [cutConfig_right _ hp, cutConfig_right _ hp, hr]
  simp only [h, and_comm, Subtype.forall]

theorem cutConfig_liftSite_right (p : σ → Prop) [DecidablePred p] {j : σ} (hj : ¬p j)
    (B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.reindex (cutConfigEquiv p) (cutConfigEquiv p) (liftSite (ι := fun _ => Fin 2) j B) =
      (1 : Matrix (CutLeft p) _ ℂ) ⊗ₖ liftSite (ι := fun _ => Fin 2) (⟨j, hj⟩ : Subtype fun i => ¬p i) B := by
  classical
  ext x y : 1
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, liftSite_apply_spectators, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, mul_ite, one_mul, mul_zero, zero_mul, cutConfig_right _ hj, Subtype.forall, ← ite_and]
  have h : (∀ i, i ≠ j → (cutConfigEquiv p).symm x i = (cutConfigEquiv p).symm y i) ↔
      x.1 = y.1 ∧ (∀ i : Subtype fun i => ¬p i, i ≠ ⟨j, hj⟩ → x.2 i = y.2 i) := by
    constructor
    · intro h
      refine ⟨funext fun i => ?_, fun i hi => ?_⟩
      · simpa only [cutConfig_left _ i.property] using h i (fun he => hj (he ▸ i.property))
      · simpa only [cutConfig_right _ i.property] using h i (fun he => hi (Subtype.ext he))
    · rintro ⟨h, h'⟩ i hi
      by_cases hp : p i
      · rw [cutConfig_left _ hp, cutConfig_left _ hp, h]
      · rw [cutConfig_right _ hp, cutConfig_right _ hp]
        exact h' ⟨i, hp⟩ (fun he => hi (congrArg Subtype.val he))
  simp only [h, and_comm, Subtype.forall]

theorem cutConfig_liftPair_left (p : σ → Prop) [DecidablePred p] {a b : σ} (hab : a ≠ b)
    (ha : p a) (hb : p b) (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix.reindex (cutConfigEquiv p) (cutConfigEquiv p) (liftSitePair (ι := fun _ => Fin 2) a b hab A) =
      liftSitePair (ι := fun _ => Fin 2) (⟨a, ha⟩ : Subtype p) ⟨b, hb⟩ (fun he => hab (congrArg Subtype.val he)) A
        ⊗ₖ (1 : Matrix (CutRight p) _ ℂ) := by
  classical
  ext x y : 1
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, liftSitePair_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, mul_ite, mul_one, mul_zero, zero_mul, cutConfig_left _ ha, cutConfig_left _ hb,
    ← ite_and]
  have h : (∀ i, i ≠ a → i ≠ b → (cutConfigEquiv p).symm x i = (cutConfigEquiv p).symm y i) ↔
      (∀ i : Subtype p, i ≠ ⟨a, ha⟩ → i ≠ ⟨b, hb⟩ → x.1 i = y.1 i) ∧ x.2 = y.2 := by
    constructor
    · intro h
      refine ⟨fun i hi hj => ?_, funext fun i => ?_⟩
      · simpa only [cutConfig_left _ i.property] using h i
          (fun he => hi (Subtype.ext he)) (fun he => hj (Subtype.ext he))
      · simpa only [cutConfig_right _ i.property] using h i
          (fun he => i.property (he.symm ▸ ha)) (fun he => i.property (he.symm ▸ hb))
    · rintro ⟨h, hr⟩ i hi hj
      by_cases hp : p i
      · rw [cutConfig_left _ hp, cutConfig_left _ hp]
        exact h ⟨i, hp⟩ (fun he => hi (congrArg Subtype.val he)) (fun he => hj (congrArg Subtype.val he))
      · rw [cutConfig_right _ hp, cutConfig_right _ hp, hr]
  simp only [h, and_comm]

theorem cutConfig_liftPair_right (p : σ → Prop) [DecidablePred p] {a b : σ} (hab : a ≠ b)
    (ha : ¬p a) (hb : ¬p b) (B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix.reindex (cutConfigEquiv p) (cutConfigEquiv p) (liftSitePair (ι := fun _ => Fin 2) a b hab B) =
      (1 : Matrix (CutLeft p) _ ℂ) ⊗ₖ liftSitePair (ι := fun _ => Fin 2) (⟨a, ha⟩ : Subtype fun i => ¬p i)
        ⟨b, hb⟩ (fun he => hab (congrArg Subtype.val he)) B := by
  classical
  ext x y : 1
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, liftSitePair_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, mul_ite, one_mul, mul_zero, zero_mul, cutConfig_right _ ha, cutConfig_right _ hb,
    ← ite_and]
  have h : (∀ i, i ≠ a → i ≠ b → (cutConfigEquiv p).symm x i = (cutConfigEquiv p).symm y i) ↔
      x.1 = y.1 ∧ (∀ i : Subtype fun i => ¬p i, i ≠ ⟨a, ha⟩ → i ≠ ⟨b, hb⟩ → x.2 i = y.2 i) := by
    constructor
    · intro h
      refine ⟨funext fun i => ?_, fun i hi hj => ?_⟩
      · simpa only [cutConfig_left _ i.property] using h i
          (fun he => ha (he ▸ i.property)) (fun he => hb (he ▸ i.property))
      · simpa only [cutConfig_right _ i.property] using h i
          (fun he => hi (Subtype.ext he)) (fun he => hj (Subtype.ext he))
    · rintro ⟨h, h'⟩ i hi hj
      by_cases hp : p i
      · rw [cutConfig_left _ hp, cutConfig_left _ hp, h]
      · rw [cutConfig_right _ hp, cutConfig_right _ hp]
        exact h' ⟨i, hp⟩ (fun he => hi (congrArg Subtype.val he)) (fun he => hj (congrArg Subtype.val he))
  simp only [h, and_comm]

theorem cutConfig_liftPair_product (p : σ → Prop) [DecidablePred p] {a b : σ} (hab : a ≠ b)
    (ha : p a) (hb : ¬p b) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.reindex (cutConfigEquiv p) (cutConfigEquiv p) (liftSitePair (ι := fun _ => Fin 2) a b hab (A ⊗ₖ B)) =
      liftSite (ι := fun _ => Fin 2) (⟨a, ha⟩ : Subtype p) A ⊗ₖ
        liftSite (ι := fun _ => Fin 2) (⟨b, hb⟩ : Subtype fun i => ¬p i) B := by
  classical
  ext x y : 1
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, liftSitePair_apply, liftSite_apply_spectators,
    Matrix.kroneckerMap_apply, ite_mul, mul_ite, mul_zero, zero_mul, cutConfig_left _ ha, cutConfig_right _ hb,
    Subtype.forall, ← ite_and]
  have h : (∀ i, i ≠ a → i ≠ b → (cutConfigEquiv p).symm x i = (cutConfigEquiv p).symm y i) ↔
      (∀ i : Subtype p, i ≠ ⟨a, ha⟩ → x.1 i = y.1 i) ∧
      (∀ i : Subtype fun i => ¬p i, i ≠ ⟨b, hb⟩ → x.2 i = y.2 i) := by
    constructor
    · intro h
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · simpa only [cutConfig_left _ i.property] using h i
          (fun he => hi (Subtype.ext he)) (fun he => hb (he ▸ i.property))
      · simpa only [cutConfig_right _ i.property] using h i
          (fun he => i.property (he.symm ▸ ha)) (fun he => hi (Subtype.ext he))
    · rintro ⟨hL, hR⟩ i hi hj
      by_cases hp : p i
      · rw [cutConfig_left _ hp, cutConfig_left _ hp]
        exact hL ⟨i, hp⟩ (fun he => hi (congrArg Subtype.val he))
      · rw [cutConfig_right _ hp, cutConfig_right _ hp]
        exact hR ⟨i, hp⟩ (fun he => hj (congrArg Subtype.val he))
  simp only [h, and_comm, Subtype.forall]

theorem liftQubitPair_posSemidef (a b : σ) (hab : a ≠ b)
    {P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hP : P.PosSemidef) :
    (liftSitePair (ι := fun _ => Fin 2) a b hab P).PosSemidef := by
  unfold liftSitePair liftSiteSupport
  exact ((hP.submatrix _).kronecker Matrix.PosSemidef.one).submatrix _

theorem posSemidef_sum_mulVec_eq_zero_iff {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (A : κ → Matrix ι ι ℂ) (hA : ∀ i ∈ s, (A i).PosSemidef) (v : ι → ℂ) :
    (∑ i ∈ s, A i).mulVec v = 0 ↔ ∀ i ∈ s, (A i).mulVec v = 0 := by
  constructor
  · intro h i hi
    have hSum := (Matrix.posSemidef_sum s hA).dotProduct_mulVec_zero_iff.mpr h
    rw [Matrix.sum_mulVec, dotProduct_sum] at hSum
    exact (hA i hi).dotProduct_mulVec_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j hj => (hA j hj).dotProduct_mulVec_nonneg v).mp hSum i hi)
  · intro h
    rw [Matrix.sum_mulVec]
    exact Finset.sum_eq_zero h

theorem posSemidef_add_mulVec_eq_zero_iff {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (v : ι → ℂ) :
    (A + B).mulVec v = 0 ↔ A.mulVec v = 0 ∧ B.mulVec v = 0 := by
  constructor
  · intro h
    have hTotal := (hA.add hB).dotProduct_mulVec_zero_iff.mpr h
    rw [Matrix.add_mulVec, dotProduct_add] at hTotal
    have hBoth := (add_eq_zero_iff_of_nonneg (hA.dotProduct_mulVec_nonneg v) (hB.dotProduct_mulVec_nonneg v)).mp hTotal
    exact ⟨hA.dotProduct_mulVec_zero_iff.mp hBoth.1, hB.dotProduct_mulVec_zero_iff.mp hBoth.2⟩
  · rintro ⟨ha, hb⟩
    simp [Matrix.add_mulVec, ha, hb]

end

end QMA1D

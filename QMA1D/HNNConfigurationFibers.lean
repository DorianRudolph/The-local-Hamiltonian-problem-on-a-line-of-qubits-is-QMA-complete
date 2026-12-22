import QMA1D.HNNPenaltyGap
import QMA1D.HNNLocalTransitionUnitary
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! A configuration fiber factors into its two active sites and the unchanged spectators. -/

namespace QMA1D

open Matrix
open scoped Kronecker

abbrev HNNConfigurationFiber (length : ℕ) (c : ℕ → HNNLabel) :=
  {x : HNNPhysicalBasis length // ∀ j : Fin length, (x j).label=c j.val}

abbrev HNNPairSpectator {length : ℕ} (a b : Fin length) := {i : Fin length // i≠a ∧ i≠b}

abbrev HNNConfigurationSpectators {length : ℕ} (a b : Fin length) (c : ℕ → HNNLabel) :=
  (i : HNNPairSpectator a b) → {x : HNNBasis // x.label=c i.val.val}

def hnnConfigurationSpectators_relabel {length : ℕ} {a b : Fin length} {c d : ℕ → HNNLabel}
    (h : ∀ i : HNNPairSpectator a b, d i.val.val=c i.val.val) :
    HNNConfigurationSpectators a b d ≃ HNNConfigurationSpectators a b c where
  toFun x i := ⟨(x i).val,(x i).property.trans (h i)⟩
  invFun x i := ⟨(x i).val,(x i).property.trans (h i).symm⟩
  left_inv x := by funext i; rfl
  right_inv x := by funext i; rfl

private def hnnConfigurationAssemble {length : ℕ} {a b : Fin length} {c : ℕ → HNNLabel} {p : HNNPair}
    (hp : (c a.val,c b.val)=p) (x : HNNPairFiber p × HNNConfigurationSpectators a b c) : HNNConfigurationFiber length c := by
  let u (i : Fin length) : HNNBasis :=
    if h : i=a then x.1.val.1 else if h' : i=b then x.1.val.2 else (x.2 ⟨i,h,h'⟩).val
  refine ⟨u,?_⟩
  intro i
  by_cases h : i=a
  · subst i
    rw [show u a=x.1.val.1 by simp [u]]
    exact (congrArg Prod.fst x.1.property).trans (congrArg Prod.fst hp.symm)
  · by_cases h' : i=b
    · subst i
      rw [show u b=x.1.val.2 by simp [u,h]]
      exact (congrArg Prod.snd x.1.property).trans (congrArg Prod.snd hp.symm)
    · simpa only [u,dif_neg h,dif_neg h'] using (x.2 ⟨i,h,h'⟩).property

def hnnConfigurationFiber_factor {length : ℕ} (a b : Fin length) (hab : a≠b)
    (c : ℕ → HNNLabel) (p : HNNPair) (hp : (c a.val,c b.val)=p) :
    HNNConfigurationFiber length c ≃ HNNPairFiber p × HNNConfigurationSpectators a b c where
  toFun x := ⟨⟨(x.val a,x.val b),(Prod.ext (x.property a) (x.property b)).trans hp⟩,
    fun i => ⟨x.val i.val,x.property i.val⟩⟩
  invFun := hnnConfigurationAssemble hp
  left_inv x := by
    apply Subtype.ext
    funext j
    by_cases h : j=a
    · subst j
      simp [hnnConfigurationAssemble]
    · by_cases h' : j=b
      · subst j
        simp [hnnConfigurationAssemble,h]
      · simp [hnnConfigurationAssemble,h,h']
  right_inv x := by
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · simp [hnnConfigurationAssemble]
      · simp [hnnConfigurationAssemble,Ne.symm hab]
    · funext i
      apply Subtype.ext
      simp [hnnConfigurationAssemble,i.property.1,i.property.2]

noncomputable section

def hnnConfigurationTransition {length : ℕ} (a b : Fin length)
    (c d : ℕ → HNNLabel) (r : HNNRule) (G : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (HNNConfigurationFiber length d) (HNNConfigurationFiber length c) ℂ :=
  fun y x =>
    if ∀ j : HNNPairSpectator a b, y.val j.val=x.val j.val then
      hnnRuleTransition r G (y.val a,y.val b) (x.val a,x.val b)
    else 0

theorem hnnConfigurationTransition_tensor {length : ℕ} (a b : Fin length) (hab : a≠b)
    {c d : ℕ → HNNLabel} (r : HNNRule) (G : Matrix (Fin 4) (Fin 4) ℂ)
    (hC : (c a.val,c b.val)=r.rewrite.fromPair) (hD : (d a.val,d b.val)=r.rewrite.toPair)
    (hRest : ∀ j : HNNPairSpectator a b, d j.val.val=c j.val.val) :
    let e := hnnConfigurationFiber_factor a b hab c _ hC
    let f := (hnnConfigurationFiber_factor a b hab d _ hD).trans
      ((Equiv.refl _).prodCongr (hnnConfigurationSpectators_relabel hRest))
    hnnConfigurationTransition a b c d r G =
      (hnnPairTransitionBlock r G ⊗ₖ (1 : Matrix (HNNConfigurationSpectators a b c) _ ℂ)).submatrix f e := by
  dsimp only
  ext y x : 1
  let e := hnnConfigurationFiber_factor a b hab c _ hC
  let f := (hnnConfigurationFiber_factor a b hab d _ hD).trans
    ((Equiv.refl _).prodCongr (hnnConfigurationSpectators_relabel hRest))
  have hEq : (f y).2=(e x).2 ↔ ∀ j : HNNPairSpectator a b, y.val j.val=x.val j.val := by
    refine ⟨fun h j => congrArg (fun u : HNNConfigurationSpectators a b c => (u j).val) h,
      fun h => funext (fun j => Subtype.ext (h j))⟩
  change (if ∀ j : HNNPairSpectator a b, y.val j.val=x.val j.val then
      hnnRuleTransition r G (y.val a,y.val b) (x.val a,x.val b) else 0) =
    ((hnnPairTransitionBlock r G) ⊗ₖ (1 : Matrix (HNNConfigurationSpectators a b c) _ ℂ)) (f y) (e x)
  rw [Matrix.kronecker_apply,Matrix.one_apply]
  change _ = hnnRuleTransition r G (y.val a,y.val b) (x.val a,x.val b) * (if (f y).2=(e x).2 then 1 else 0)
  by_cases h : ∀ j : HNNPairSpectator a b, y.val j.val=x.val j.val
  · simp only [if_pos h,if_pos (hEq.mpr h),mul_one]
  · simp only [if_neg h,if_neg (fun he => h (hEq.mp he)),mul_zero]

theorem hnnConfigurationTransition_isometries {length : ℕ} (a b : Fin length) (hab : a≠b)
    {c d : ℕ → HNNLabel} (r : HNNRule) (G : Matrix (Fin 4) (Fin 4) ℂ) (hG : Gᴴ*G=1)
    (hC : (c a.val,c b.val)=r.rewrite.fromPair) (hD : (d a.val,d b.val)=r.rewrite.toPair)
    (hRest : ∀ j : HNNPairSpectator a b, d j.val.val=c j.val.val) :
    let U := hnnConfigurationTransition a b c d r G
    Uᴴ*U=1 ∧ U*Uᴴ=1 := by
  dsimp only
  obtain ⟨hLeft,hRight⟩ := hnnPairTransitionBlock_isometries r G hG
  rw [hnnConfigurationTransition_tensor a b hab r G hC hD hRest,Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,hLeft,hRight,
    Matrix.one_mul,Matrix.one_kronecker_one,Matrix.one_kronecker_one,
    Matrix.submatrix_one_equiv,Matrix.submatrix_one_equiv]
  exact ⟨rfl,rfl⟩

end
end QMA1D

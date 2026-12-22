import QMA1D.PhysicalMediatorPath
import QMA1D.OrderedSiteContact
import QMA1D.DataAuxBonds

/-! Ungroup each physical mediator sector into its actual one-block and two-block terms. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

abbrev pathMediatorBlock {n : ℕ} (e : Fin (n - 1)) : PathParentBlock n :=
  .inr (.inl e)

private def liftSiteLinear {σ : Type*} [Fintype σ] [DecidableEq σ]
    {ι : σ → Type*} [∀ j, DecidableEq (ι j)] (j : σ) :
    Matrix (ι j) (ι j) ℂ →ₗ[ℂ] Matrix (∀ k, ι k) (∀ k, ι k) ℂ where
  toFun := liftSite j
  map_add' A B := by
    ext x y
    simp only [liftSite_apply_spectators, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c A := by
    ext x y
    simp only [liftSite_apply_spectators, Matrix.smul_apply, RingHom.id_apply, smul_ite, smul_zero]

/-- Insert one mediator-sector operator in the physical block product. -/
def pathPhysicalMediatorLift {n : ℕ} (e : Fin (n - 1)) :
    Matrix PhysicalMediatorCluster PhysicalMediatorCluster ℂ →ₗ[ℂ]
      Matrix (PathPhysicalConfig n) (PathPhysicalConfig n) ℂ :=
  let f := (pathPhysicalToClusters n).symm
  (Matrix.reindexLinearEquiv ℂ ℂ f f).toLinearMap.comp (liftSiteLinear (ι := PhysicalMediatorFiber n) (some e))

theorem pathPhysicalMediatorLifts_sum {n : ℕ}
    (A : Fin (n - 1) → Matrix PhysicalMediatorCluster PhysicalMediatorCluster ℂ) :
    pathPhysicalMediatorLifts A = ∑ e, pathPhysicalMediatorLift e (A e) := by
  let f := (pathPhysicalToClusters n).symm
  change Matrix.reindexLinearEquiv ℂ ℂ f f (∑ e, liftSite (ι := PhysicalMediatorFiber n) (some e) (A e)) =
    ∑ e, Matrix.reindexLinearEquiv ℂ ℂ f f (liftSite (ι := PhysicalMediatorFiber n) (some e) (A e))
  rw [map_sum]

private theorem pathMediatorSpectators_iff {n : ℕ} (e : Fin (n - 1)) (x y : PathPhysicalConfig n) :
    (∀ j : {i // i ≠ some e}, pathPhysicalToClusters n x j = pathPhysicalToClusters n y j) ↔
      (∀ b, b ≠ pathAuxContactBlock e false → b ≠ pathAuxContactBlock e true →
        b ≠ pathMediatorBlock e → x b = y b) := by
  constructor
  · intro h b hl hr hm
    rcases b with i | f | ⟨f, side⟩
    · exact congrFun (h ⟨none, by simp⟩) i
    · have hf : f ≠ e := fun he => hm (by rw [he])
      exact congrArg Prod.snd (h ⟨some f, by simpa only [ne_eq, Option.some.injEq] using hf⟩)
    · cases side
      · have hf : f ≠ e := fun he => hl (by rw [he])
        exact congrArg (fun z : PhysicalMediatorCluster => z.1.1)
          (h ⟨some f, by simpa only [ne_eq, Option.some.injEq] using hf⟩)
      · have hf : f ≠ e := fun he => hr (by rw [he])
        exact congrArg (fun z : PhysicalMediatorCluster => z.1.2)
          (h ⟨some f, by simpa only [ne_eq, Option.some.injEq] using hf⟩)
  · rintro h ⟨_ | f, hne⟩
    · funext i
      exact h (.inl i) Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr
    · have hf : f ≠ e := fun he => hne (congrArg some he)
      have hl := h (pathAuxContactBlock f false) (by simp [hf]) (by simp) (by simp)
      have hr := h (pathAuxContactBlock f true) (by simp) (by simp [hf]) (by simp)
      have hm := h (pathMediatorBlock f) (by simp) (by simp) (by simp [hf])
      exact congrArg₂ Prod.mk (congrArg₂ Prod.mk hl hr) hm

open scoped Classical in
private theorem pathPhysicalMediatorLift_apply {n : ℕ} (e : Fin (n - 1))
    (A : Matrix PhysicalMediatorCluster PhysicalMediatorCluster ℂ) (x y : PathPhysicalConfig n) :
    pathPhysicalMediatorLift e A x y =
      if ∀ b, b ≠ pathAuxContactBlock e false → b ≠ pathAuxContactBlock e true →
          b ≠ pathMediatorBlock e → x b = y b
      then A ((x (pathAuxContactBlock e false), x (pathAuxContactBlock e true)), x (pathMediatorBlock e))
        ((y (pathAuxContactBlock e false), y (pathAuxContactBlock e true)), y (pathMediatorBlock e))
      else 0 := by
  change (liftSite (ι := PhysicalMediatorFiber n) (some e) A)
      (pathPhysicalToClusters n x) (pathPhysicalToClusters n y) = _
  rw [liftSite_apply_spectators]
  exact ite_cond_congr (propext (pathMediatorSpectators_iff e x y))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem pathPhysicalMediatorLift_left_pair {n : ℕ} (e : Fin (n - 1))
    (A : Matrix (Fin (2 ^ 63)) (Fin (2 ^ 63)) ℂ) (C : Matrix (Fin (2 ^ medD)) (Fin (2 ^ medD)) ℂ) :
    pathPhysicalMediatorLift e ((A ⊗ₖ (1 : Matrix (Fin (2 ^ 63)) (Fin (2 ^ 63)) ℂ)) ⊗ₖ C) =
      liftSitePair (ι := fun d : PathParentBlock n => Fin (2 ^ pathParentBlockLength d))
        (pathAuxContactBlock e false) (pathMediatorBlock e) (by simp) (A ⊗ₖ C) := by
  ext x y
  let l := pathAuxContactBlock e false
  let r := pathAuxContactBlock e true
  let m := pathMediatorBlock e
  have h : ((∀ b, b ≠ l → b ≠ r → b ≠ m → x b = y b) ∧ x r = y r) ↔
      (∀ b, b ≠ l → b ≠ m → x b = y b) := by
    constructor
    · rintro ⟨hs, he⟩ b hl hm
      by_cases hr : b = r
      · subst b
        exact he
      · exact hs b hl hr hm
    · exact fun hs => ⟨fun b hl _ hm => hs b hl hm, hs r (by simp [r, l]) (by simp [r, m])⟩
  dsimp only [l, r, m] at h
  simp only [pathPhysicalMediatorLift_apply, liftSitePair_apply, Matrix.kronecker_apply, Matrix.one_apply,
    ite_mul, mul_ite, mul_one, mul_zero, zero_mul, ← ite_and, h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem pathPhysicalMediatorLift_right_pair {n : ℕ} (e : Fin (n - 1))
    (A : Matrix (Fin (2 ^ 63)) (Fin (2 ^ 63)) ℂ) (C : Matrix (Fin (2 ^ medD)) (Fin (2 ^ medD)) ℂ) :
    pathPhysicalMediatorLift e (((1 : Matrix (Fin (2 ^ 63)) (Fin (2 ^ 63)) ℂ) ⊗ₖ A) ⊗ₖ C) =
      liftSitePair (ι := fun d : PathParentBlock n => Fin (2 ^ pathParentBlockLength d))
        (pathMediatorBlock e) (pathAuxContactBlock e true) (by simp) (C ⊗ₖ A) := by
  ext x y
  let l := pathAuxContactBlock e false
  let r := pathAuxContactBlock e true
  let m := pathMediatorBlock e
  have h : ((∀ b, b ≠ l → b ≠ r → b ≠ m → x b = y b) ∧ x l = y l) ↔
      (∀ b, b ≠ m → b ≠ r → x b = y b) := by
    constructor
    · rintro ⟨hs, he⟩ b hm hr
      by_cases hl : b = l
      · subst b
        exact he
      · exact hs b hl hr hm
    · exact fun hs => ⟨fun b _ hr hm => hs b hm hr, hs l (by simp [l, m]) (by simp [l, r])⟩
  dsimp only [l, r, m] at h
  simp only [pathPhysicalMediatorLift_apply, liftSitePair_apply, Matrix.kronecker_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, ← ite_and, h]
  congr 1
  exact mul_comm _ _

end
end QMA1D

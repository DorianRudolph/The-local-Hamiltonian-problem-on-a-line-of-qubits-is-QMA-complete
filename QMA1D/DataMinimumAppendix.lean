import QMA1D.DataMinimumEntangledCase
import QMA1D.DataMinimumSingularPenalty
import QMA1D.DataMinimumProductCoordinates
import QMA1D.DataMinimumCutSupport

/-! The minimum size of a direct frustration-free eight-dimensional data block. -/

namespace QMA1D

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

private abbrev BinaryMatrix := Matrix (Fin 2) (Fin 2) ℂ
private abbrev BinaryBond := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

private theorem consecutiveSites_ne {n : ℕ} (i : Fin n) : i.castSucc ≠ i.succ := by
  intro h
  have h' := congrArg Fin.val h
  simp only [Fin.val_castSucc, Fin.val_succ] at h'
  omega

/-- Put a single-spin penalty at its position in the open data block. -/
def dataSitePenalty {n : ℕ} (j : Fin (n + 1)) (A : BinaryMatrix) :
    Matrix (SpinConfig 2 (n + 1)) (SpinConfig 2 (n + 1)) ℂ :=
  liftSite (ι := fun _ => Fin 2) j A

/-- Put a two-spin penalty on the adjacent pair indexed by `i`. -/
def dataBondPenalty {n : ℕ} (i : Fin n) (A : BinaryBond) :
    Matrix (SpinConfig 2 (n + 1)) (SpinConfig 2 (n + 1)) ℂ :=
  liftSitePair (ι := fun _ => Fin 2) i.castSucc i.succ (consecutiveSites_ne i) A

private theorem reindex_mulVec_comp {ι κ δ ρ : Type*} [Fintype κ] [Fintype ρ]
    (e : ι ≃ δ) (f : κ ≃ ρ) (M : Matrix ι κ ℂ) (v : ρ → ℂ) :
    (Matrix.reindex e f M).mulVec v = M.mulVec (v ∘ f) ∘ e.symm := by
  funext x
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, Function.comp_apply]
  exact Fintype.sum_equiv f.symm _ _ (fun y => by simp)

private theorem reindex_mulVec_zero_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A : Matrix ι ι ℂ) (v : κ → ℂ) :
    (Matrix.reindex e e A).mulVec v = 0 ↔ A.mulVec (v ∘ e) = 0 := by
  rw [reindex_mulVec_comp]
  constructor
  · intro h
    funext x
    simpa only [Function.comp_apply, Equiv.symm_apply_apply, Pi.zero_apply] using congrFun h (e x)
  · intro h
    rw [h]
    rfl

set_option maxHeartbeats 2400000 in
private theorem eightDimensionalDataCode_product_bond_impossible {n : ℕ}
    (site : Fin (n + 1) → BinaryMatrix) (bond : Fin n → BinaryBond)
    (hSite : ∀ i, (site i).PosSemidef) (hBond : ∀ j, (bond j).PosSemidef)
    (C : Matrix (SpinConfig 2 (n + 1)) (Fin 8) ℂ) (hC : Cᴴ * C = 1)
    (hRange : ∀ v, (∃ w, C.mulVec w = v) ↔
      (∀ j, (dataSitePenalty j (site j)).mulVec v = 0) ∧ (∀ j, (dataBondPenalty j (bond j)).mulVec v = 0))
    (O₀ O₁ : BinaryMatrix) (hLeft : FullEndpointMoments (matrixPullback C (dataSitePenalty 0 O₀)))
    (hRight : FullEndpointMoments (matrixPullback C (dataSitePenalty (Fin.last n) O₁)))
    (k : Fin n) (P Q : BinaryMatrix) (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (hPQ : bond k = P ⊗ₖ Q) : False := by
  classical
  let p (j : Fin (n + 1)) := j.val ≤ k.val
  let e := cutConfigEquiv p
  let α := Subtype p → Fin 2
  let β := Subtype (fun i => ¬p i) → Fin 2
  let V := Matrix.reindex e (Equiv.refl (Fin 8)) C
  have hV : Vᴴ * V = 1 := by
    dsimp only [V]
    rw [Matrix.conjTranspose_reindex]
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, hC, Matrix.submatrix_one_equiv]
  let Jₗ := {j : Fin n // j.val < k.val}
  let Jᵣ := {j : Fin n // k.val < j.val}
  have hₗ₀ (j : Jₗ) : p j.val.castSucc := by have := j.property; change j.val.val ≤ k.val; omega
  have hₗ₁ (j : Jₗ) : p j.val.succ := by have := j.property; change j.val.val + 1 ≤ k.val; omega
  have hᵣ₀ (j : Jᵣ) : ¬p j.val.castSucc := by have := j.property; change ¬j.val.val ≤ k.val; omega
  have hᵣ₁ (j : Jᵣ) : ¬p j.val.succ := by have := j.property; change ¬j.val.val + 1 ≤ k.val; omega
  let L : Subtype p ⊕ Jₗ → Matrix α α ℂ := Sum.elim (fun j => liftSite j (site j.val)) fun j =>
    liftSitePair (ι := fun _ => Fin 2) ⟨j.val.castSucc, hₗ₀ j⟩ ⟨j.val.succ, hₗ₁ j⟩
      (fun he => consecutiveSites_ne j.val (congrArg Subtype.val he)) (bond j.val)
  let R : Subtype (fun i => ¬p i) ⊕ Jᵣ → Matrix β β ℂ := Sum.elim (fun j => liftSite j (site j.val)) fun j =>
    liftSitePair (ι := fun _ => Fin 2) ⟨j.val.castSucc, hᵣ₀ j⟩ ⟨j.val.succ, hᵣ₁ j⟩
      (fun he => consecutiveSites_ne j.val (congrArg Subtype.val he)) (bond j.val)
  have hL (i : Subtype p ⊕ Jₗ) : (L i).PosSemidef := by
    rcases i with j | j
    · exact liftSite_posSemidef j (hSite j.val)
    · exact liftQubitPair_posSemidef _ _ _ (hBond j.val)
  have hR (i : Subtype (fun i => ¬p i) ⊕ Jᵣ) : (R i).PosSemidef := by
    rcases i with j | j
    · exact liftSite_posSemidef j (hSite j.val)
    · exact liftQubitPair_posSemidef _ _ _ (hBond j.val)
  let AL := ∑ i, L i
  let AR := ∑ i, R i
  have hAL : AL.IsHermitian := (Matrix.posSemidef_sum Finset.univ fun i _ => hL i).isHermitian
  have hAR : AR.IsHermitian := (Matrix.posSemidef_sum Finset.univ fun i _ => hR i).isHermitian
  have hCross₀ : p k.castSucc := Nat.le_refl _
  have hCross₁ : ¬p k.succ := Nat.not_succ_le_self _
  let A : Matrix α α ℂ := liftSite (⟨k.castSucc, hCross₀⟩ : Subtype p) P
  let B : Matrix β β ℂ := liftSite (⟨k.succ, hCross₁⟩ : Subtype fun i => ¬p i) Q
  have hCross : Matrix.reindex e e (dataBondPenalty k (bond k)) = A ⊗ₖ B := by
    rw [hPQ, dataBondPenalty]
    exact cutConfig_liftPair_product p _ hCross₀ hCross₁ P Q
  have hAB : (A ⊗ₖ B).PosSemidef := hCross ▸ (liftQubitPair_posSemidef _ _ (consecutiveSites_ne k) (hBond k)).submatrix e.symm
  have hReL (j : Subtype p ⊕ Jₗ) : ∃ T : Matrix (SpinConfig 2 (n + 1)) _ ℂ,
      (∀ v, (∀ i, (dataSitePenalty i (site i)).mulVec v = 0) →
        (∀ i, (dataBondPenalty i (bond i)).mulVec v = 0) → T.mulVec v = 0) ∧
      Matrix.reindex e e T = L j ⊗ₖ (1 : Matrix β β ℂ) := by
    rcases j with i | i
    · exact ⟨_, fun _ h _ => h i, cutConfig_liftSite_left p i.property (site i)⟩
    · exact ⟨_, fun _ _ h => h i, cutConfig_liftPair_left p _ (hₗ₀ i) (hₗ₁ i) (bond i)⟩
  have hReR (j : Subtype (fun i => ¬p i) ⊕ Jᵣ) : ∃ T : Matrix (SpinConfig 2 (n + 1)) _ ℂ,
      (∀ v, (∀ i, (dataSitePenalty i (site i)).mulVec v = 0) →
        (∀ i, (dataBondPenalty i (bond i)).mulVec v = 0) → T.mulVec v = 0) ∧
      Matrix.reindex e e T = (1 : Matrix α α ℂ) ⊗ₖ R j := by
    rcases j with i | i
    · exact ⟨_, fun _ h _ => h i, cutConfig_liftSite_right p i.property (site i)⟩
    · exact ⟨_, fun _ _ h => h i, cutConfig_liftPair_right p _ (hᵣ₀ i) (hᵣ₁ i) (bond i)⟩
  have hSumL : AL ⊗ₖ (1 : Matrix β β ℂ) = ∑ i, L i ⊗ₖ (1 : Matrix β β ℂ) := by
    ext x y : 1
    simp only [AL, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
  have hSumR : (1 : Matrix α α ℂ) ⊗ₖ AR = ∑ i, (1 : Matrix α α ℂ) ⊗ₖ R i := by
    ext x y : 1
    simp only [AR, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  have hVrange (v : α × β → ℂ) : (∃ w, V.mulVec w = v) ↔
      (AL ⊗ₖ (1 : Matrix β β ℂ)).mulVec v = 0 ∧ ((1 : Matrix α α ℂ) ⊗ₖ AR).mulVec v = 0 ∧
        (A ⊗ₖ B).mulVec v = 0 := by
    have hVcoord : (∃ w, V.mulVec w = v) ↔ ∃ w, C.mulVec w = v ∘ e := by
      constructor
      · rintro ⟨w, hw⟩
        refine ⟨w, ?_⟩
        change (Matrix.reindex e (Equiv.refl (Fin 8)) C).mulVec w = v at hw
        rw [reindex_mulVec_comp] at hw
        change (C.mulVec w) ∘ e.symm = v at hw
        funext i
        simpa only [Function.comp_apply, Equiv.symm_apply_apply] using congrFun hw (e i)
      · rintro ⟨w, hw⟩
        refine ⟨w, ?_⟩
        change (Matrix.reindex e (Equiv.refl (Fin 8)) C).mulVec w = v
        rw [reindex_mulVec_comp]
        change (C.mulVec w) ∘ e.symm = v
        rw [hw, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    rw [hVcoord, hRange, hSumL, hSumR,
      posSemidef_sum_mulVec_eq_zero_iff _ _ (fun i _ => (hL i).kronecker Matrix.PosSemidef.one),
      posSemidef_sum_mulVec_eq_zero_iff _ _ (fun i _ => Matrix.PosSemidef.one.kronecker (hR i)),
      ← hCross, reindex_mulVec_zero_iff]
    constructor
    · rintro ⟨hs, hb⟩
      refine ⟨fun i _ => ?_, fun i _ => ?_, hb k⟩
      · obtain ⟨T, hT, hRe⟩ := hReL i
        exact hRe ▸ (reindex_mulVec_zero_iff e T v).mpr (hT _ hs hb)
      · obtain ⟨T, hT, hRe⟩ := hReR i
        exact hRe ▸ (reindex_mulVec_zero_iff e T v).mpr (hT _ hs hb)
    · rintro ⟨hLeft, hRight, hCut⟩
      refine ⟨fun i => ?_, fun i => ?_⟩
      · apply (reindex_mulVec_zero_iff e _ v).mp
        by_cases hi : p i
        · exact (cutConfig_liftSite_left p hi (site i)).symm ▸ hLeft (Sum.inl ⟨i, hi⟩) (Finset.mem_univ _)
        · exact (cutConfig_liftSite_right p hi (site i)).symm ▸ hRight (Sum.inl ⟨i, hi⟩) (Finset.mem_univ _)
      · by_cases hiₗ : i.val < k.val
        · apply (reindex_mulVec_zero_iff e _ v).mp
          let j : Jₗ := ⟨i, hiₗ⟩
          exact (cutConfig_liftPair_left p _ (hₗ₀ j) (hₗ₁ j) (bond i)).symm ▸ hLeft (Sum.inr j) (Finset.mem_univ _)
        · by_cases hiᵣ : k.val < i.val
          · apply (reindex_mulVec_zero_iff e _ v).mp
            let j : Jᵣ := ⟨i, hiᵣ⟩
            exact (cutConfig_liftPair_right p _ (hᵣ₀ j) (hᵣ₁ j) (bond i)).symm ▸ hRight (Sum.inr j) (Finset.mem_univ _)
          · have he : i = k := Fin.ext (by omega)
            exact he ▸ hCut
  have h0 : p (0 : Fin (n+1)) := Nat.zero_le _
  have h1 : ¬p (Fin.last n) := not_le.mpr k.isLt
  let OL : Matrix α α ℂ := liftSite (⟨0, h0⟩ : Subtype p) O₀
  let OR : Matrix β β ℂ := liftSite (⟨Fin.last n, h1⟩ : Subtype fun i => ¬p i) O₁
  have hLeft' : FullEndpointMoments (matrixPullback V (OL ⊗ₖ (1 : Matrix β β ℂ))) := by
    rw [← cutConfig_liftSite_left p h0 O₀, matrixPullback_reindex]
    exact hLeft
  have hRight' : FullEndpointMoments (matrixPullback V ((1 : Matrix α α ℂ) ⊗ₖ OR)) := by
    rw [← cutConfig_liftSite_right p h1 O₁, matrixPullback_reindex]
    exact hRight
  have absurd := factoredCut_fullEndpointMoments_card_le_one AL AR hAL hAR A B
    (liftSite_isHermitian _ hP) (liftSite_isHermitian _ hQ) hAB OL OR V hV hVrange hLeft' hRight'
  exact (by decide : ¬Fintype.card (Fin 8) ≤ 1) absurd

set_option maxHeartbeats 2000000 in
/-- An eight-dimensional common kernel of positive one-spin and adjacent two-spin penalties
with full compressed endpoint moment spans requires at least seven spins. -/
theorem thm_data_block_minimum {n : ℕ}
    (site : Fin (n + 1) → BinaryMatrix) (bond : Fin n → BinaryBond)
    (hSite : ∀ i, (site i).PosSemidef) (hBond : ∀ j, (bond j).PosSemidef)
    (C : Matrix (SpinConfig 2 (n + 1)) (Fin 8) ℂ) (hC : Cᴴ * C = 1)
    (hRange : ∀ v, (∃ w, C.mulVec w = v) ↔
      (∀ j, (dataSitePenalty j (site j)).mulVec v = 0) ∧ (∀ j, (dataBondPenalty j (bond j)).mulVec v = 0))
    (O₀ O₁ : BinaryMatrix) (hLeft : FullEndpointMoments (matrixPullback C (dataSitePenalty 0 O₀)))
    (hRight : FullEndpointMoments (matrixPullback C (dataSitePenalty (Fin.last n) O₁))) : 7 ≤ n + 1 := by
  have hEntangled (j : Fin n) : ∃ (M : BinaryMatrixˣ) (ψ : Fin 2 × Fin 2 → ℂ),
      (bond j).mulVec ψ = Matrix.vec (M : BinaryMatrix)ᵀ := by
    rcases qubitBond_entangled_range_or_product (bond j) (hBond j).isHermitian with h | ⟨P, Q, hP, hQ, hPQ⟩
    · exact h
    · exact False.elim (eightDimensionalDataCode_product_bond_impossible site bond hSite hBond C hC hRange
        O₀ O₁ hLeft hRight j P Q hP hQ hPQ)
  let S := LinearMap.range C.mulVecLin
  have hCInj : Function.Injective C.mulVecLin := by
    intro x y he
    change C.mulVec x = C.mulVec y at he
    have h := congrArg (Matrix.mulVec Cᴴ) he
    simpa only [Matrix.mulVec_mulVec, hC, Matrix.one_mulVec] using h
  have hDim : Module.finrank ℂ S = 8 := by
    rw [← (LinearEquiv.ofInjective C.mulVecLin hCInj).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  apply eightDimensionalDataCode_entangled_ranges S hDim bond (fun j => (hBond j).isHermitian) hEntangled
  intro j hab v
  obtain ⟨w, hw⟩ := v.property
  exact ((hRange v.val).mp ⟨w, hw⟩).2 j

end

end QMA1D

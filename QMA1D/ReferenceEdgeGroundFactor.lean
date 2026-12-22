import QMA1D.ReferenceEdgeProductEmbedding
import QMA1D.ResponsePhysicalPairInteraction

/-! Factor the full ground encoding into the pair ground code and spectator coordinates. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

private theorem reindex_siteTensor_rect {σ τ : Type*} [Fintype σ] [Fintype τ]
    {ι κ : σ → Type*} {ι' κ' : τ → Type*}
    (e : σ ≃ τ) (f : ∀ j, ι j ≃ ι' (e j)) (g : ∀ j, κ j ≃ κ' (e j))
    (A : ∀ k, Matrix (ι' k) (κ' k) ℂ) :
    Matrix.reindex (e.piCongr f).symm (e.piCongr g).symm (siteTensor A) =
      siteTensor (fun j => (A (e j)).submatrix (f j) (g j)) := by
  ext x y : 1
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, siteTensor_apply]
  symm
  refine Fintype.prod_equiv e _ _ fun j => ?_
  rw [Equiv.piCongr_apply_apply, Equiv.piCongr_apply_apply]

private theorem reindex_siteTensor_split {σ : Type*} [Fintype σ]
    {ι κ : σ → Type*} (p : σ → Prop) [DecidablePred p]
    {α β γ δ : Type*}
    (f : ((j : {i // p i}) → ι j) ≃ α) (g : ((j : {i // p i}) → κ j) ≃ β)
    (u : ((j : {i // ¬p i}) → ι j) ≃ γ) (v : ((j : {i // ¬p i}) → κ j) ≃ δ)
    (A : ∀ j, Matrix (ι j) (κ j) ℂ) :
    Matrix.reindex ((Equiv.piEquivPiSubtypeProd p ι).trans (f.prodCongr u))
      ((Equiv.piEquivPiSubtypeProd p κ).trans (g.prodCongr v)) (siteTensor A) =
      Matrix.reindex f g (siteTensor (fun j : {i // p i} => A j)) ⊗ₖ
        Matrix.reindex u v (siteTensor (fun j : {i // ¬p i} => A j)) := by
  rw [Matrix.kroneckerMap_reindex, siteTensor_split p A]
  let e := Equiv.piEquivPiSubtypeProd p ι
  let d := Equiv.piEquivPiSubtypeProd p κ
  let K := siteTensor (fun j : {i // p i} => A j) ⊗ₖ siteTensor (fun j : {i // ¬p i} => A j)
  change ((Matrix.reindex e.symm d.symm).trans
    (Matrix.reindex (e.trans (f.prodCongr u)) (d.trans (g.prodCongr v)))) K =
      Matrix.reindex (f.prodCongr u) (g.prodCongr v) K
  rw [Matrix.reindex_trans, ← Equiv.trans_assoc, ← Equiv.trans_assoc]
  simp only [Equiv.symm_trans_self, Equiv.refl_trans]

private theorem activeLogicalBlock_type {m : ℕ} (e : Fin m) (b : ReferenceBlock 1) :
    ReferenceLogicalBlock b = ReferenceLogicalBlock (referenceEdgeMap e b) := by
  rcases b with c | f
  · fin_cases c <;> rfl
  · rfl

private def activeLogicalBlockEquiv {m : ℕ} (e : Fin m) (b : ReferenceBlock 1) :
    ReferenceLogicalBlock b ≃ ReferenceLogicalBlock (referenceEdgeActiveIndex e b).val :=
  Equiv.cast (activeLogicalBlock_type e b)

private def activeLogicalCoordinates {m : ℕ} (e : Fin m) :
    (∀ b : ReferenceEdgeActiveBlock e, ReferenceLogicalBlock b.val) ≃ Fin 4 :=
  ((referenceEdgeActiveIndex e).piCongr (activeLogicalBlockEquiv e)).symm.trans
    referencePairLogicalCoordinates.symm

private theorem spectator_is_true {m : ℕ} (e : Fin m) (b : {b // ¬referenceEdgeActivePredicate e b}) :
    referenceEdgeSpectator e b.val = true := by
  cases h : referenceEdgeSpectator e b.val
  · exact (b.property h).elim
  · rfl

private def spectatorLogicalBlockEquiv {m : ℕ} (e : Fin m) (b : {b // ¬referenceEdgeActivePredicate e b}) :
    ReferenceLogicalBlock b.val ≃ ReferenceEdgeLocalState e b.val := by
  apply Equiv.cast
  simp only [ReferenceEdgeLocalState, spectator_is_true e b, partialSiteIndex]

private def spectatorLogicalCoordinates {m : ℕ} (e : Fin m) :
    (∀ b : {b // ¬referenceEdgeActivePredicate e b}, ReferenceLogicalBlock b.val) ≃
      ReferenceEdgeSpectatorState e :=
  Equiv.piCongrRight (spectatorLogicalBlockEquiv e)

/-- Reorder the logical chain as the selected pair of qubits and all spectator labels. -/
def referenceEdgeLogicalCoordinates {m : ℕ} (e : Fin m) :
    ReferenceLogicalState m ≃ Fin 4 × ReferenceEdgeSpectatorState e :=
  (Equiv.piEquivPiSubtypeProd (referenceEdgeActivePredicate e) ReferenceLogicalBlock).trans
    ((activeLogicalCoordinates e).prodCongr (spectatorLogicalCoordinates e))

theorem referenceEdgeLogicalCoordinates_pair {m : ℕ} (e : Fin m) (x : ReferenceLogicalState m) :
    (referenceEdgeLogicalCoordinates e x).1 = finProdFinEquiv (x (Sum.inl e.castSucc), x (Sum.inl e.succ)) := by
  change finProdFinEquiv
    (((referenceEdgeActiveIndex e).piCongr (activeLogicalBlockEquiv e)).symm
      (fun b => x b.val) (Sum.inl 0),
    ((referenceEdgeActiveIndex e).piCongr (activeLogicalBlockEquiv e)).symm
      (fun b => x b.val) (Sum.inl 1)) = _
  rw [Equiv.piCongr_symm_apply]
  rfl

theorem referenceEdgeLogicalCoordinates_spectators_eq {m : ℕ} (e : Fin m) (x y : ReferenceLogicalState m) :
    (referenceEdgeLogicalCoordinates e x).2 = (referenceEdgeLogicalCoordinates e y).2 ↔
      ∀ b : {b // ¬referenceEdgeActivePredicate e b}, x b.val = y b.val := by
  change spectatorLogicalCoordinates e (fun b => x b.val) =
    spectatorLogicalCoordinates e (fun b => y b.val) ↔ _
  rw [(spectatorLogicalCoordinates e).apply_eq_iff_eq, funext_iff]

private def referenceEdgeLogicalBlockCode {m : ℕ} (e : Fin m) (b : ReferenceBlock m) :
    Matrix (ReferenceEdgeLocalState e b) (ReferenceLogicalBlock b) ℂ :=
  partialSiteSecond (referenceGroundBlockCode b) (referenceEdgeSpectator e b)

private theorem activeLogicalBlockCode_reindex {m : ℕ} (e : Fin m) (b : ReferenceBlock 1) :
    (referenceEdgeLogicalBlockCode e (referenceEdgeActiveIndex e b).val).submatrix
      (referenceEdgeActiveLocalEquiv e b) (activeLogicalBlockEquiv e b) =
      referenceGroundBlockCode b := by
  have hTransport {α β ι κ : Type} [DecidableEq κ] (W : Matrix ι κ ℂ)
      (s : Bool) (hs : s = false) (hι : α = ι) (hκ : β = κ)
      (h : α = partialSiteIndex ι κ s) :
      (partialSiteSecond W s).submatrix (Equiv.cast h) (Equiv.cast hκ) =
        W.submatrix (Equiv.cast hι) (Equiv.cast hκ) := by
    subst s
    rfl
  have hPhys : ReferenceBlockState b = ReferenceBlockState (referenceEdgeMap e b) := by
    rcases b with c | f
    · fin_cases c <;> rfl
    · rfl
  unfold referenceEdgeLogicalBlockCode referenceEdgeActiveLocalEquiv activeLogicalBlockEquiv
  refine (hTransport (referenceGroundBlockCode (referenceEdgeMap e b)) _
    (referenceEdgeMap_active e b) hPhys (activeLogicalBlock_type e b) _).trans ?_
  rcases b with c | f
  · fin_cases c <;> rfl
  · rfl

private theorem spectatorLogicalBlockCode_reindex {m : ℕ} (e : Fin m)
    (b : {b // ¬referenceEdgeActivePredicate e b}) :
    (referenceEdgeLogicalBlockCode e b.val).submatrix id (spectatorLogicalBlockEquiv e b).symm = 1 := by
  have hTransport {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (W : Matrix ι κ ℂ)
      (s : Bool) (hs : s = true) (h : κ = partialSiteIndex ι κ s) :
      (partialSiteSecond W s).submatrix id (Equiv.cast h).symm =
        (1 : Matrix (partialSiteIndex ι κ s) (partialSiteIndex ι κ s) ℂ) := by
    subst s
    rfl
  unfold referenceEdgeLogicalBlockCode spectatorLogicalBlockEquiv
  exact hTransport _ _ (spectator_is_true e b) _

private theorem referenceEdgeGroundSplit_reindex {m : ℕ} (e : Fin m) :
    Matrix.reindex (referenceEdgeCoordinates e) (referenceEdgeLogicalCoordinates e)
      (siteTensor (referenceEdgeLogicalBlockCode e)) =
      referencePairGroundCode ⊗ₖ
        (1 : Matrix (ReferenceEdgeSpectatorState e) (ReferenceEdgeSpectatorState e) ℂ) := by
  let p := referenceEdgeActivePredicate e
  let T := referenceEdgeLogicalBlockCode e
  let f := referenceEdgeActiveCoordinates e
  let g : ReferenceLogicalState 1 ≃ (∀ b : ReferenceEdgeActiveBlock e, ReferenceLogicalBlock b.val) :=
    (referenceEdgeActiveIndex e).piCongr (activeLogicalBlockEquiv e)
  have hActive : Matrix.reindex f.symm g.symm (siteTensor (fun b : {b // p b} => T b.val)) =
      referenceGroundEncoding 1 := by
    calc
      _ = siteTensor (fun b => (T (referenceEdgeActiveIndex e b).val).submatrix
            (referenceEdgeActiveLocalEquiv e b) (activeLogicalBlockEquiv e b)) :=
        reindex_siteTensor_rect (ι := ReferenceBlockState (m := 1)) (κ := ReferenceLogicalBlock (m := 1))
          (ι' := fun b : ReferenceEdgeActiveBlock e => ReferenceEdgeLocalState e b.val)
          (κ' := fun b : ReferenceEdgeActiveBlock e => ReferenceLogicalBlock b.val)
          (referenceEdgeActiveIndex e) (referenceEdgeActiveLocalEquiv e)
          (activeLogicalBlockEquiv e) (fun b => T b.val)
      _ = _ := congrArg siteTensor (funext fun b => activeLogicalBlockCode_reindex e b)
  have hPair : Matrix.reindex f.symm (activeLogicalCoordinates e)
      (siteTensor (fun b : {b // p b} => T b.val)) = referencePairGroundCode := by
    calc
      _ = ((Matrix.reindex f.symm g.symm).trans
            (Matrix.reindex (Equiv.refl _) referencePairLogicalCoordinates.symm))
          (siteTensor (fun b : {b // p b} => T b.val)) := by
        rw [Matrix.reindex_trans]
        rfl
      _ = _ := by
        change Matrix.reindex (Equiv.refl _) referencePairLogicalCoordinates.symm
          (Matrix.reindex f.symm g.symm (siteTensor (fun b : {b // p b} => T b.val))) = _
        rw [hActive]
        rfl
  have hSpec : Matrix.reindex (Equiv.refl _) (spectatorLogicalCoordinates e)
      (siteTensor (fun b : {b // ¬p b} => T b.val)) = 1 := by
    have h : Matrix.reindex (Equiv.refl _) (spectatorLogicalCoordinates e)
        (siteTensor (fun b : {b // ¬p b} => T b.val)) =
        siteTensor (fun b : {b // ¬p b} =>
          (T b.val).submatrix id (spectatorLogicalBlockEquiv e b).symm) := by
      ext x y : 1
      rfl
    rw [h]
    simp only [T, spectatorLogicalBlockCode_reindex, siteTensor_one]
  change Matrix.reindex ((Equiv.piEquivPiSubtypeProd p (ReferenceEdgeLocalState e)).trans
      (f.symm.prodCongr (Equiv.refl _))) (referenceEdgeLogicalCoordinates e) (siteTensor T) = _
  rw [referenceEdgeLogicalCoordinates, reindex_siteTensor_split p, hPair, hSpec]

/-- Express the full physical ground encoding through the pair window. -/
theorem referenceEdgeProductEncoding_mul_pairGround {m : ℕ} (e : Fin m) :
    referenceEdgeProductEncoding e * (referencePairGroundCode ⊗ₖ
        (1 : Matrix (ReferenceEdgeSpectatorState e) (ReferenceEdgeSpectatorState e) ℂ)) =
      (referenceGroundEncoding m).submatrix id (referenceEdgeLogicalCoordinates e).symm := by
  rw [← referenceEdgeGroundSplit_reindex e, referenceEdgeProductEncoding,
    Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  have hMul : siteTensor (referenceEdgeBlockCode e) * siteTensor (referenceEdgeLogicalBlockCode e) =
      siteTensor (referenceGroundBlockCode (m := m)) :=
    partialSiteTensors_mul referenceGroundBlockCode (referenceEdgeSpectator e)
  rw [referenceEdgeEncoding, referenceGroundEncoding, hMul]

end

end QMA1D

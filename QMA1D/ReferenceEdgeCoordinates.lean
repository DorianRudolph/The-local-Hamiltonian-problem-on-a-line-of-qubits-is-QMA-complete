import QMA1D.ReferenceEdgeReduction

/-! The three active blocks of each edge have the paper's two-core window coordinates. -/

namespace QMA1D

noncomputable section

abbrev ReferenceEdgeActiveBlock {m : ℕ} (e : Fin m) :=
  {b : ReferenceBlock m // referenceEdgeSpectator e b = false}

def referenceEdgeMap {m : ℕ} (e : Fin m) : ReferenceBlock 1 → ReferenceBlock m
  | .inl c => .inl (if c = 0 then e.castSucc else e.succ)
  | .inr _ => .inr e

theorem referenceEdgeMap_active {m : ℕ} (e : Fin m) (b : ReferenceBlock 1) :
    referenceEdgeSpectator e (referenceEdgeMap e b) = false := by
  rcases b with c | f
  · fin_cases c <;> simp [referenceEdgeMap, referenceEdgeSpectator]
  · simp [referenceEdgeMap, referenceEdgeSpectator]

private theorem referenceEdgeMap_injective {m : ℕ} (e : Fin m) : Function.Injective (referenceEdgeMap e) := by
  have hEnds : e.castSucc ≠ e.succ := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_succ] at hv
    omega
  rintro (c | f) (d | g) h
  · have hc : (if c = 0 then e.castSucc else e.succ) = (if d = 0 then e.castSucc else e.succ) :=
      Sum.inl.inj h
    congr 1
    fin_cases c <;> fin_cases d <;> simp_all
  · have hh : Sum.inl (if c = 0 then e.castSucc else e.succ) = (Sum.inr e : ReferenceBlock m) := h
    exact (Sum.inl_ne_inr hh).elim
  · have hh : (Sum.inr e : ReferenceBlock m) = Sum.inl (if d = 0 then e.castSucc else e.succ) := h
    exact (Sum.inl_ne_inr hh.symm).elim
  · exact congrArg Sum.inr (Subsingleton.elim f g)

/-- The two neighboring cores and the active mediator occur exactly once in the local window. -/
def referenceEdgeActiveIndex {m : ℕ} (e : Fin m) : ReferenceBlock 1 ≃ ReferenceEdgeActiveBlock e :=
  Equiv.ofBijective (fun b => ⟨referenceEdgeMap e b, referenceEdgeMap_active e b⟩) (by
    constructor
    · intro a b h
      exact referenceEdgeMap_injective e (congrArg Subtype.val h)
    · rintro ⟨b, hb⟩
      rcases b with c | f
      · by_cases hL : c = e.castSucc
        · exact ⟨Sum.inl 0, Subtype.ext (by simp [referenceEdgeMap, hL])⟩
        · have hR : c = e.succ := by
            by_contra hn
            simp [referenceEdgeSpectator, hL, hn] at hb
          exact ⟨Sum.inl 1, Subtype.ext (by simp [referenceEdgeMap, hR])⟩
      · have hf : f = e := by simpa [referenceEdgeSpectator] using hb
        exact ⟨Sum.inr 0, Subtype.ext (by simp [referenceEdgeMap, hf])⟩)

def referenceEdgeActiveLocalEquiv {m : ℕ} (e : Fin m) (b : ReferenceBlock 1) :
    ReferenceBlockState b ≃ ReferenceEdgeLocalState e (referenceEdgeActiveIndex e b).val := by
  apply Equiv.cast
  have hb := (referenceEdgeActiveIndex e b).property
  simp only [ReferenceEdgeLocalState, hb, partialSiteIndex]
  change ReferenceBlockState b = ReferenceBlockState (referenceEdgeMap e b)
  rcases b with c | f
  · fin_cases c <;> rfl
  · rfl

abbrev ReferenceEdgeSpectatorState {m : ℕ} (e : Fin m) :=
  ∀ b : {b : ReferenceBlock m // referenceEdgeSpectator e b ≠ false}, ReferenceEdgeLocalState e b.val

/-- Separate the active physical pair from the encoded spectator blocks. -/
def referenceEdgeCoordinates {m : ℕ} (e : Fin m) :
    ReferenceEdgeState e ≃ ReferenceChainState 1 × ReferenceEdgeSpectatorState e :=
  (Equiv.piEquivPiSubtypeProd (fun b => referenceEdgeSpectator e b = false) (ReferenceEdgeLocalState e)).trans
    (Equiv.prodCongr
      ((referenceEdgeActiveIndex e).piCongr (referenceEdgeActiveLocalEquiv e)).symm (Equiv.refl _))

end

end QMA1D

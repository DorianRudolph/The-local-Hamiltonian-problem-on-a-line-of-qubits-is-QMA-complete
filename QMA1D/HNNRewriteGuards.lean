import QMA1D.HNNConfigurationRewrite

/-! When a two-site transition stays in the zero-penalty subspace, its unchanged
neighboring labels satisfy the guards from the computation rules. -/

namespace QMA1D

def HNNRule.changesDivider : HNNRule → Bool
  | .gate | .createBoundaryPusher | .createInteriorPusher | .pushData |
    .removeBoundaryPusher | .removeInteriorPusher => true
  | _ => false

private def hnnNeighborLabelsAllowed (r : HNNRule) (p : HNNPair) : Bool :=
  if r.changesDivider then hnnWithinLabelsAllowed p else hnnAcrossLabelsAllowed p

private theorem hnnRewrite_leftGuard_table : ∀ (r : HNNRule) (a : HNNLabel),
    hnnNeighborLabelsAllowed r (a,r.rewrite.fromPair.1) = true →
    hnnNeighborLabelsAllowed r (a,r.rewrite.toPair.1) = true →
      r.rewrite.leftGuard = none ∨ r.rewrite.leftGuard = some a := by
  decide

private theorem hnnRewrite_rightGuard_table : ∀ (r : HNNRule) (a : HNNLabel),
    hnnNeighborLabelsAllowed r (r.rewrite.fromPair.2,a) = true →
    hnnNeighborLabelsAllowed r (r.rewrite.toPair.2,a) = true →
      r.rewrite.rightGuard = none ∨ r.rewrite.rightGuard = some a := by
  decide

theorem hnnRule_bond_parity (r : HNNRule) (width i : ℕ) (h : r.atBond width i = true) :
    i % 2 = r.changesDivider.toNat := by
  by_cases he : i % 2 = 0
  · cases r <;>
      simp [HNNRule.atBond, hnnBondPosition, he, HNNRule.changesDivider] at h ⊢ <;>
      (repeat' split at h) <;> simp_all
  · have ho : i % 2 = 1 := by omega
    cases r <;>
      simp [HNNRule.atBond, hnnBondPosition, ho, HNNRule.changesDivider] at h ⊢ <;>
      (repeat' split at h) <;> simp_all

private theorem hnnNeighborLabelsAllowed_of_bond (r : HNNRule) (width j : ℕ) (p : HNNPair)
    (hParity : j % 2 + r.changesDivider.toNat = 1)
    (h : hnnAllowedPair (hnnBondPosition width j) p = true) :
    hnnNeighborLabelsAllowed r p = true := by
  have hEven (he : j % 2 = 0) : hnnWithinLabelsAllowed p = true := by
    simp only [hnnBondPosition, he, ite_true] at h
    unfold hnnWithinLabelsAllowed
    split at h
    · simp [h]
    · split at h <;> simp [h]
  have hOdd (ho : j % 2 = 1) : hnnAcrossLabelsAllowed p = true := by
    simp only [hnnBondPosition, ho, Nat.one_ne_zero, ite_false] at h
    unfold hnnAcrossLabelsAllowed
    split at h <;> simp [h]
  cases hDiv : r.changesDivider
  · simp only [hDiv, Bool.toNat_false, add_zero] at hParity
    simpa [hnnNeighborLabelsAllowed, hDiv] using hOdd hParity
  · simp only [hDiv, Bool.toNat_true] at hParity
    simpa [hnnNeighborLabelsAllowed, hDiv] using hEven (by omega)

private theorem hnnRewrite_leftGuard_endpoint : ∀ r : HNNRule,
    hnnLeftAllowed r.rewrite.fromPair.1 = true →
    hnnLeftAllowed r.rewrite.toPair.1 = true → r.rewrite.leftGuard = none := by
  decide

private theorem hnnRewrite_rightGuard_endpoint : ∀ r : HNNRule,
    hnnRightAllowed r.rewrite.fromPair.2 = true →
    hnnRightAllowed r.rewrite.toPair.2 = true → r.rewrite.rightGuard = none := by
  decide

/-- A local off-diagonal hop with both endpoints in the zero-penalty subspace is guarded. -/
theorem hnnRewrite_locallyAllowed_forward_all_positions {r : HNNRule} {width length i : ℕ}
    {c : ℕ → HNNLabel} (hi : i+1 < length) (hBond : r.atBond width i = true)
    (hPair : (c i,c (i+1)) = r.rewrite.fromPair)
    (hBefore : HNNLocallyAllowed width length c)
    (hAfter : HNNLocallyAllowed width length (hnnRewriteAt c i r.rewrite.toPair)) :
    r.forwardApplicable width length c i := by
  have hParity := hnnRule_bond_parity r width i hBond
  let c' := hnnRewriteAt c i r.rewrite.toPair
  have hPL : c i = r.rewrite.fromPair.1 := congrArg Prod.fst hPair
  have hPR : c (i+1) = r.rewrite.fromPair.2 := congrArg Prod.snd hPair
  have hTL : c' i = r.rewrite.toPair.1 := hnnRewriteAt_left c i r.rewrite.toPair
  have hTR : c' (i+1) = r.rewrite.toPair.2 := hnnRewriteAt_right c i r.rewrite.toPair
  refine ⟨hi, hBond, hPair, ?_, ?_⟩
  · intro x hx
    by_cases hI : i=0
    · have hL := hBefore.1
      have hL' := hAfter.1
      rw [hI] at hPL hTL
      change hnnLeftAllowed (c' 0) = true at hL'
      rw [hPL] at hL
      rw [hTL] at hL'
      rw [hnnRewrite_leftGuard_endpoint r hL hL'] at hx
      cases hx
    · have hLeft : c' (i-1) = c (i-1) := hnnRewriteAt_other _ _ _ (by omega) (by omega)
      have hPrev : i-1+1 = i := by omega
      have hl₀ := hBefore.2.2 (i-1) (by omega)
      have hl₁ := hAfter.2.2 (i-1) (by omega)
      change hnnAllowedPair _ (c' (i-1),c' (i-1+1)) = true at hl₁
      rw [hPrev,hPL] at hl₀
      rw [hPrev,hLeft,hTL] at hl₁
      have hp : (i-1) % 2 + r.changesDivider.toNat = 1 := by omega
      obtain hL | hL := hnnRewrite_leftGuard_table r (c (i-1))
        (hnnNeighborLabelsAllowed_of_bond _ _ _ _ hp hl₀)
        (hnnNeighborLabelsAllowed_of_bond _ _ _ _ hp hl₁)
      · rw [hL] at hx
        cases hx
      · exact ⟨by omega, Option.some.inj (hL.symm.trans hx)⟩
  · intro x hx
    by_cases hI : i+2 < length
    · have hRight : c' (i+2) = c (i+2) := hnnRewriteAt_other _ _ _ (by omega) (by omega)
      have hr₀ := hBefore.2.2 (i+1) hI
      have hr₁ := hAfter.2.2 (i+1) hI
      change hnnAllowedPair _ (c' (i+1),c' (i+2)) = true at hr₁
      rw [hPR] at hr₀
      rw [hRight,hTR] at hr₁
      have hp : (i+1) % 2 + r.changesDivider.toNat = 1 := by omega
      obtain hR | hR := hnnRewrite_rightGuard_table r (c (i+2))
        (hnnNeighborLabelsAllowed_of_bond _ _ _ _ hp hr₀)
        (hnnNeighborLabelsAllowed_of_bond _ _ _ _ hp hr₁)
      · rw [hR] at hx
        cases hx
      · exact ⟨hI,Option.some.inj (hR.symm.trans hx)⟩
    · have hEnd : length-1 = i+1 := by omega
      have hR := hBefore.2.1
      have hR' := hAfter.2.1
      change hnnRightAllowed (c' (length-1)) = true at hR'
      rw [hEnd,hPR] at hR
      rw [hEnd,hTR] at hR'
      rw [hnnRewrite_rightGuard_endpoint r hR hR'] at hx
      cases hx

theorem hnnRewrite_locallyAllowed_forward {r : HNNRule} {width length i : ℕ} {c : ℕ → HNNLabel}
    (_hi : 0 < i) (hEnd : i+2 < length) (hBond : r.atBond width i = true)
    (hPair : (c i,c (i+1)) = r.rewrite.fromPair)
    (hBefore : HNNLocallyAllowed width length c)
    (hAfter : HNNLocallyAllowed width length (hnnRewriteAt c i r.rewrite.toPair)) :
    r.forwardApplicable width length c i :=
  hnnRewrite_locallyAllowed_forward_all_positions (by omega) hBond hPair hBefore hAfter

end QMA1D

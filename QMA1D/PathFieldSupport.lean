import QMA1D.PathXYZ

/-! Address support of the input-dependent physical readout. -/

namespace QMA1D

open Matrix

noncomputable section

private theorem longitudinalXYZ_field_ne {q : ℕ} (c : ℝ × (Fin q → ℝ))
    (p : Fin q) (a : PauliAxis) (ha : a ≠ .Z) : (longitudinalXYZ c).field p a = 0 := by
  have ha' (r : Fin q) : (r, PauliAxis.Z) ≠ (p, a) := fun h => ha (congrArg Prod.snd h).symm
  change (∑ r : Fin q, if (r, PauliAxis.Z) = (p, a) then -(c.2 r / 2) else 0) = 0
  exact Finset.sum_eq_zero fun r _ => by simp [ha' r]

/-- These are exactly the field addresses reserved for the mediator readout. -/
def pathReadoutAddress {n : ℕ} (hn : 1 ≤ n) (q : Fin (nPath n)) (a : PauliAxis) : Prop :=
  ∃ (e : Fin (n - 1)) (p : Fin medD), (q, a) = (pathBlockQubit hn (pathMediatorBlock e) p, PauliAxis.Z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem pathRotatedMediatorReadoutXYZ_field_outside {n : ℕ} (hn : 1 ≤ n) (τ : ℝ)
    (u : Fin (n - 1) → Fin medD → ℝ) (q : Fin (nPath n)) (a : PauliAxis)
    (h : ¬ pathReadoutAddress hn q a) :
    (pathRotatedMediatorReadoutXYZ hn τ u).field q a = 0 := by
  simp only [pathRotatedMediatorReadoutXYZ, xyzChainSum, pathRotatedBlockXYZ, xyzChainOfTerms]
  refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun z _ => ?_
  by_cases hz : z.2 = .Z
  · have hAxis : (cliffordPerm (pathBlockKind (pathMediatorBlock e)) z.2).axis = .Z := by
      rw [hz]
      cases he : pathSiteIsOdd (bondLeft e) <;> simp [pathBlockKind, he, cliffordPerm]
    have hne : (pathBlockQubit hn (pathMediatorBlock e) z.1, PauliAxis.Z) ≠ (q, a) :=
      fun he => h ⟨e, z.1, he.symm⟩
    simp only [hAxis, hne, ite_false]
  · have hZero := longitudinalXYZ_field_ne (mediatorPhysicalFields τ (u e)) z.1 z.2 hz
    simp only [hZero, zero_mul, ite_self]

/-- At fixed scales all fields outside the mediator Z addresses are independent of the lookup tables. -/
theorem pathPhysicalXYZ_field_indep {n : ℕ} (hn : 1 ≤ n) (Δp : ℕ) (t s τ : ℝ)
    (left right : ℝ × (Fin 63 → ℝ)) (center : ℝ × (Fin medD → ℝ))
    (u v : Fin (n - 1) → Fin medD → ℝ) (q : Fin (nPath n)) (a : PauliAxis)
    (h : ¬ pathReadoutAddress hn q a) :
    (pathPhysicalXYZ hn Δp t s τ left right center u).field q a =
      (pathPhysicalXYZ hn Δp t s τ left right center v).field q a := by
  simp only [pathPhysicalXYZ, xyzChainAdd, pathRotatedMediatorReadoutXYZ_field_outside hn _ _ _ _ h]

end
end QMA1D

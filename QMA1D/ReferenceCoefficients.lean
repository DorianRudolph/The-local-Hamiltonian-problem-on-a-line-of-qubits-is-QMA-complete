import QMA1D.ReferenceOrderedContacts

/-! The period-thirteen exchange word and the combined one-spin fields of the reference chain. -/

namespace QMA1D

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

/-- The non-scalar XYZ terms of the reference chain, in physical open-chain order.
Here `m` counts mediators, so there are `m + 1` cores. -/
def referenceUnitXYZ (m : ℕ) : XYZChain (referenceChainLength m) where
  scalar := 0
  exchange e a :=
    let r := e.val % 13
    if r < 2 then
      if a = .Z then -1 else 1
    else if r = 2 then
      if a = .Z then -1 else 0
    else if hr₁₂ : r = 12 then
      if a = .X then 1 else 0
    else
      referenceInteriorXYZ.exchange ⟨r - 3, by
        have hr : r < 13 := Nat.mod_lt _ (by decide)
        omega⟩ a
  field q a :=
    let r := q.val % 13
    let c := q.val / 13
    if r = 0 then
      if 0 < c ∧ a = .X then 0 else 1
    else if r = 1 then 0
    else if r = 2 then
      if c < m ∧ a = .Z then 0 else -1
    else if r = 3 then
      if a = .Z then -1 else 0
    else if r = 12 then
      if a = .X then -1 else 0
    else
      referenceInteriorXYZ.field ⟨r - 3, by
        have hr : r < 13 := Nat.mod_lt _ (by decide)
        omega⟩ a

/-- The scalar shift in the paper's reference Hamiltonian. -/
def referenceUnitShift (m : ℕ) : ℝ := 15 * (m : ℝ) - (m + 1 : ℝ) * coreGroundLevel

/-- The shifted physical XYZ expression for the reference Hamiltonian. -/
def referenceShiftedXYZ (m : ℕ) : XYZChain (referenceChainLength m) :=
  { referenceUnitXYZ m with scalar := referenceUnitShift m }

theorem referenceUnitXYZ_exchange_unit (m : ℕ) (e : Fin (referenceChainLength m - 1)) (a : PauliAxis) :
    (referenceUnitXYZ m).exchange e a = -1 ∨ (referenceUnitXYZ m).exchange e a = 0 ∨
      (referenceUnitXYZ m).exchange e a = 1 := by
  simp only [referenceUnitXYZ]
  split_ifs
  all_goals first | exact (referenceInteriorXYZ_exchange_unit _ _).imp_right Or.inl | norm_num

theorem referenceUnitXYZ_field_unit (m : ℕ) (q : Fin (referenceChainLength m)) (a : PauliAxis) :
    (referenceUnitXYZ m).field q a = -1 ∨ (referenceUnitXYZ m).field q a = 0 ∨
      (referenceUnitXYZ m).field q a = 1 := by
  simp only [referenceUnitXYZ]
  split_ifs
  all_goals first | exact referenceInteriorXYZ_field_unit _ _ | norm_num

theorem referenceUnitXYZ_field_norm (m : ℕ) (q : Fin (referenceChainLength m)) :
    Real.sqrt (∑ a, ((referenceUnitXYZ m).field q a) ^ 2) < 2 := by
  apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).2
  calc
    _ ≤ ∑ _ : PauliAxis, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro a _
      rcases referenceUnitXYZ_field_unit m q a with h | h | h <;> norm_num [h]
    _ < _ := by simp only [coreSumPauliAxes]; norm_num

private theorem mod_cell (c r : ℕ) (hr : r < 13) : (13 * c + r) % 13 = r := by omega

private theorem div_cell (c r : ℕ) (hr : r < 13) : (13 * c + r) / 13 = c := by omega

theorem referenceUnitXYZ_core_exchange {m : ℕ} (c : Fin (m + 1)) (e : Fin (3 - 1)) (a : PauliAxis) :
    (referenceUnitXYZ m).exchange (referencePhysicalBond (.inl c) e) a = physicalCoreXYZ.exchange e a := by
  have he : e.val < 2 := e.isLt
  have h : (referencePhysicalBond (.inl c) e).val % 13 = e.val := by
    change (13 * c.val + e.val) % 13 = _
    omega
  simp only [referenceUnitXYZ, h, he, ite_true, physicalCoreXYZ]

theorem referenceUnitXYZ_mediator_exchange {m : ℕ} (e : Fin m) (b : Fin (10 - 1)) (a : PauliAxis) :
    (referenceUnitXYZ m).exchange (referencePhysicalBond (.inr e) b) a = referenceInteriorXYZ.exchange b a := by
  have hb : b.val < 9 := b.isLt
  have h : (referencePhysicalBond (.inr e) b).val % 13 = 3 + b.val := by
    change (13 * e.val + 3 + b.val) % 13 = _
    omega
  have h₂ : ¬3 + b.val < 2 := by omega
  have h₃ : 3 + b.val ≠ 2 := by omega
  have h₁₂ : 3 + b.val ≠ 12 := by omega
  have hb' : (⟨3 + b.val - 3, by omega⟩ : Fin 9) = b := by
    apply Fin.ext
    change 3 + b.val - 3 = b.val
    omega
  simp only [referenceUnitXYZ, h, h₂, h₃, h₁₂, dite_false, ite_false, hb']

theorem referenceUnitXYZ_contact_exchange {m : ℕ} (e : Fin m) (right : Bool) (a : PauliAxis) :
    (referenceUnitXYZ m).exchange (referenceContactBond e right) a =
      if a = referenceContactAxis right then (if right then 1 else -1) else 0 := by
  have h : (referenceContactBond e right).val % 13 = if right then 12 else 2 := by
    cases right <;> apply mod_cell <;> decide
  cases right <;> norm_num [referenceUnitXYZ, h, referenceContactAxis]

theorem referenceUnitXYZ_core_field {m : ℕ} (c : Fin (m + 1)) (q : Fin 3) (a : PauliAxis) :
    (referenceUnitXYZ m).field (referencePhysicalPosition (.inl c) q) a =
      physicalCoreXYZ.field q a +
        (if q = 2 ∧ c.val < m ∧ a = .Z then 1 else 0) -
        (if q = 0 ∧ 0 < c.val ∧ a = .X then 1 else 0) := by
  have hr : (referencePhysicalPosition (.inl c) q).val % 13 = q.val := mod_cell _ _ (by have := q.isLt; omega)
  have hc : (referencePhysicalPosition (.inl c) q).val / 13 = c.val := div_cell _ _ (by have := q.isLt; omega)
  simp only [referenceUnitXYZ, hr, hc]
  fin_cases q <;> cases a <;> simp [physicalCoreXYZ] <;> split_ifs <;> norm_num

theorem referenceUnitXYZ_mediator_field {m : ℕ} (e : Fin m) (q : Fin 10) (a : PauliAxis) :
    (referenceUnitXYZ m).field (referencePhysicalPosition (.inr e) q) a =
      referenceInteriorXYZ.field q a -
        (if q = 0 ∧ a = .Z then 1 else 0) -
        (if q = 9 ∧ a = .X then 1 else 0) := by
  have hr : (referencePhysicalPosition (.inr e) q).val % 13 = 3 + q.val := by
    change (13 * e.val + 3 + q.val) % 13 = _
    have := q.isLt
    omega
  simp only [referenceUnitXYZ, hr]
  fin_cases q <;> cases a <;> norm_num [referenceInteriorXYZ]

end
end QMA1D

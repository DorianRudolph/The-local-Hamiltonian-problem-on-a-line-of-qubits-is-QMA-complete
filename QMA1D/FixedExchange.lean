import QMA1D.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.IntermediateValue

/-! The three-spin core polynomial and the period-13 sign gauge of AI-12, Part II. -/

namespace QMA1D

open Matrix

noncomputable section

/-- The one-excitation core block after the rotation in Section 6.1. -/
def rotatedCoreBlock : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-2 * Real.sqrt 3, -2, 0; -2, 2, -2; 0, -2, 2 * Real.sqrt 3]

def coreCubic (x : ℝ) : ℝ := x ^ 3 - 2 * x ^ 2 - 20 * x + 24

theorem rotatedCoreBlock_det (x : ℝ) :
    ((x • (1 : Matrix (Fin 3) (Fin 3) ℝ)) - rotatedCoreBlock).det = coreCubic x := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Matrix.det_fin_three]
  norm_num [rotatedCoreBlock, coreCubic, Matrix.one_apply]
  linear_combination (8 - 4 * x) * hs

theorem coreCubic_roots :
    (∃ x ∈ Set.Ioo (-5 : ℝ) (-4), coreCubic x = 0) ∧
    (∃ x ∈ Set.Ioo (1 : ℝ) 2, coreCubic x = 0) ∧
    (∃ x ∈ Set.Ioo (5 : ℝ) 6, coreCubic x = 0) := by
  have hc : Continuous coreCubic := by unfold coreCubic; fun_prop
  have forward (a b : ℝ) (hab : a ≤ b) (ha : coreCubic a < 0) (hb : 0 < coreCubic b) :
      ∃ x ∈ Set.Ioo a b, coreCubic x = 0 := by
    obtain ⟨x, ⟨hxa, hxb⟩, hx⟩ :=
      intermediate_value_Icc hab hc.continuousOn ⟨ha.le, hb.le⟩
    exact ⟨x, ⟨lt_of_le_of_ne hxa (by rintro rfl; linarith),
      lt_of_le_of_ne hxb (by rintro rfl; linarith)⟩, hx⟩
  refine ⟨forward (-5) (-4) (by norm_num) (by norm_num [coreCubic]) (by norm_num [coreCubic]),
    ?_, forward 5 6 (by norm_num) (by norm_num [coreCubic]) (by norm_num [coreCubic])⟩
  have ha : 0 < coreCubic 1 := by norm_num [coreCubic]
  have hb : coreCubic 2 < 0 := by norm_num [coreCubic]
  obtain ⟨x, ⟨hxa, hxb⟩, hx⟩ :=
    intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 2) hc.continuousOn ⟨hb.le, ha.le⟩
  exact ⟨x, ⟨lt_of_le_of_ne hxa (by rintro rfl; linarith),
    lt_of_le_of_ne hxb (by rintro rfl; linarith)⟩, hx⟩

end

/-- Number of spins in the fixed-exchange chain with n logical cores. -/
def fixedExchangeSpins (n : ℕ) : ℕ := 3 * n + 10 * (n - 1)

theorem fixedExchangeSpins_eq {n : ℕ} (hn : 1 ≤ n) :
    fixedExchangeSpins n = 13 * n - 10 := by
  unfold fixedExchangeSpins
  omega

theorem combinedSpins_eq {n : ℕ} (hn : 1 ≤ n) :
    fixedExchangeSpins (7 * n + 2 * 63 * (n - 1) + 4096 * (n - 1)) =
      54977 * n - 54896 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hpath : 7 * (m + 1) + 2 * 63 * m + 4096 * m = 4229 * m + 7 := by ring
  rw [hpath, fixedExchangeSpins_eq (by omega)]
  have hleft : 13 * (4229 * m + 7) = 54977 * m + 91 := by ring
  have hright : 54977 * (m + 1) = 54977 * m + 54977 := by ring
  rw [hleft, hright, Nat.add_sub_assoc (by decide : 10 ≤ 91),
    Nat.add_sub_assoc (by decide : 54896 ≤ 54977)]

/-- The axes present on each bond of the period, starting with the core's first internal bond. -/
def fixedAxes (r : Fin 13) : Finset PauliAxis :=
  ![{.X, .Y, .Z}, {.X, .Y, .Z}, {.Z}, {.X, .Y, .Z}, {.X, .Z}, {.X, .Y, .Z},
    {.X, .Y}, {.X, .Y, .Z}, {.Y, .Z}, {.X, .Y, .Z}, {.X, .Z}, {.X, .Y, .Z}, {.X}] r

/-- The bit indicating which physical spins are conjugated by Z, with zero-based indices. -/
def fixedGaugeBit (j : ℕ) : ℕ :=
  (j / 13 + if j % 13 = 1 then 1 else 0) % 2

theorem fixedGaugeBit_change (j : ℕ) :
    fixedGaugeBit j ≠ fixedGaugeBit (j + 1) ↔
      j % 13 = 0 ∨ j % 13 = 1 ∨ j % 13 = 12 := by
  unfold fixedGaugeBit
  split_ifs <;> omega

private def ungaugedExchange (j : ℕ) (a : PauliAxis) : ℤ :=
  if a ∈ fixedAxes ⟨j % 13, Nat.mod_lt _ (by decide)⟩ then
    if a ≠ .Z ∧ (j % 13 = 0 ∨ j % 13 = 1 ∨ j % 13 = 12) then 1 else -1
  else 0

/-- The Z gauge changes the three positive transverse exchange signs in a cell
and produces precisely the prescribed minus-one exchange coefficients. -/
theorem fixedGaugeExchange (j : ℕ) (a : PauliAxis) :
    (if a ≠ .Z ∧ fixedGaugeBit j ≠ fixedGaugeBit (j + 1) then (-1 : ℤ) else 1) *
      ungaugedExchange j a =
      if a ∈ fixedAxes ⟨j % 13, Nat.mod_lt _ (by decide)⟩ then -1 else 0 := by
  unfold ungaugedExchange
  simp only [fixedGaugeBit_change]
  split_ifs <;> decide

end QMA1D

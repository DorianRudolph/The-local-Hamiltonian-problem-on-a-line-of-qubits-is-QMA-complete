import Mathlib.Logic.Equiv.Fin.Basic

/-! Join adjacent ranges in the finite certificates without unfolding the check predicate. -/

namespace QMA1D

theorem responseCoveredPrefix_extend {n start length : ℕ} (P : Fin n → Prop)
    (hEnd : start + length ≤ n)
    (hPrefix : ∀ b : Fin n, b.val < start → P b)
    (hGroup : ∀ r : Fin length, P ⟨start + r.val, by omega⟩) :
    ∀ b : Fin n, b.val < start + length → P b := by
  intro b hb
  by_cases hs : b.val < start
  · exact hPrefix b hs
  · let r : Fin length := ⟨b.val - start, by omega⟩
    have hIndex : (⟨start + r.val, by omega⟩ : Fin n) = b := by
      apply Fin.ext
      change start + (b.val - start) = b.val
      omega
    exact (congrArg P hIndex).mp (hGroup r)

end QMA1D

import QMA1D.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! The symmetric-space dimension bound used in the minimum-data-block argument. -/

namespace QMA1D

noncomputable section

private def binaryWeight {b : ℕ} (x : SpinConfig 2 b) : ℕ :=
  (Finset.univ.filter (fun i => x i = 1)).card

private def binaryWeightConfig (b k : ℕ) : SpinConfig 2 b :=
  fun i => if i.val < k then 1 else 0

private theorem binaryWeight_perm {b : ℕ} (x : SpinConfig 2 b) (π : Equiv.Perm (Fin b)) :
    binaryWeight (x ∘ π) = binaryWeight x := by
  simp only [binaryWeight, Finset.card_filter]
  exact Equiv.sum_comp π (fun j => if x j = 1 then 1 else 0)

private theorem sortDesc_eq_binaryWeightConfig {b : ℕ} (x : SpinConfig 2 b) :
    x ∘ Tuple.sortDesc x = binaryWeightConfig b (binaryWeight x) := by
  have hone (u : Fin 2) : 1 ≤ u ↔ u = 1 := by fin_cases u <;> decide
  let sorted := x ∘ Tuple.sortDesc x
  have hanti : Antitone sorted := Tuple.antitone_sortDesc x
  funext j
  have h := Tuple.lt_card_ge_iff_apply_ge_of_antitone (j := j) (a := (1 : Fin 2)) hanti
  simp only [hone] at h
  change (j.val < binaryWeight sorted) ↔ sorted j = 1 at h
  rw [show binaryWeight sorted = binaryWeight x from binaryWeight_perm _ _] at h
  change sorted j = if j.val < binaryWeight x then 1 else 0
  simp only [h]
  generalize sorted j = u
  fin_cases u <;> decide

/-- Spin wavefunctions invariant under all adjacent exchanges. There are `n + 1` spins. -/
def adjacentInvariantSpace (n : ℕ) : Submodule ℂ (SpinConfig 2 (n + 1) → ℂ) where
  carrier := {ψ | ∀ (i : Fin n) (x : SpinConfig 2 (n + 1)),
    ψ (x ∘ Equiv.swap i.castSucc i.succ) = ψ x}
  zero_mem' := by
    change ∀ (i : Fin n) (x : SpinConfig 2 (n + 1)),
      (0 : SpinConfig 2 (n + 1) → ℂ) (x ∘ Equiv.swap i.castSucc i.succ) = 0
    intro i x
    rfl
  add_mem' := by
    intro ψ φ hψ hφ i x
    change ψ (x ∘ _) + φ (x ∘ _) = ψ x + φ x
    rw [hψ i x, hφ i x]
  smul_mem' := by
    intro c ψ hψ i x
    change c • ψ (x ∘ _) = c • ψ x
    rw [hψ i x]

private theorem adjacentInvariant_all_perms {n : ℕ} (ψ : adjacentInvariantSpace n)
    (π : Equiv.Perm (Fin (n + 1))) (x : SpinConfig 2 (n + 1)) :
    ψ.val (x ∘ π) = ψ.val x := by
  let M : Submonoid (Equiv.Perm (Fin (n + 1))) := {
    carrier := {π | ∀ x : SpinConfig 2 (n + 1), ψ.val (x ∘ π) = ψ.val x}
    one_mem' := by
      change ∀ x : SpinConfig 2 (n + 1), ψ.val (x ∘ id) = ψ.val x
      intro x
      rfl
    mul_mem' := by
      intro σ τ hσ hτ x
      change ψ.val ((x ∘ σ) ∘ τ) = ψ.val x
      exact (hτ (x ∘ σ)).trans (hσ x) }
  have hM : Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) ≤ M := by
    rw [Submonoid.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ψ.property i
  have hπ : π ∈ M := by
    apply hM
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    exact Submonoid.mem_top _
  exact hπ x

private theorem binaryWeight_le {b : ℕ} (x : SpinConfig 2 b) : binaryWeight x ≤ b := by
  simpa only [binaryWeight, Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_le (s := (Finset.univ : Finset (Fin b))) (fun i => x i = 1)

private def adjacentInvariantEvaluation (n : ℕ) : adjacentInvariantSpace n →ₗ[ℂ] (Fin (n + 2) → ℂ) where
  toFun ψ := fun k => ψ.val (binaryWeightConfig (n + 1) k.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The common adjacent-swap invariant space has dimension at most one per Hamming weight. -/
theorem adjacentInvariantSpace_finrank_le (n : ℕ) :
    Module.finrank ℂ (adjacentInvariantSpace n) ≤ n + 2 := by
  have hInj : Function.Injective (adjacentInvariantEvaluation n) := by
    intro ψ φ h
    apply Subtype.ext
    funext x
    let k : Fin (n + 2) := ⟨binaryWeight x, Nat.lt_succ_of_le (binaryWeight_le x)⟩
    have hψ := adjacentInvariant_all_perms ψ (Tuple.sortDesc x) x
    have hφ := adjacentInvariant_all_perms φ (Tuple.sortDesc x) x
    rw [sortDesc_eq_binaryWeightConfig] at hψ hφ
    exact hψ.symm.trans ((congrFun h k).trans hφ)
  simpa using LinearMap.finrank_le_finrank_of_injective hInj

/-- An injective filter into the symmetric space of an open chain forces at least seven spins
for an eight-dimensional data code. -/
theorem eightDimensionalDataCode_at_least_seven {C : Type*} [AddCommGroup C] [Module ℂ C]
    {n : ℕ} (hC : Module.finrank ℂ C = 8)
    (filter : C →ₗ[ℂ] adjacentInvariantSpace n) (hFilter : Function.Injective filter) :
    7 ≤ n + 1 := by
  have hd := (LinearMap.finrank_le_finrank_of_injective hFilter).trans (adjacentInvariantSpace_finrank_le n)
  omega

end

end QMA1D

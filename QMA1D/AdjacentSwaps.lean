import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Nat.Choose.Basic

/-! A bounded adjacent-transposition factorization for the AI-12 parent gap. -/

namespace QMA1D

open Equiv

/-- The adjacent transposition on the two sites indexed by i and i+1. -/
def adjacentSwap {n : ℕ} (i : Fin n) : Perm (Fin (n + 1)) :=
  swap i.castSucc i.succ

private theorem moveZero {n : ℕ} (i : Fin (n + 1)) :
    ∃ l : List (Fin n), l.length = i.val ∧ (l.map adjacentSwap).prod 0 = i := by
  induction i using Fin.induction with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ i ih =>
    obtain ⟨l, hlen, hi⟩ := ih
    refine ⟨i :: l, by simp [hlen], ?_⟩
    simp [adjacentSwap, Perm.mul_apply, hi]

private def liftPerm {n : ℕ} (σ : Perm (Fin n)) : Perm (Fin (n + 1)) :=
  (finSuccEquiv n).permCongr.symm σ.optionCongr

private theorem liftPerm_zero {n : ℕ} (σ : Perm (Fin n)) : liftPerm σ 0 = 0 := by
  simp [liftPerm, Equiv.permCongr, Equiv.equivCongr]

private theorem liftPerm_succ {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    liftPerm σ i.succ = (σ i).succ := by
  simp [liftPerm, Equiv.permCongr, Equiv.equivCongr]

private def liftPermHom (n : ℕ) : Perm (Fin n) →* Perm (Fin (n + 1)) where
  toFun := liftPerm
  map_one' := by
    ext i
    cases i using Fin.cases <;> simp [liftPerm_zero, liftPerm_succ]
  map_mul' σ τ := by
    ext i
    cases i using Fin.cases <;> simp [liftPerm_zero, liftPerm_succ, Perm.mul_apply]

private theorem liftPerm_adjacentSwap {n : ℕ} (i : Fin n) :
    liftPerm (adjacentSwap i) = adjacentSwap i.succ := by
  apply Equiv.ext
  intro j
  cases j using Fin.cases with
  | zero =>
    rw [liftPerm_zero]
    change 0 = swap i.succ.castSucc i.succ.succ 0
    rw [swap_apply_of_ne_of_ne]
    · intro h
      have hval := congrArg Fin.val h
      simp at hval
    · exact Fin.succ_ne_zero _ |>.symm
  | succ j =>
    rw [liftPerm_succ]
    change (swap i.castSucc i.succ j).succ = swap i.succ.castSucc i.succ.succ j.succ
    have h : i.succ.castSucc = i.castSucc.succ := by ext; rfl
    rw [h]
    by_cases hj : j = i.castSucc
    · subst j
      simp
    · by_cases hk : j = i.succ
      · subst j
        simp
      · rw [swap_apply_of_ne_of_ne hj hk,
          swap_apply_of_ne_of_ne (fun h => hj (Fin.succ_injective _ h))
            (fun h => hk (Fin.succ_injective _ h))]

private theorem liftPerm_prod {n : ℕ} (l : List (Fin n)) :
    liftPerm ((l.map adjacentSwap).prod) = ((l.map Fin.succ).map adjacentSwap).prod := by
  change (liftPermHom (n + 1)) ((l.map adjacentSwap).prod) = _
  rw [map_list_prod, List.map_map, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => liftPerm_adjacentSwap i

/-- A permutation of q sites requires at most q.choose 2 adjacent swaps. -/
theorem adjacentSwap_factorization (n : ℕ) (σ : Perm (Fin (n + 1))) :
    ∃ l : List (Fin n), l.length ≤ (n + 1).choose 2 ∧ (l.map adjacentSwap).prod = σ := by
  induction n with
  | zero =>
    refine ⟨[], by simp, ?_⟩
    change (1 : Perm (Fin 1)) = σ
    exact Equiv.ext fun j => (Fin.eq_zero _).trans (Fin.eq_zero (σ j)).symm
  | succ n ih =>
    obtain ⟨l, hlen, hmove⟩ := moveZero (σ 0)
    let ρ := (l.map adjacentSwap).prod
    let τ := ρ⁻¹ * σ
    have hτ : τ 0 = 0 := by simp [τ, ρ, Perm.mul_apply, ← hmove]
    let p := (Equiv.Perm.decomposeFin τ).2
    have hdec : Equiv.Perm.decomposeFin.symm (0, p) = τ := by
      generalize hd : Equiv.Perm.decomposeFin τ = pair
      obtain ⟨i, p'⟩ := pair
      have h := Equiv.Perm.decomposeFin.symm_apply_apply τ
      rw [hd] at h
      have hi := congrArg (fun t : Perm (Fin (n + 2)) => t 0) h
      simp [hτ] at hi
      simpa [p, hd, hi] using h
    have hlift : liftPerm p = τ := by
      rw [← hdec]
      ext i
      cases i using Fin.cases <;> simp [liftPerm_zero, liftPerm_succ]
    obtain ⟨tail, htail, hprod⟩ := ih p
    refine ⟨l ++ tail.map Fin.succ, ?_, ?_⟩
    · rw [List.length_append, List.length_map, hlen, Nat.choose_succ_succ', Nat.choose_one_right]
      change (σ 0).val + tail.length ≤ n + 1 + (n + 1).choose 2
      have := (σ 0).isLt
      omega
    · rw [List.map_append, List.prod_append, ← liftPerm_prod, hprod, hlift]
      simp [τ, ρ, ← mul_assoc]

end QMA1D

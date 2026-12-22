import QMA1D.ResponseFullRow

/-! Updating a local bit can be computed without scanning the full spin configuration. -/

namespace QMA1D

open Matrix

/-- Replace a single big-endian bit using its binary place value. -/
def responseReplaceBit {n : ℕ} (z : Fin (2 ^ n)) (q : Fin n) (t : Fin 2) : Fin (2 ^ n) :=
  let w := 2 ^ (n - 1 - q.val)
  let v := (responseSpinNumbering n).symm z
  ⟨(z.val - (v q).val * w + t.val * w) % 2 ^ n, Nat.mod_lt _ (by positivity)⟩

theorem responseReplaceBit_correct {n : ℕ} (z : Fin (2 ^ n)) (q : Fin n) (t : Fin 2) :
    responseReplaceBit z q t =
      responseSpinNumbering n (Function.update ((responseSpinNumbering n).symm z) q t) := by
  let v := (responseSpinNumbering n).symm z
  let w (a : Fin n) : ℕ := 2 ^ (n - 1 - a.val)
  let y := Function.update v q t
  have hTail :
      (∑ k ∈ Finset.univ.erase q, (y k).val * w k) =
        ∑ k ∈ Finset.univ.erase q, (v k).val * w k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hne := (Finset.mem_erase.mp hk).1
    change (Function.update v q t k).val * w k = _
    rw [Function.update_of_ne hne]
  have hOrig : z.val = (∑ k ∈ Finset.univ.erase q, (v k).val * w k) + (v q).val * w q := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ q)]
    have hh := responseSpinNumbering_big_endian v
    rw [show responseSpinNumbering n v = z from (responseSpinNumbering n).apply_symm_apply z] at hh
    exact hh
  have hNew : (responseSpinNumbering n y).val =
      (∑ k ∈ Finset.univ.erase q, (v k).val * w k) + t.val * w q := by
    have hh := responseSpinNumbering_big_endian y
    change (responseSpinNumbering n y).val = (∑ k, (y k).val * w k) at hh
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ q), hTail,
      show y q = t from Function.update_self _ _ _] at hh
    exact hh
  have hv : z.val - (v q).val * w q + t.val * w q = (responseSpinNumbering n y).val := by omega
  apply Fin.ext
  change (z.val - (v q).val * w q + t.val * w q) % 2 ^ n = (responseSpinNumbering n y).val
  rw [hv, Nat.mod_eq_of_lt (responseSpinNumbering n y).isLt]

end QMA1D

import QMA1D.ResponseOrderedOperator
import QMA1D.ResponseRowOrder

/-! The full bit masks and their restriction to non-vacuum witness rows. -/

namespace QMA1D

set_option allowUnsafeReducibility true in
attribute [local reducible] referenceChainLength

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem responseSpinNumbering_big_endian {n : ℕ} (x : SpinConfig 2 n) :
    (responseSpinNumbering n x).val = ∑ q : Fin n, (x q).val * 2 ^ (n - 1 - q.val) := by
  change (finFunctionFinEquiv (fun j : Fin n => x j.rev) : ℕ) = _
  rw [finFunctionFinEquiv_apply, ← Equiv.sum_comp (Fin.revPerm (n := n))
    (fun q : Fin n => (x q.rev).val * 2 ^ q.val)]
  refine Finset.sum_congr rfl fun q _ => ?_
  change (x q.rev.rev).val * 2 ^ q.rev.val = _
  rw [Fin.rev_rev, show q.rev.val = n - 1 - q.val by change n - (q.val + 1) = _; omega]

private def responseBlockBitShift : ReferenceBlock 1 → ℕ
  | .inl c => 13 * (1 - c.val)
  | .inr _ => 3

private theorem response_block_shift (x : SpinConfig 2 16) (b : ReferenceBlock 1) :
    (∑ q : Fin (referenceBlockLength b),
      (x (referencePhysicalPosition b q)).val * 2 ^ (16 - 1 - (referencePhysicalPosition b q).val)) =
      (responseSpinNumbering (referenceBlockLength b) (referenceBlockConfig 1 x b)).val *
        2 ^ responseBlockBitShift b := by
  rw [responseSpinNumbering_big_endian, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hs : 16 - 1 - (referencePhysicalPosition b q).val =
      referenceBlockLength b - 1 - q.val + responseBlockBitShift b := by
    cases b with
    | inl c =>
        have hq : q.val < 3 := q.isLt
        have hc : c.val < 2 := c.isLt
        change 15 - (13 * c.val + q.val) = 2 - q.val + 13 * (1 - c.val)
        omega
    | inr e =>
        have he : e.val = 0 := by omega
        have hq : q.val < 10 := q.isLt
        change 15 - (13 * e.val + 3 + q.val) = 9 - q.val + 3
        omega
  rw [hs, pow_add, mul_assoc]
  rfl

theorem responseSpinNumbering_blocks (x : SpinConfig 2 16) :
    (responseSpinNumbering 16 x).val =
      (responseSpinNumbering 3 (referenceBlockConfig 1 x (.inl 0))).val * 8192 +
      (responseSpinNumbering 10 (referenceBlockConfig 1 x (.inr 0))).val * 8 +
      (responseSpinNumbering 3 (referenceBlockConfig 1 x (.inl 1))).val := by
  rw [responseSpinNumbering_big_endian, ← (referencePhysicalSiteEquiv 1).sum_comp
    (fun q => (x q).val * 2 ^ (16 - 1 - q.val))]
  rw [Fintype.sum_sigma (fun p : Σ b : ReferenceBlock 1, Fin (referenceBlockLength b) =>
    (x (referencePhysicalSiteEquiv 1 p)).val * 2 ^ (16 - 1 - (referencePhysicalSiteEquiv 1 p).val))]
  simp only [referencePhysicalSiteEquiv_apply, response_block_shift, Fintype.sum_sum_type,
    Fin.sum_univ_two, Fin.sum_univ_one, responseBlockBitShift]
  change _ * 8192 + _ * 1 + _ * 8 = _
  simp only [mul_one]
  ac_rfl

/-- Recover the full 16-bit computational-basis mask from a sparse certificate row. -/
def responseCertificateFullRow (i : Fin 65472) : Fin 65536 :=
  ⟨i.val / 8184 * 8192 + (i.val / 8 % 1023 + 1) * 8 + i.val % 8, by omega⟩

/-- Drop a basis state whose mediator mask is zero and flatten every other state. -/
def responseCertificateReducedRow (i : Fin 65536) : Option (Fin 65472) :=
  if h : i.val / 8 % 1024 = 0 then none
  else some ⟨(i.val / 8192 * 1023 + i.val / 8 % 1024 - 1) * 8 + i.val % 8, by
    have hi := i.isLt
    omega⟩

theorem responseCertificateReducedRow_full (i : Fin 65472) :
    responseCertificateReducedRow (responseCertificateFullRow i) = some i := by
  unfold responseCertificateReducedRow
  have hi := i.isLt
  have hFull : (responseCertificateFullRow i).val / 8 % 1024 = i.val / 8 % 1023 + 1 := by
    change (i.val / 8184 * 8192 + (i.val / 8 % 1023 + 1) * 8 + i.val % 8) / 8 % 1024 = _
    omega
  rw [dite_eq_right (show (responseCertificateFullRow i).val / 8 % 1024 ≠ 0 by omega)]
  congr 1
  apply Fin.ext
  change ((responseCertificateFullRow i).val / 8192 * 1023 +
    (responseCertificateFullRow i).val / 8 % 1024 - 1) * 8 +
      (responseCertificateFullRow i).val % 8 = _
  rw [hFull]
  change ((i.val / 8184 * 8192 + (i.val / 8 % 1023 + 1) * 8 + i.val % 8) / 8192 * 1023 +
    (i.val / 8 % 1023 + 1) - 1) * 8 +
      (i.val / 8184 * 8192 + (i.val / 8 % 1023 + 1) * 8 + i.val % 8) % 8 = _
  omega

theorem responseCertificateReducedRow_some {i : Fin 65536} {r : Fin 65472}
    (h : responseCertificateReducedRow i = some r) :
    responseCertificateFullRow r = i := by
  unfold responseCertificateReducedRow at h
  split at h
  · contradiction
  · rename_i hMed
    have hh := congrArg Fin.val (Option.some.inj h)
    change (i.val / 8192 * 1023 + i.val / 8 % 1024 - 1) * 8 + i.val % 8 = r.val at hh
    apply Fin.ext
    change r.val / 8184 * 8192 + (r.val / 8 % 1023 + 1) * 8 + r.val % 8 = i.val
    omega

theorem responseCertificateFullRow_physical (x : ResponseExcitedState) :
    responseCertificateFullRow (responseCertificateRowEquiv x) =
      responseSpinNumbering 16 (responseExcitedCoordinates x) := by
  apply Fin.ext
  rw [responseSpinNumbering_blocks]
  have hCoord : referenceBlockConfig 1 (responseExcitedCoordinates x) = x.val :=
    (referenceBlockConfig 1).apply_symm_apply x.val
  rw [hCoord]
  have hM : (responseSpinNumbering 10 (x.val (.inr 0))).val ≠ 0 := by
    intro hz
    have hh : responseSpinNumbering 10 (x.val (.inr 0)) = 0 := Fin.ext hz
    rw [← responseSpinNumbering_zero] at hh
    exact x.property ((responseSpinNumbering 10).injective hh)
  have hl := (responseSpinNumbering 3 (x.val (.inl 0))).isLt
  have hm := (responseSpinNumbering 10 (x.val (.inr 0))).isLt
  have hr := (responseSpinNumbering 3 (x.val (.inl 1))).isLt
  have hRow := responseCertificateRowEquiv_value x
  change (responseCertificateRowEquiv x).val =
    ((responseSpinNumbering 3 (x.val (.inl 0))).val * 1023 +
       ((responseSpinNumbering 10 (x.val (.inr 0))).val - 1)) * 8 +
       (responseSpinNumbering 3 (x.val (.inl 1))).val at hRow
  change (responseCertificateRowEquiv x).val / 8184 * 8192 +
    ((responseCertificateRowEquiv x).val / 8 % 1023 + 1) * 8 +
    (responseCertificateRowEquiv x).val % 8 = _
  omega

end QMA1D

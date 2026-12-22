import QMA1D.ResponsePackedWindow

/-! Identify the physical field and bond stencil entries with contiguous binary windows. -/

namespace QMA1D

open Matrix

def responseFieldRun (q : Fin 16) : ℕ := 2^(15 - q.val)
def responseBondRun (b : Fin 15) : ℕ := 2^(14 - b.val)

theorem responseFieldWindow_rows (q : Fin 16) : 2 * responseFieldRun q * 2^q.val = 65536 := by
  have hn : 1 + (15 - q.val) + q.val = 16 := by omega
  change (2 : ℕ)^1 * 2^(15 - q.val) * 2^q.val = _
  rw [← pow_add, ← pow_add, hn]
  rfl

theorem responseBondWindow_rows (b : Fin 15) : 4 * responseBondRun b * 2^b.val = 65536 := by
  have hn : 2 + (14 - b.val) + b.val = 16 := by omega
  change (2 : ℕ)^2 * 2^(14 - b.val) * 2^b.val = _
  rw [← pow_add, ← pow_add, hn]
  rfl

private theorem responseFieldRun_left (b : Fin 15) :
    responseFieldRun (bondLeft (n := 16) b) = 2 * responseBondRun b := by
  change (2 : ℕ)^(15 - b.val) = 2 * 2^(14 - b.val)
  rw [show 15 - b.val = (14 - b.val) + 1 by omega, pow_succ']

private theorem responseFieldRun_right (b : Fin 15) :
    responseFieldRun (bondRight (n := 16) b) = responseBondRun b := by
  change (2 : ℕ)^(15 - (b.val + 1)) = 2^(14 - b.val)
  congr 1
  omega

private theorem responseSpinNumbering_bit (z : Fin 65536) (q : Fin 16) :
    ((responseSpinNumbering 16).symm z q).val = z.val / responseFieldRun q % 2 := by
  change z.val / 2^q.rev.val % 2 = z.val / 2^(15 - q.val) % 2
  rw [show q.rev.val = 15 - q.val by change 16 - (q.val + 1) = _; omega]

private theorem responsePairWindow_pattern (row run : ℕ) :
    row / run % 4 = 2 * (row / (2 * run) % 2) + row / run % 2 := by
  rw [show row / (2 * run) = row / run / 2 by rw [Nat.div_div_eq_div_mul, Nat.mul_comm]]
  omega

private theorem responsePairWindow_move (run row : ℕ) (hRun : 0 < run) (u v : ℕ) :
    responseWindowNeighbor run 2 (responseWindowNeighbor (2 * run) 2 row u) v =
      responseWindowNeighbor run 4 row (2 * u + v) := by
  let upper := responseWindowNeighbor (2 * run) 2 row u
  let high := row / (2 * run) % 2
  let low := row / run % 2
  have hLow : upper / run % 2 = low := by
    change upper / run % 2 = row / run % 2
    rw [← responseWindowIndex_eq upper run 2 hRun (by decide)]
    rw [show upper % (2 * run) = row % (2 * run) from responseWindowNeighbor_mod_run]
    exact responseWindowIndex_eq row run 2 hRun (by decide)
  have hPattern : row / run % 4 = 2 * high + low := responsePairWindow_pattern row run
  have hMargin : (2 * high + low) * run ≤ row := by
    rw [← hPattern]
    have h := responseWindowNeighbor_self (run := run) (patterns := 4) (row := row)
    unfold responseWindowNeighbor at h
    simp only [Nat.add_mul] at h
    omega
  have hUpper : upper = row - high * (2 * run) + u * (2 * run) := responseWindowNeighbor_move
  change responseWindowNeighbor run 2 upper v = _
  rw [responseWindowNeighbor_move, hLow, hUpper, responseWindowNeighbor_move, hPattern,
    show high * (2 * run) = (2 * high) * run by ring,
    show u * (2 * run) = (2 * u) * run by ring]
  simp only [Nat.add_mul] at hMargin ⊢
  omega

private theorem responseReplaceBit_window (z : Fin 65536) (q : Fin 16) (t : Fin 2) :
    (responseReplaceBit z q t).val = responseWindowNeighbor (responseFieldRun q) 2 z.val t.val := by
  change (z.val - ((responseSpinNumbering 16).symm z q).val * responseFieldRun q +
    t.val * responseFieldRun q) % 65536 = _
  rw [responseSpinNumbering_bit, ← responseWindowNeighbor_move]
  apply Nat.mod_eq_of_lt
  have hRun : 0 < responseFieldRun q := by unfold responseFieldRun; positivity
  have hAt : z.val < 2 * responseFieldRun q * 2^q.val := by
    rw [responseFieldWindow_rows]
    exact z.isLt
  simpa only [responseFieldWindow_rows] using responseWindowNeighbor_lt hRun t.isLt hAt

private theorem responseFieldWindow_neighbor (i : Fin 65472) (q : Fin 16) (t : Fin 2) :
    (responseSpinNumbering 16 (Function.update (responseRowBits i) q t)).val =
      responseWindowNeighbor (responseFieldRun q) 2 (responseCertificateFullRow i).val t.val := by
  unfold responseRowBits
  rw [← responseReplaceBit_correct]
  exact responseReplaceBit_window _ _ _

private theorem responseBondWindow_neighbor (i : Fin 65472) (b : Fin 15) (t : Fin 2 × Fin 2) :
    (responseSpinNumbering 16
      (Function.update (Function.update (responseRowBits i) (bondLeft (n := 16) b) t.1)
        (bondRight (n := 16) b) t.2)).val =
      responseWindowNeighbor (responseBondRun b) 4 (responseCertificateFullRow i).val
        (finProdFinEquiv t).val := by
  have he := responseReplaceBit_correct (responseCertificateFullRow i) (bondLeft (n := 16) b) t.1
  have hu : (responseSpinNumbering 16).symm (responseReplaceBit (responseCertificateFullRow i)
      (bondLeft (n := 16) b) t.1) = Function.update (responseRowBits i) (bondLeft (n := 16) b) t.1 := by
    unfold responseRowBits
    rw [he, Equiv.symm_apply_apply]
  rw [← hu, ← responseReplaceBit_correct, responseReplaceBit_window, responseReplaceBit_window,
    responseFieldRun_left, responseFieldRun_right]
  convert responsePairWindow_move (responseBondRun b) (responseCertificateFullRow i).val
    (by unfold responseBondRun; positivity) t.1.val t.2.val using 2 <;> simp [finProdFinEquiv, Nat.add_comm]

/-- Extend unprojected row numbers by zero on the mediator vacuum. -/
def responseLiftWitness (x : Fin 65472 → GaussianInt) (r : ℕ) : GaussianInt :=
  if h : r < 65536 then responseNeighborValue x (responseCertificateReducedRow ⟨r, h⟩) else 0

theorem responseLiftWitness_full (x : Fin 65472 → GaussianInt) (i : Fin 65472) :
    responseLiftWitness x (responseCertificateFullRow i).val = x i := by
  simp [responseLiftWitness, (responseCertificateFullRow i).isLt, responseCertificateReducedRow_full,
    responseNeighborValue]

private theorem responseLiftWitness_at (x : Fin 65472 → GaussianInt) (z : Fin 65536) :
    responseLiftWitness x z.val = responseNeighborValue x (responseCertificateReducedRow z) := by
  simp [responseLiftWitness, z.isLt]

/-- The existing sparse action is the sum of the adjacent binary-window actions. -/
theorem responseStencilMultiply_windows {n : Type*} (X : Matrix (Fin 65472) n GaussianInt)
    (i : Fin 65472) (j : n) :
    responseStencilMultiply X i j =
      (∑ b : Fin 15, responseWindowAction (responseBondRun b) (responseCertificateBond b)
        (responseLiftWitness (fun k => X k j)) (responseCertificateFullRow i).val) +
      (∑ q : Fin 16, responseWindowAction (responseFieldRun q) (responseCertificateField q)
        (responseLiftWitness (fun k => X k j)) (responseCertificateFullRow i).val) := by
  unfold responseStencilMultiply
  congr 1
  · refine Finset.sum_congr rfl fun b _ => ?_
    unfold responseWindowAction
    rw [← (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).sum_comp]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hSlot :
        (finProdFinEquiv (responseRowBits i (bondLeft (n := 16) b), responseRowBits i (bondRight (n := 16) b)) :
          Fin 4) =
          ⟨(responseCertificateFullRow i).val / responseBondRun b % 4, Nat.mod_lt _ (by decide)⟩ := by
      apply Fin.ext
      change (responseRowBits i (bondRight (n := 16) b)).val + 2 * (responseRowBits i (bondLeft (n := 16) b)).val =
        (responseCertificateFullRow i).val / responseBondRun b % 4
      unfold responseRowBits
      rw [responseSpinNumbering_bit, responseSpinNumbering_bit, responseFieldRun_left,
        responseFieldRun_right, responsePairWindow_pattern]
      omega
    unfold responseCertificateBondPair responseBondNeighbor
    rw [Matrix.submatrix_apply, hSlot]
    congr 1
    rw [← responseBondWindow_neighbor, responseLiftWitness_at]
    rfl
  · refine Finset.sum_congr rfl fun q _ => ?_
    unfold responseWindowAction
    refine Finset.sum_congr rfl fun t _ => ?_
    have hSlot : responseRowBits i q =
        ⟨(responseCertificateFullRow i).val / responseFieldRun q % 2, Nat.mod_lt _ (by decide)⟩ :=
      Fin.ext (responseSpinNumbering_bit _ _)
    rw [hSlot, ← responseFieldWindow_neighbor, responseLiftWitness_at]
    rfl

end QMA1D

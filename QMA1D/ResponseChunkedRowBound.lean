import QMA1D.ResponseChunkedAction

/-! Relate the row blocks of the residual and Gram checks to physical action chunks. -/

namespace QMA1D

/-- Reinserting the eight rows of each excluded vacuum moves a row by at most one chunk. -/
theorem responseActionChunkIndex_le_block_succ (b : Fin 1023) (k : Fin 64) :
    (responseActionChunkIndex (finProdFinEquiv (b, k))).val ≤ b.val + 1 := by
  let i : Fin 65472 := finProdFinEquiv (b, k)
  have hi : i.val = k.val + 64 * b.val := rfl
  have hk := k.isLt
  have hiBound := i.isLt
  have hd : i.val / 8 / 1023 = i.val / 8184 := Nat.div_div_eq_div_mul _ _ _
  have h8 := Nat.mod_add_div i.val 8
  have h1023 := Nat.mod_add_div (i.val / 8) 1023
  change (i.val / 8184 * 8192 + (i.val / 8 % 1023 + 1) * 8 + i.val % 8) / 64 ≤ b.val + 1
  omega

end QMA1D

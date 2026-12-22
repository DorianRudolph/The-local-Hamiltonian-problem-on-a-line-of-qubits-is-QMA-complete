import QMA1D.DyadicBitBounds

/-! An explicit binary precision bound for the scaled Part II energy budget. -/

namespace QMA1D

private theorem rational_reciprocal_den_le {q : ℚ} (hq : 0 < q) :
    1 / (q.den : ℚ) ≤ q := by
  have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hnum : (0 : ℚ) < q.num := by
    rw [← Rat.num_div_den q] at hq
    exact (div_pos_iff_of_pos_right hd).1 hq
  have hnum₁ : (1 : ℤ) ≤ q.num := by
    have h : (0 : ℤ) < q.num := by exact_mod_cast hnum
    omega
  calc
    _ ≤ (q.num : ℚ) / q.den := div_le_div_of_nonneg_right (by exact_mod_cast hnum₁) hd.le
    _ = _ := Rat.num_div_den q

private theorem nat_le_binary_width_pow (n : ℕ) : n ≤ 2 ^ (n.log2 + 1) := by
  simpa only [Nat.log2_eq_log_two, Nat.succ_eq_add_one] using
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le

/-- A guard-bit count expressed directly in the binary lengths of the input numbers. -/
def partIIMeshBits (L n N : ℕ) (c δ : ℚ) : ℕ :=
  L + (4 + ((3 * N).log2 + 1) + 6 * (n.log2 + 1) + (c.den.log2 + 1) + 3 * (δ.den.log2 + 1))

theorem partIIMeshBits_ge (L n N : ℕ) (c δ : ℚ) : L ≤ partIIMeshBits L n N c δ := by
  unfold partIIMeshBits
  omega

theorem partIIMeshBits_error (L : ℕ) {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    {c δ : ℚ} (hc : 0 < c) (hδ : 0 < δ) :
    3 * (N : ℚ) / (2 : ℚ)^partIIMeshBits L n N c δ ≤
      c * δ^3 / (16 * (n : ℚ)^6) := by
  let k := 4 + ((3 * N).log2 + 1) + 6 * (n.log2 + 1) + (c.den.log2 + 1) + 3 * (δ.den.log2 + 1)
  let A := 16 * (3 * N) * n^6 * c.den * δ.den^3
  have hA : A ≤ 2^k := by
    calc
      _ ≤ 16 * 2^((3 * N).log2 + 1) * (2^(n.log2 + 1))^6 *
          2^(c.den.log2 + 1) * (2^(δ.den.log2 + 1))^3 := by
        dsimp only [A]
        gcongr
        · exact nat_le_binary_width_pow _
        · exact nat_le_binary_width_pow _
        · exact nat_le_binary_width_pow _
        · exact nat_le_binary_width_pow _
      _ = 2^k := by
        dsimp only [k]
        rw [show (16 : ℕ) = 2^4 by decide, ← pow_mul, ← pow_mul,
          ← pow_add, ← pow_add, ← pow_add, ← pow_add]
        congr 1 <;> omega
  have hPow : A ≤ 2 ^ partIIMeshBits L n N c δ :=
    hA.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  have hAq : (0 : ℚ) < (A : ℚ) := by
    apply Nat.cast_pos.mpr
    dsimp only [A]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega))
      (Nat.pow_pos hn)) c.den_pos) (Nat.pow_pos δ.den_pos)
  have hPowq : (A : ℚ) ≤ (2 : ℚ)^partIIMeshBits L n N c δ := by exact_mod_cast hPow
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  have hcq : (0 : ℚ) < c.den := by exact_mod_cast c.den_pos
  have hδq : (0 : ℚ) < δ.den := by exact_mod_cast δ.den_pos
  calc
    _ ≤ 3 * (N : ℚ) / (A : ℚ) := div_le_div_of_nonneg_left (by positivity) hAq hPowq
    _ = (1 / (c.den : ℚ)) * (1 / (δ.den : ℚ))^3 / (16 * (n : ℚ)^6) := by
      dsimp only [A]
      push_cast
      field_simp
    _ ≤ _ := by
      gcongr
      · exact rational_reciprocal_den_le hc
      · exact rational_reciprocal_den_le hδ

end QMA1D

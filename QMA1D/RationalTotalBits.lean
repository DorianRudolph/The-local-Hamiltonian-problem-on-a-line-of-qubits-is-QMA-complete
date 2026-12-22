import QMA1D.RationalProgramBits
import QMA1D.RationalSquareRoot

/-! Reduced widths for total division and fixed rational tables. -/

namespace QMA1D

theorem ratFitsBits_inv_total {q : ℚ} {w : ℕ} (h : RatFitsBits w q) : RatFitsBits w q⁻¹ := by
  by_cases hq : q=0
  · rw [hq,inv_zero]
    exact ratFitsBits_mono (ratFitsBits_pos h) (by unfold RatFitsBits; decide : RatFitsBits 1 0)
  · exact ratFitsBits_inv h hq

theorem ratFitsBits_div_total {a b : ℚ} {p q : ℕ} (ha : RatFitsBits p a) (hb : RatFitsBits q b) :
    RatFitsBits (p+q) (a/b) := by
  rw [div_eq_mul_inv]
  exact ratFitsBits_mul ha (ratFitsBits_inv_total hb)

theorem LinearRatBits.divTotal {ι : Type*} {size : ι → ℕ} {a b : ι → ℚ}
    (ha : LinearRatBits size a) (hb : LinearRatBits size b) : LinearRatBits size (fun i => a i/b i) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  refine ⟨A+B,fun i => ?_⟩
  rw [Nat.add_mul]
  exact ratFitsBits_div_total (hA i) (hB i)

theorem finiteRatEntryBits {ι : Type*} [Fintype ι] (f : ι → ℚ) : ∃ w : ℕ, ∀ i, RatFitsBits w (f i) := by
  let d (i : ι) := max (f i).num.natAbs.log2 (f i).den.log2+1
  let w := 1+∑ i, d i
  refine ⟨w,fun i => ratFitsBits_mono (p := d i) ?_ ?_⟩
  · exact (Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Nat.le_add_left _ _)
  · have h₁ := Nat.succ_le_succ (le_max_left (f i).num.natAbs.log2 (f i).den.log2)
    have h₂ := Nat.succ_le_succ (le_max_right (f i).num.natAbs.log2 (f i).den.log2)
    exact ⟨Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) h₁),
      Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) h₂)⟩

theorem rationalSqrtDyadic_bits {x : ℚ} {w : ℕ} (h : RatFitsBits w x) (p : ℕ) :
    RatFitsBits (w+3*p+1) (rationalSqrtDyadic x p) := by
  have hw := ratFitsBits_pos h
  have hN := ratFitsBits_natCast _ (rationalSqrtIndex_magnitude h p).2 (by omega)
  exact ratFitsBits_mono (by omega) (ratFitsBits_div_total hN (ratFitsBits_two_pow p))

end QMA1D

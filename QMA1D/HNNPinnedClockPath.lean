import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

/-! Lower bound for a computation path terminated by an endpoint penalty. -/

namespace QMA1D

private def anchoredDifference {G : Type*} [Sub G] (f : ℕ → G) : ℕ → G
  | 0 => f 0
  | j+1 => f (j+1) - f j

private theorem anchoredDifference_telescopes {G : Type*} [AddCommGroup G] (f : ℕ → G) (j : ℕ) :
    (∑ t ∈ Finset.range (j+1), anchoredDifference f t) = f j := by
  induction j with
  | zero => simp [anchoredDifference]
  | succ j ih => rw [Finset.sum_range_succ, ih, anchoredDifference, add_sub_cancel]

/-- A Poincaré bound on a finite path with an endpoint penalty. It applies to vector-valued
computation amplitudes and gives an inverse-square energy lower bound on normalized states. -/
theorem pinnedClockPath_squaredNorm_le {G : Type*} [NormedAddCommGroup G] (f : ℕ → G) (n : ℕ) :
    (∑ t ∈ Finset.range (n+1), ‖f t‖^2) ≤ (n+1 : ℝ)^2 *
      (‖f 0‖^2 + ∑ t ∈ Finset.range n, ‖f (t+1) - f t‖^2) := by
  let R := Finset.range (n+1)
  let E := ∑ t ∈ R, ‖anchoredDifference f t‖^2
  have hB (j : ℕ) (hj : j ∈ R) : ‖f j‖^2 ≤ (n+1 : ℝ)*E := by
    have hIncl : Finset.range (j+1) ⊆ R := Finset.range_subset_range.mpr (Finset.mem_range.mp hj)
    have hNorm : ‖f j‖ ≤ ∑ t ∈ R, ‖anchoredDifference f t‖ := by
      rw [← anchoredDifference_telescopes f j]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg hIncl fun _ _ _ => norm_nonneg _)
    calc
      _ ≤ (∑ t ∈ R, ‖anchoredDifference f t‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hNorm _
      _ ≤ (R.card : ℝ) * E := sq_sum_le_card_mul_sum_sq
      _ = _ := by simp [R]
  have hE : E = ‖f 0‖^2 + ∑ t ∈ Finset.range n, ‖f (t+1) - f t‖^2 := by
    dsimp only [E, R]
    rw [Finset.sum_range_succ']
    simp only [anchoredDifference]
    exact add_comm ..
  calc
    _ ≤ ∑ _ ∈ R, (n+1 : ℝ)*E := Finset.sum_le_sum hB
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, R, Finset.card_range, Nat.cast_add, Nat.cast_one, hE]; ring

/-- With the conventional factor one half, the pinned clock has energy at least
`1/(2(n+1)²)` on every normalized vector. -/
theorem pinnedClockPath_normalized_energy {G : Type*} [NormedAddCommGroup G]
    (f : ℕ → G) (n : ℕ) (hf : ∑ t ∈ Finset.range (n+1), ‖f t‖^2 = 1) :
    1 / (2 * (n+1 : ℝ)^2) ≤ (‖f 0‖^2 + ∑ t ∈ Finset.range n, ‖f (t+1) - f t‖^2) / 2 := by
  have h := pinnedClockPath_squaredNorm_le f n
  rw [hf] at h
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

private theorem clockDifference_sum_range {G : Type*} [AddCommGroup G] (f : ℕ → G) (n : ℕ) :
    (∑ j ∈ Finset.range n, (f (j+1) - f j)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; abel

private theorem clockPairDistance_sq_le {G : Type*} [NormedAddCommGroup G] (f : ℕ → G) (n i j : ℕ)
    (hij : i ≤ j) (hj : j ≤ n) :
    ‖f j-f i‖^2 ≤ (n+1 : ℝ) * ∑ k ∈ Finset.range n, ‖f (k+1)-f k‖^2 := by
  let S := Finset.Ico i j
  let R := Finset.range n
  have hIncl : S ⊆ R := fun k hk => Finset.mem_range.mpr ((Finset.mem_Ico.mp hk).2.trans_le hj)
  have hCard : (S.card : ℝ) ≤ n+1 := by
    have h := Finset.card_le_card hIncl
    dsimp only [R] at h
    rw [Finset.card_range] at h
    exact_mod_cast h.trans (Nat.le_succ n)
  have hSum : (∑ k ∈ S, (f (k+1)-f k)) = f j-f i := by
    dsimp only [S]
    rw [Finset.sum_Ico_eq_sub _ hij, clockDifference_sum_range, clockDifference_sum_range, sub_sub_sub_cancel_right]
  have hNonneg : 0 ≤ ∑ k ∈ R, ‖f (k+1)-f k‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ = ‖∑ k ∈ S, (f (k+1)-f k)‖^2 := by rw [hSum]
    _ ≤ (∑ k ∈ S, ‖f (k+1)-f k‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ (S.card : ℝ) * ∑ k ∈ S, ‖f (k+1)-f k‖^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (S.card : ℝ) * ∑ k ∈ R, ‖f (k+1)-f k‖^2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hIncl fun _ _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right hCard hNonneg

theorem pinnedClockPath_atLast_squaredNorm_le {G : Type*} [NormedAddCommGroup G]
    (f : ℕ → G) (n : ℕ) :
    (∑ t ∈ Finset.range (n+1), ‖f t‖^2) ≤ 2*(n+1 : ℝ)^2 *
      (‖f n‖^2 + ∑ t ∈ Finset.range n, ‖f (t+1) - f t‖^2) := by
  let E := ∑ t ∈ Finset.range n, ‖f (t+1)-f t‖^2
  have hn : (1:ℝ)≤n+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h (t : ℕ) (ht : t ∈ Finset.range (n+1)) :
      ‖f t‖^2 ≤ 2*(n+1 : ℝ)*(‖f n‖^2+E) := by
    have hD := clockPairDistance_sq_le f n t n
      (Nat.le_of_lt_succ (Finset.mem_range.mp ht)) le_rfl
    have hTriangle : ‖f t‖≤‖f n‖+‖f n-f t‖ := by
      have hh := norm_add_le (f n) (f t-f n)
      rw [show f n+(f t-f n)=f t by abel, norm_sub_rev] at hh
      exact hh
    calc
      _ ≤ (‖f n‖+‖f n-f t‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hTriangle _
      _ ≤ 2*‖f n‖^2+2*‖f n-f t‖^2 := by nlinarith [sq_nonneg (‖f n‖-‖f n-f t‖)]
      _ ≤ 2*(n+1 : ℝ)*(‖f n‖^2+E) := by
        change ‖f n-f t‖^2≤(n+1 : ℝ)*E at hD
        nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg ‖f n‖)]
  calc
    _ ≤ ∑ t ∈ Finset.range (n+1), 2*(n+1 : ℝ)*(‖f n‖^2+E) := Finset.sum_le_sum h
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,E]; ring

/-- A mean-zero computation path has squared norm bounded by the squared path length times
its propagation energy. This gives an inverse-polynomial spectral gap above the history state. -/
theorem meanZeroClockPath_squaredNorm_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : ℕ → G) (n : ℕ) (hMean : ∑ t ∈ Finset.range (n+1), f t = 0) :
    (∑ t ∈ Finset.range (n+1), ‖f t‖^2) ≤ (n+1 : ℝ)^2 *
      ∑ t ∈ Finset.range n, ‖f (t+1)-f t‖^2 := by
  let R := Finset.range (n+1)
  let E := ∑ t ∈ Finset.range n, ‖f (t+1)-f t‖^2
  let M := (n+1 : ℝ)
  have hM : 0 < M := by dsimp only [M]; positivity
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hDiff (i j : ℕ) (hi : i ∈ R) (hj : j ∈ R) : ‖f j-f i‖ ≤ Real.sqrt (M*E) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (mul_nonneg hM.le hE)]
    rcases le_total i j with h | h
    · exact clockPairDistance_sq_le f n i j h (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    · rw [norm_sub_rev]
      exact clockPairDistance_sq_le f n j i h (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hNorm (j : ℕ) (hj : j ∈ R) : ‖f j‖^2 ≤ M*E := by
    have hSum : (∑ i ∈ R, (f j-f i)) = M • f j := by
      rw [Finset.sum_sub_distrib]
      change (∑ _ ∈ R, f j) - (∑ t ∈ Finset.range (n+1), f t) = _
      rw [hMean, sub_zero, Finset.sum_const]
      simp [R, M, ← Nat.cast_smul_eq_nsmul ℝ]
    have h : ‖M • f j‖ ≤ M*Real.sqrt (M*E) := by
      rw [← hSum]
      calc
        _ ≤ ∑ i ∈ R, ‖f j-f i‖ := norm_sum_le _ _
        _ ≤ ∑ _ ∈ R, Real.sqrt (M*E) := Finset.sum_le_sum fun i hi => hDiff i j hi hj
        _ = _ := by simp [R, M, nsmul_eq_mul]
    rw [norm_smul, Real.norm_of_nonneg hM.le] at h
    have h' := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr (le_of_mul_le_mul_left h hM)
    rwa [Real.sq_sqrt (mul_nonneg hM.le hE)] at h'
  calc
    _ ≤ ∑ _ ∈ R, M*E := Finset.sum_le_sum hNorm
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, R, Finset.card_range, Nat.cast_add, Nat.cast_one, M, E]; ring

end QMA1D

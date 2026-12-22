import QMA1D.InverseSeriesPrecision
import QMA1D.DyadicBitBounds
import Mathlib.Analysis.Normed.Group.Constructions

/-! Dyadic response iteration keeps all intermediate iterates in the certified box. -/

namespace QMA1D

def clampCoordinate {K : Type*} [LinearOrder K] [Neg K] (r x : K) : K := max (-r) (min r x)

private theorem clampCoordinate_dist_le {r x y : ℝ} (hy : |y| ≤ r) :
    |clampCoordinate r x - y| ≤ |x-y| := by
  obtain ⟨hl, hh⟩ := abs_le.mp hy
  unfold clampCoordinate
  by_cases hx : x ≤ r
  · rw [min_eq_right hx]
    by_cases hx' : -r ≤ x
    · rw [max_eq_right hx']
    · have h := le_of_not_ge hx'
      rw [max_eq_left h, abs_of_nonpos (by linarith : -r-y ≤ 0), abs_of_nonpos (by linarith : x-y ≤ 0)]
      linarith
  · have h := le_of_not_ge hx
    have hr : -r ≤ r := by linarith
    rw [min_eq_left h, max_eq_right hr, abs_of_nonneg (by linarith : 0 ≤ r-y),
      abs_of_nonneg (by linarith : 0 ≤ x-y)]
    linarith

private theorem clampCoordinate_bound {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    |clampCoordinate r x| ≤ r := abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem rational_clampCoordinate_cast (r x : ℚ) :
    ((clampCoordinate r x : ℚ) : ℝ) = clampCoordinate (r : ℝ) (x : ℝ) := by
  unfold clampCoordinate
  norm_cast

/-- Keep a fixed precision and clamp each approximate response update into the certified cube. -/
def rationalResponseIterate {ι : Type*} (T : (ι → ℚ) → ι → ℚ) (r : ℚ) (p : ℕ) : ℕ → ι → ℚ
  | 0 => 0
  | k+1 => fun i => clampCoordinate r (roundDyadicRat p (T (rationalResponseIterate T r p k) i))

private def rationalVectorCast {ι : Type*} (x : ι → ℚ) : ι → ℝ := fun i => (x i : ℝ)

private theorem roundedResponseIterate_bound {ι : Type*} [Fintype ι] (T : (ι → ℚ) → ι → ℚ) (r : ℚ)
    (hr : 0 ≤ (r : ℝ)) (p k : ℕ) : ‖rationalVectorCast (rationalResponseIterate T r p k)‖ ≤ (r : ℝ) := by
  cases k with
  | zero => change ‖(0 : ι → ℝ)‖ ≤ _; simpa using hr
  | succ k =>
    apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro i
    simp only [rationalVectorCast, rationalResponseIterate, rational_clampCoordinate_cast, Real.norm_eq_abs]
    exact clampCoordinate_bound hr _

/-- With a contraction factor at most one half, `p+1` clamped rational updates suffice
for `p` bits when the evaluation error is at most one dyadic mesh per step. -/
theorem rationalResponseIterate_error {ι : Type*} [Fintype ι] (T : (ι → ℝ) → ι → ℝ)
    (Tq : (ι → ℚ) → ι → ℚ) (r : ℚ) (hr : 0 ≤ (r : ℝ)) (hr₁ : (r : ℝ) ≤ 1)
    (z : ι → ℝ) (hz : ‖z‖ ≤ (r : ℝ)) (hFix : T z = z)
    (hLip : ∀ x, ‖x‖ ≤ (r : ℝ) → ‖T x - T z‖ ≤ (1/2 : ℝ) * ‖x - z‖)
    (p : ℕ) (hEval : ∀ x, ‖rationalVectorCast x‖ ≤ (r : ℝ) →
      ‖rationalVectorCast (Tq x) - T (rationalVectorCast x)‖ ≤ (1 / 2 : ℝ)^(p+3)) :
    ‖rationalVectorCast (rationalResponseIterate Tq r (p+3) (p+1)) - z‖ ≤ (1 / 2 : ℝ)^p := by
  let d := (1 / 2 : ℝ)^(p+3)
  let x (k : ℕ) := rationalResponseIterate Tq r (p+3) k
  let E (k : ℕ) := ‖rationalVectorCast (x k) - z‖
  have hStep (k : ℕ) : E (k+1) ≤ (1/2 : ℝ) * E k + 2*d := by
    have hX := roundedResponseIterate_bound Tq r hr (p+3) k
    apply (pi_norm_le_iff_of_nonneg (by dsimp only [E, d]; positivity)).mpr
    intro i
    have hz' : |z i| ≤ (r : ℝ) := by rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm z i).trans hz
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    change |((clampCoordinate r (roundDyadicRat (p+3) (Tq (x k) i)) : ℚ) : ℝ) - z i| ≤ _
    rw [rational_clampCoordinate_cast]
    refine (clampCoordinate_dist_le hz').trans ?_
    have hT := hLip (rationalVectorCast (x k)) hX
    have hE := hEval (x k) hX
    have hT' := (norm_le_pi_norm (T (rationalVectorCast (x k)) - T z) i).trans hT
    have hE' := (norm_le_pi_norm (rationalVectorCast (Tq (x k)) - T (rationalVectorCast (x k))) i).trans hE
    simp only [hFix, rationalVectorCast, Pi.sub_apply, Real.norm_eq_abs] at hT' hE'
    have hR := roundDyadic_error (p+3) (Tq (x k) i : ℝ)
    rw [← roundDyadicRat_eq, ← one_div_pow] at hR
    let a : ℝ := (roundDyadicRat (p+3) (Tq (x k) i) : ℚ)
    let b : ℝ := Tq (x k) i
    let c := T (rationalVectorCast (x k)) i
    change |a-z i| ≤ _
    rw [show a - z i = (a-b) + ((b-c) + (c-z i)) by ring]
    exact (abs_add_le _ _).trans (add_le_add hR ((abs_add_le _ _).trans (add_le_add hE' hT')))
      |>.trans_eq (by dsimp only [d, E]; ring)
  have hE := inexactContraction_error E (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
    (by dsimp only [d]; positivity : 0 ≤ 2*d) hStep (p+1)
  have hZero : E 0 ≤ 1 := by
    change ‖(0 : ι → ℝ) - z‖ ≤ 1
    simpa only [zero_sub, norm_neg] using hz.trans hr₁
  refine hE.trans ?_
  calc
    _ ≤ (1/2 : ℝ)^(p+1) * 1 + (2*d)/(1-1/2) := add_le_add (mul_le_mul_of_nonneg_left hZero (by positivity)) (le_refl _)
    _ = _ := by dsimp only [d]; rw [pow_succ, pow_add]; ring

end QMA1D

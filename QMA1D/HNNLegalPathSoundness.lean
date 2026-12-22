import QMA1D.HNNHistoryPropagation
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-! Soundness on a legal history path from the ancilla and final rejection penalties. -/

namespace QMA1D

section

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

private theorem hnnPath_endpoints {f : ℕ → G} (n : ℕ) :
    ‖f n-f 0‖^2 ≤ (n : ℝ) * ∑ t ∈ Finset.range n, ‖f (t+1)-f t‖^2 := by
  have hSum : (∑ t ∈ Finset.range n, (f (t+1)-f t)) = f n-f 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; abel
  rw [← hSum]
  calc
    _ ≤ (∑ t ∈ Finset.range n, ‖f (t+1)-f t‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ _ := by simpa only [Finset.card_range] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := fun t => ‖f (t+1)-f t‖))

private theorem hnnLegalPath_initial_norm (P Q : G →L[ℂ] G) (hP : ∀ v, P (P v) = P v)
    (hQ : ‖Q‖ ≤ 1) (hReject : ∀ v, P v = v → ‖v‖ ≤ 2*‖Q v‖) (v : G) :
    ‖v‖ ≤ 2*‖Q v‖ + 3*‖v-P v‖ := by
  have hQBound (x : G) : ‖Q x‖ ≤ ‖x‖ :=
    (Q.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hQ)
  have hAux : ‖Q (P v)‖ ≤ ‖Q v‖ + ‖v-P v‖ := by
    have h : Q (P v) = Q v - Q (v-P v) := by rw [map_sub, sub_sub_cancel]
    rw [h]
    exact (norm_sub_le _ _).trans (add_le_add (le_refl _) (hQBound _))
  calc
    ‖v‖ = ‖P v+(v-P v)‖ := by rw [add_comm, sub_add_cancel]
    _ ≤ ‖P v‖ + ‖v-P v‖ := norm_add_le _ _
    _ ≤ 2*(‖Q v‖+‖v-P v‖)+‖v-P v‖ :=
      add_le_add ((hReject (P v) (hP v)).trans (mul_le_mul_of_nonneg_left hAux (by norm_num))) (le_refl _)
    _ = _ := by ring

/-- In clock coordinates, an initialization projector and a final rejection contraction
give an inverse-cubic lower bound on every normalized legal-path state. -/
theorem hnnLegalPath_soundness (P Q : G →L[ℂ] G)
    (hP : ∀ v, P (P v) = P v) (hQ : ‖Q‖ ≤ 1)
    (hReject : ∀ v, P v = v → ‖v‖ ≤ 2*‖Q v‖)
    (f : ℕ → G) (n : ℕ) (hNorm : ∑ t ∈ Finset.range (n+1), ‖f t‖^2 = 1) :
    1/(34*(n+1 : ℝ)^3) ≤
      ‖f 0-P (f 0)‖^2 + ‖Q (f n)‖^2 + ∑ t ∈ Finset.range n, ‖f (t+1)-f t‖^2 := by
  let a := ‖f 0-P (f 0)‖
  let b := ‖Q (f n)‖
  let c := ‖f n-f 0‖
  let S := ∑ t ∈ Finset.range n, ‖f (t+1)-f t‖^2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hOut : ‖Q (f 0)‖ ≤ b+c := by
    have h : Q (f 0) = Q (f n)-Q (f n-f 0) := by rw [map_sub, sub_sub_cancel]
    rw [h]
    exact (norm_sub_le _ _).trans (add_le_add (le_refl _)
      ((Q.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hQ)))
  have hIni : ‖f 0‖ ≤ 3*a+2*b+2*c := by
    have h := hnnLegalPath_initial_norm P Q hP hQ hReject (f 0)
    dsimp only [a] at *
    linarith
  have hEndpoints : c^2 ≤ (n : ℝ)*S := hnnPath_endpoints n
  have hSquare : ‖f 0‖^2 ≤ 17*(a^2+b^2+c^2) := by
    refine (sq_le_sq₀ (norm_nonneg _) (by dsimp only [a, b, c]; positivity)).mpr hIni |>.trans ?_
    nlinarith [sq_nonneg (2*a-3*b), sq_nonneg (2*a-3*c), sq_nonneg (2*b-2*c)]
  have hPoly : ‖f 0‖^2+S ≤ 17*(n+1 : ℝ)*(a^2+b^2+S) := by
    have h₁ := mul_le_mul_of_nonneg_left hEndpoints (show 0 ≤ (17 : ℝ) by norm_num)
    have h₂ := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (add_nonneg (sq_nonneg a) (sq_nonneg b))
    linarith
  have hPath := pinnedClockPath_squaredNorm_le f n
  rw [hNorm] at hPath
  have hFinal : 1 ≤ (n+1 : ℝ)^2 * (17*(n+1 : ℝ)*(a^2+b^2+S)) :=
    hPath.trans (mul_le_mul_of_nonneg_left hPoly (sq_nonneg _))
  apply (div_le_iff₀ (by positivity)).mpr
  have hNonneg : 0 ≤ a^2+b^2+S := by positivity
  have hScale := mul_le_mul_of_nonneg_right
    (show (17 : ℝ) * (n+1 : ℝ)^3 ≤ 34 * (n+1 : ℝ)^3 by gcongr; norm_num) hNonneg
  calc
    _ ≤ (17 : ℝ) * (n+1 : ℝ)^3 * (a^2+b^2+S) := hFinal.trans_eq (by ring)
    _ ≤ (34 : ℝ) * (n+1 : ℝ)^3 * (a^2+b^2+S) := hScale
    _ = _ := mul_comm _ _

end
end QMA1D

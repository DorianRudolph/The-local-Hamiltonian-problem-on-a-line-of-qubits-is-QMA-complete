import QMA1D.CoreBisection
import QMA1D.CoreEncoding
import QMA1D.RationalSquareRoot

/-! Compute the core doublet entries from rational approximations to the cubic root and square roots. -/

namespace QMA1D

/-- Separate the algebraic parameter from the ground energy in the core eigenvector. -/
def coreExcitationAt {F : Type*} [Field F] (x s : F) : Fin 3 → F :=
  ![2 / (-x - 2*s), 1, 2 / (2*s - x)]

private theorem coreExcitationAt_cast (x s : ℚ) (i : Fin 3) :
    ((coreExcitationAt x s i : ℚ) : ℝ) = coreExcitationAt (x : ℝ) (s : ℝ) i := by
  fin_cases i <;> simp [coreExcitationAt]

private theorem inverseDifference_le {a b d : ℝ} (ha : d ≤ a) (hb : d ≤ b) (hd : 0 < d) :
    |2/a - 2/b| ≤ (2/d^2) * |a-b| := by
  have ha₀ := hd.trans_le ha
  have hb₀ := hd.trans_le hb
  have h : 2/a - 2/b = 2*(b-a)/(a*b) := by field_simp [ha₀.ne', hb₀.ne']
  rw [h, abs_div, abs_of_pos (mul_pos ha₀ hb₀), abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_sub_comm b a, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (abs_nonneg _)) (sq_pos_of_pos hd)
    (by simpa only [pow_two] using mul_le_mul ha hb hd.le ha₀.le)

private theorem coreExcitationAt_nonneg_le {x s : ℝ} (hx : x ≤ -4) (hs : 0 ≤ s) (hs' : s ≤ 7/4) (i : Fin 3) :
    0 ≤ coreExcitationAt x s i ∧ coreExcitationAt x s i ≤ 4 := by
  have hLeft : 0 < -x - 2*s := by linarith
  have hRight : 0 < 2*s-x := by linarith
  fin_cases i
  · exact ⟨div_nonneg (by norm_num) hLeft.le, (div_le_iff₀ hLeft).mpr (by linarith)⟩
  · exact ⟨zero_le_one, by change (1 : ℝ) ≤ 4; norm_num⟩
  · exact ⟨div_nonneg (by norm_num) hRight.le, (div_le_iff₀ hRight).mpr (by linarith)⟩

private theorem coreExcitationAt_lipschitz {x y s t : ℝ} (hx : x ≤ -4) (hy : y ≤ -4)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hs' : s ≤ 7/4) (ht' : t ≤ 7/4) (i : Fin 3) :
    |coreExcitationAt x s i - coreExcitationAt y t i| ≤ 8 * (|x-y| + 2*|s-t|) := by
  have hDen (a b : ℝ) (h : a = x-y ∨ a = -(x-y)) (h' : b = 2*(s-t) ∨ b = -(2*(s-t))) :
      |a + b| ≤ |x-y| + 2*|s-t| := by
    refine (abs_add_le a b).trans_eq ?_
    have ha : |a| = |x-y| := by rcases h with rfl | rfl <;> simp only [abs_neg]
    have hb : |b| = 2*|s-t| := by rcases h' with rfl | rfl <;> simp [abs_mul]
    rw [ha, hb]
  have hC : 2 / (1 / 2 : ℝ)^2 = 8 := by norm_num
  fin_cases i
  · change |2/(-x-2*s) - 2/(-y-2*t)| ≤ _
    refine (inverseDifference_le (d := 1/2) (by linarith) (by linarith) (by norm_num)).trans ?_
    rw [hC, show (-x-2*s)-(-y-2*t) = -(x-y) + -(2*(s-t)) by ring]
    exact mul_le_mul_of_nonneg_left (hDen _ _ (Or.inr rfl) (Or.inr rfl)) (by norm_num)
  · change |(1 : ℝ)-1| ≤ _
    rw [sub_self, abs_zero]
    positivity
  · change |2/(2*s-x) - 2/(2*t-y)| ≤ _
    refine (inverseDifference_le (d := 1/2) (by linarith) (by linarith) (by norm_num)).trans ?_
    rw [hC, show (2*s-x)-(2*t-y) = -(x-y) + 2*(s-t) by ring]
    exact mul_le_mul_of_nonneg_left (hDen _ _ (Or.inr rfl) (Or.inl rfl)) (by norm_num)

private theorem coreExcitationAt_norm_one_le (x s : ℝ) :
    1 ≤ Real.sqrt (∑ i, (coreExcitationAt x s i)^2) := by
  apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), Fin.sum_univ_three]
  change (1 : ℝ)^2 ≤ (coreExcitationAt x s 0)^2 + (1 : ℝ)^2 + (coreExcitationAt x s 2)^2
  nlinarith [sq_nonneg (coreExcitationAt x s 0), sq_nonneg (coreExcitationAt x s 2)]

/-- Compute the normalized excitation coordinates through two dyadic square-root evaluations. -/
def coreExcitationDyadic (bits : ℕ) (i : Fin 3) : ℚ :=
  let u := coreExcitationAt (coreGroundDyadic bits) (rationalSqrtDyadic 3 bits)
  u i / rationalSqrtDyadic (∑ j, (u j)^2) bits

set_option maxHeartbeats 1300000 in
/-- Twelve guard bits yield the requested accuracy in each normalized core coordinate. -/
theorem coreExcitationDyadic_error (p : ℕ) (i : Fin 3) :
    |(coreExcitationDyadic (p+12) i : ℝ) - coreNormalizedExcitation coreGroundLevel i| ≤ 1 / 2^p := by
  let b := p+12
  let η : ℝ := 1 / 2^b
  let x := coreGroundDyadic b
  let s := rationalSqrtDyadic 3 b
  let u := coreExcitationAt x s
  let U := coreExcitationAt (x : ℝ) (s : ℝ)
  let V := coreExcitationVector coreGroundLevel
  let g := Real.sqrt (∑ j, (U j)^2)
  let h := Real.sqrt (∑ j, (V j)^2)
  let G := rationalSqrtDyadic (∑ j, (u j)^2) b
  have hsqrt3 : Real.sqrt 3 ≤ 7/4 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 7/4)).mp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hx : (x : ℝ) ≤ -4 := by
    have h := (coreBisectionIndex_bracket b).2.1
    have h' : (x : ℝ) ≤ coreGroundLevel := by
      dsimp only [x]
      rw [coreGroundDyadic, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat]
      exact h
    exact h'.trans coreGroundLevel_spec.1.2.le
  have hs₀ : (0 : ℝ) ≤ s := by dsimp only [s, rationalSqrtDyadic]; push_cast; positivity
  have hs₁ : (s : ℝ) ≤ 7/4 := (rationalSqrtDyadic_interval (by norm_num : (0 : ℚ) ≤ 3) b).1.trans hsqrt3
  have hη : 0 < η := by dsimp only [η]; positivity
  have hη₁ : η ≤ 1/2 := by
    dsimp only [η, b]
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
    simpa only [pow_one] using
      (show (2 : ℝ)^1 ≤ 2^(p+12) from pow_le_pow_right₀ (by norm_num) (by omega))
  have hRat (j : Fin 3) : (u j : ℝ) = U j := coreExcitationAt_cast x s j
  have hGS : ((∑ j, (u j)^2 : ℚ) : ℝ) = ∑ j, (U j)^2 := by push_cast; simp only [hRat]
  have hGnear : |(G : ℝ) - g| ≤ η := by
    dsimp only [G, g]
    rw [← hGS]
    exact (rationalSqrtDyadic_error (Finset.sum_nonneg fun j _ => sq_nonneg (u j)) b).le
  have hg : 1 ≤ g := coreExcitationAt_norm_one_le _ _
  have hh : 1 ≤ h := coreExcitationAt_norm_one_le _ _
  have hG : (1 / 2 : ℝ) ≤ G := by linarith [(abs_le.mp hGnear).1]
  have hUB (j : Fin 3) : 0 ≤ U j ∧ U j ≤ 4 := coreExcitationAt_nonneg_le hx hs₀ hs₁ j
  have hVB (j : Fin 3) : 0 ≤ V j ∧ V j ≤ 4 :=
    coreExcitationAt_nonneg_le coreGroundLevel_spec.1.2.le (Real.sqrt_nonneg _) hsqrt3 j
  have hUV (j : Fin 3) : |U j - V j| ≤ 24*η := by
    have h := coreExcitationAt_lipschitz hx coreGroundLevel_spec.1.2.le hs₀ (Real.sqrt_nonneg _) hs₁ hsqrt3 j
    change |U j - V j| ≤ _ at h
    linarith [coreGroundDyadic_error b, (rationalSqrtDyadic_error (by norm_num : (0 : ℚ) ≤ 3) b).le]
  have hSquare (j : Fin 3) : |(U j)^2 - (V j)^2| ≤ 192 * η := by
    have hEq : (U j)^2 - (V j)^2 = (U j - V j) * (U j + V j) := by ring
    rw [hEq, abs_mul, abs_of_nonneg (add_nonneg (hUB j).1 (hVB j).1)]
    have hUV' : U j + V j ≤ 8 := by linarith [(hUB j).2, (hVB j).2]
    exact (mul_le_mul (hUV j) hUV' (add_nonneg (hUB j).1 (hVB j).1) (by positivity)).trans_eq (by ring)
  have hNear : |g-h| ≤ 288 * η := by
    have hS : |g^2-h^2| ≤ 576*η := by
      dsimp only [g, h]
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Fin.sum_univ_three]
      linarith [hSquare 0, hSquare 1, hSquare 2]
    rw [show g^2-h^2 = (g-h)*(g+h) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ g+h)] at hS
    nlinarith [mul_le_mul_of_nonneg_left (show 2 ≤ g+h by linarith) (abs_nonneg (g-h))]
  have hGH : |(G : ℝ) - h| ≤ 289*η := by
    calc
      _ = |((G : ℝ) - g) + (g-h)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  have hG₀ : (0 : ℝ) < G := by linarith
  have hh₀ : 0 < h := by linarith
  have hError : |U i / (G : ℝ) - V i / h| ≤ 2360*η := by
    have hDiff : U i / (G : ℝ) - V i / h = (U i - V i) / G + V i * ((h-G) / (G*h)) := by
      field_simp [hG₀.ne', hh₀.ne']
      ring
    rw [hDiff]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos hG₀, abs_mul, abs_of_nonneg (hVB i).1, abs_div,
      abs_of_pos (mul_pos hG₀ hh₀), abs_sub_comm h]
    have hA : |U i - V i| / (G : ℝ) ≤ 48*η := by
      apply (div_le_iff₀ hG₀).2
      exact (hUV i).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hG) hη.le])
    have hB : |(G : ℝ) - h| / ((G : ℝ)*h) ≤ 578 * η := by
      apply (div_le_iff₀ (mul_pos hG₀ hh₀)).2
      have h' : (1 / 2 : ℝ) ≤ (G : ℝ)*h := hG.trans (le_mul_of_one_le_right hG₀.le hh)
      exact hGH.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr h') hη.le])
    linarith [mul_le_mul (hVB i).2 hB (div_nonneg (abs_nonneg _) (mul_nonneg hG₀.le hh₀.le)) (by norm_num : (0 : ℝ) ≤ 4)]
  have hCast : (coreExcitationDyadic b i : ℝ) = U i / G := by
    dsimp only [coreExcitationDyadic, u, G]
    rw [Rat.cast_div]
    exact congrArg (· / (G : ℝ)) (hRat i)
  change |(coreExcitationDyadic b i : ℝ) - _| ≤ _
  rw [hCast]
  change |U i / (G : ℝ) - h⁻¹ * V i| ≤ _
  rw [mul_comm h⁻¹, ← div_eq_mul_inv]
  refine hError.trans ?_
  dsimp only [η, b]
  rw [pow_add]
  field_simp
  norm_num

end QMA1D

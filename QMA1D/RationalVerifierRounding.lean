import QMA1D.RationalMeasuredVerifier
import QMA1D.FixedExchangeRounding

/-! Reduce arbitrary rational fields to the binary-mesh verifier without changing either promise. -/

namespace QMA1D

set_option maxHeartbeats 1500000

def roundTowardZeroDyadicRat (p : ℕ) (x : ℚ) : ℚ :=
  if x<0 then -roundDyadicRat p (-x) else roundDyadicRat p x

def RationalXYZChain.roundVerifierFields {n : ℕ} (H : RationalXYZChain n) (p : ℕ) : RationalXYZChain n :=
  { H with field := fun q a => roundTowardZeroDyadicRat p (H.field q a) }

def verifierInputPrecision (n : ℕ) (a b : ℚ) : ℕ := sufficientDyadicBits 0 ((b-a)/(24*(n+1 : ℚ)))

def verifierInputThresholds (a b : ℚ) : ℚ × ℚ := (a+(b-a)/8,b-(b-a)/8)

theorem roundTowardZeroDyadicRat_mesh (p : ℕ) (x : ℚ) :
    ∃ z : ℤ, roundTowardZeroDyadicRat p x=(z : ℚ)/2^p := by
  unfold roundTowardZeroDyadicRat roundDyadicRat
  split
  · refine ⟨-⌊(2:ℚ)^p*(-x)⌋,?_⟩
    rw [Int.cast_neg,neg_div]
  · exact ⟨_,rfl⟩

noncomputable section

private theorem roundDyadic_nonneg_le (p : ℕ) {x : ℝ} (hx : 0≤x) :
    (0 : ℝ)≤(roundDyadic p x : ℝ) ∧ (roundDyadic p x : ℝ)≤x := by
  have hp : 0<(2 : ℝ)^p := by positivity
  simp only [roundDyadic,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat]
  refine ⟨div_nonneg (by exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg hp.le hx)) hp.le,?_⟩
  exact (div_le_iff₀ hp).mpr (by rw [mul_comm x]; exact Int.floor_le _)

theorem roundTowardZeroDyadicRat_bound (p : ℕ) (x : ℚ) :
    |(roundTowardZeroDyadicRat p x : ℝ)|≤|(x : ℝ)| ∧
      |(roundTowardZeroDyadicRat p x : ℝ)-(x : ℝ)|≤1/(2 : ℝ)^p := by
  unfold roundTowardZeroDyadicRat
  by_cases hx : x<0
  · rw [if_pos hx,Rat.cast_neg,roundDyadicRat_eq,Rat.cast_neg,abs_neg]
    have h := roundDyadic_nonneg_le p (show 0≤-(x : ℝ) from neg_nonneg.mpr (Rat.cast_nonpos.mpr hx.le))
    refine ⟨?_,?_⟩
    · rw [abs_of_nonneg h.1,abs_of_nonpos (Rat.cast_nonpos.mpr hx.le)]
      exact h.2
    · rw [show -(roundDyadic p (-(x : ℝ)))-(x : ℝ) = -(roundDyadic p (-(x : ℝ))-(-(x : ℝ))) by ring,abs_neg]
      exact roundDyadic_error p _
  · rw [if_neg hx,roundDyadicRat_eq]
    have hx' : 0≤(x : ℝ) := Rat.cast_nonneg.mpr (le_of_not_gt hx)
    have h := roundDyadic_nonneg_le p hx'
    exact ⟨by simpa only [abs_of_nonneg h.1,abs_of_nonneg hx'] using h.2,roundDyadic_error p _⟩

theorem RationalXYZChain.roundVerifierFields_spec {n : ℕ} (H : RationalXYZChain n) {a b : ℚ} (hab : a<b)
    (hF : ∀ i, Real.sqrt (∑ a, (H.interpret.field i a)^2)<2) :
    let p := verifierInputPrecision n a b
    let R := H.roundVerifierFields p
    let T := verifierInputThresholds a b
    (∀ i, Real.sqrt (∑ a, (R.interpret.field i a)^2)<2) ∧
    (∀ i a, ∃ z : ℤ, (R.interpret.field i a : ℝ)=(z : ℝ)/2^p) ∧
    (Emin H.interpret.toMatrix≤(a : ℝ) → Emin R.interpret.toMatrix≤(T.1 : ℝ)) ∧
    ((b : ℝ)≤Emin H.interpret.toMatrix → (T.2 : ℝ)≤Emin R.interpret.toMatrix) ∧
    (T.2 : ℝ)-(T.1 : ℝ)=3*((b : ℝ)-(a : ℝ))/4 := by
  intro p R T
  have hE (q a) := roundTowardZeroDyadicRat_bound p (H.field q a)
  have hWidth (q : Fin n) : Real.sqrt (∑ a, (R.interpret.field q a)^2)≤Real.sqrt (∑ a, (H.interpret.field q a)^2) := by
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro a _
    have h := (hE q a).1
    rw [← sq_abs (R.interpret.field q a),← sq_abs (H.interpret.field q a)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hMesh : 1/(2 : ℝ)^p≤((b : ℝ)-(a : ℝ))/(24*(n+1 : ℝ)) := by
    have hx : 0<(b-a)/(24*(n+1 : ℚ)) := div_pos (sub_pos.mpr hab) (by positivity)
    have h : (1 : ℚ)/(2 : ℚ)^p≤(b-a)/(24*(n+1 : ℚ)) := sufficientDyadicBits_mesh 0 hx
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_sub,Rat.cast_mul,Rat.cast_add,Rat.cast_natCast] using
      (Rat.cast_le (K := ℝ)).mpr h
  have hError : |Emin R.interpret.toMatrix-Emin H.interpret.toMatrix|≤((b : ℝ)-(a : ℝ))/8 := by
    letI : NeZero (2^n) := ⟨by positivity⟩
    refine (emin_sub_abs_le_opNorm _ _).trans ((xyzFields_opNorm_error H.interpret R.interpret rfl rfl
      (fun q a => (hE q a).2)).trans ?_)
    refine (mul_le_mul_of_nonneg_left hMesh (by positivity)).trans ?_
    have hn : (0 : ℝ)≤n := Nat.cast_nonneg _
    have hg : 0<(b : ℝ)-(a : ℝ) := sub_pos.mpr (Rat.cast_lt.mpr hab)
    rw [show 3*(n : ℝ)*(((b : ℝ)-(a : ℝ))/(24*(n+1)))=
      ((n : ℝ)/(n+1))*(((b : ℝ)-(a : ℝ))/8) by
        field_simp [show (n+1 : ℝ)≠0 by positivity]; ring]
    exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
  have hYes : (T.1 : ℝ)=(a : ℝ)+((b : ℝ)-(a : ℝ))/8 := by
    simp only [T,verifierInputThresholds,Rat.cast_add,Rat.cast_div,Rat.cast_sub,Rat.cast_ofNat]
  have hNo : (T.2 : ℝ)=(b : ℝ)-((b : ℝ)-(a : ℝ))/8 := by
    simp only [T,verifierInputThresholds,Rat.cast_div,Rat.cast_sub,Rat.cast_ofNat]
  refine ⟨fun i => (hWidth i).trans_lt (hF i),fun i a => ?_,?_,?_,?_⟩
  · obtain ⟨z,hz⟩ := roundTowardZeroDyadicRat_mesh p (H.field i a)
    refine ⟨z,?_⟩
    change (roundTowardZeroDyadicRat p (H.field i a) : ℝ)=_
    simp only [hz,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat]
  · intro h
    rw [hYes]
    linarith only [h,(abs_le.mp hError).2]
  · intro h
    rw [hNo]
    linarith only [h,(abs_le.mp hError).1]
  · rw [hYes,hNo]
    ring

end

end QMA1D

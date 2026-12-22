import QMA1D.ResponseRationalCalibration
import QMA1D.RationalProgramBits

/-! Dyadic clamping prevents the calibration iteration from accumulating longer denominators. -/

namespace QMA1D

private theorem dyadicMesh_widen {p q : ℕ} (h : p≤q) {x : ℚ}
    (hx : ∃ z : ℤ, x=(z : ℚ)/2^p) : ∃ z : ℤ, x=(z : ℚ)/2^q := by
  obtain ⟨z,rfl⟩ := hx
  refine ⟨z*2^(q-p),?_⟩
  rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  have hq : (2 : ℚ)^q=(2 : ℚ)^p*2^(q-p) := by rw [← pow_add,Nat.add_sub_of_le h]
  rw [hq,mul_div_mul_right _ _ (by positivity)]

theorem responseRationalCalibrationIterate_bits (T : (Fin 9 → ℚ) → Fin 9 → ℚ) (p k : ℕ) (i : Fin 9) :
    RatFitsBits (max p 20+1) (responseRationalCalibrationIterate T (1/2^20) p k i) := by
  cases k with
  | zero =>
    exact ratFitsBits_mono (by omega : 1≤max p 20+1) (by unfold RatFitsBits; decide : RatFitsBits 1 (0 : ℚ))
  | succ k =>
    let r : ℚ := 1/2^20
    let x := roundDyadicRat p (T (responseRationalCalibrationIterate T r p k) i)
    change RatFitsBits _ (eagerFiniteVector _ i)
    rw [eagerFiniteVector_eq]
    change RatFitsBits _ (clampCoordinate r x)
    apply ratFitsBits_dyadicUnit
    · have h₀ : (0 : ℚ)≤r := by unfold r; positivity
      have h₁ : r≤1 := by unfold r; norm_num
      exact (abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩ : |clampCoordinate r x|≤r).trans h₁
    · unfold clampCoordinate
      have hr : ∃ z : ℤ, r=(z : ℚ)/2^(max p 20) := dyadicMesh_widen (le_max_right _ _) ⟨1,by simp [r]⟩
      have hneg : ∃ z : ℤ, -r=(z : ℚ)/2^(max p 20) := by
        obtain ⟨z,hz⟩ := hr
        exact ⟨-z,by rw [Int.cast_neg,neg_div,← hz]⟩
      have hx : ∃ z : ℤ, x=(z : ℚ)/2^(max p 20) := dyadicMesh_widen (le_max_left _ _) ⟨_,rfl⟩
      rcases le_total x r with h|h
      · rw [min_eq_right h]
        rcases le_total (-r) x with h'|h'
        · exact (max_eq_right h').symm ▸ hx
        · exact (max_eq_left h').symm ▸ hneg
      · rw [min_eq_left h,max_eq_right (by unfold r; norm_num)]
        exact hr

end QMA1D

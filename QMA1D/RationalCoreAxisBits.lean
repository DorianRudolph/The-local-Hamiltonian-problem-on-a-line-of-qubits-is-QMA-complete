import QMA1D.RationalCoreAxisContraction
import QMA1D.RationalLongitudinalProgram
import QMA1D.FieldSolveBits
import QMA1D.RationalCorePackedBits

/-! Operand sizes for the calibrated longitudinal axis and its rational rotation. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem ratFitsBits_nonnegativePart {w : ℕ} {a : ℚ} (h : RatFitsBits w a) : RatFitsBits w (max 0 a) := by
  by_cases ha : 0≤a
  · rwa [max_eq_right ha]
  · rw [max_eq_left (le_of_not_ge ha)]
    exact ratFitsBits_mono (ratFitsBits_pos h) (by unfold RatFitsBits; decide : RatFitsBits 1 0)

private theorem twoLevelRadiusRat_bits (p w : ℕ) {x y z : ℚ}
    (hx : RatFitsBits w x) (hy : RatFitsBits w y) (hz : RatFitsBits w z) :
    RatFitsBits (6*w+3*p+6) (twoLevelRadiusRat p x y z) := by
  have h := ratFitsBits_add (ratFitsBits_add (ratFitsBits_pow hx 2) (ratFitsBits_pow hy 2)) (ratFitsBits_pow hz 2)
  exact ratFitsBits_mono (by omega) (rationalSqrtDyadic_bits (ratFitsBits_nonnegativePart h) p)

private theorem twoLevelSeedRat_bits (b : Bool) (p w : ℕ) {x y z : ℚ}
    (hx : RatFitsBits w x) (hy : RatFitsBits w y) (hz : RatFitsBits w z) :
    let S := twoLevelSeedRat b p x y z
    let W := 7*w+3*p+7
    GaussianRatFitsBits W S.1 ∧ GaussianRatFitsBits W S.2 := by
  intro S W
  have h := twoLevelRadiusRat_bits p w hx hy hz
  have h₀ : RatFitsBits W 0 := ratFitsBits_mono (by dsimp only [W]; omega) (by unfold RatFitsBits; decide : RatFitsBits 1 0)
  have hw : w≤W := by dsimp only [W]; omega
  cases b
  · exact ⟨⟨ratFitsBits_mono hw hx,ratFitsBits_mono hw (ratFitsBits_neg hy)⟩,
      ⟨ratFitsBits_mono (by dsimp only [W]; omega) (ratFitsBits_sub h hz),h₀⟩⟩
  · exact ⟨⟨ratFitsBits_mono (by dsimp only [W]; omega) (ratFitsBits_add h hz),h₀⟩,
      ⟨ratFitsBits_mono hw hx,ratFitsBits_mono hw hy⟩⟩

private theorem gaussianNormSqRat_bits {w : ℕ} {x : GaussianRat} (hx : GaussianRatFitsBits w x) :
    RatFitsBits (4*w+3) (gaussianNormSqRat x) :=
  ratFitsBits_mono (by omega) (ratFitsBits_add (ratFitsBits_pow hx.1 2) (ratFitsBits_pow hx.2 2))

theorem twoLevelAxisBasisRat_bits (b : Bool) (p w : ℕ) {x y z : ℚ}
    (hx : RatFitsBits w x) (hy : RatFitsBits w y) (hz : RatFitsBits w z) (i j : Fin 2) :
    let s := 7*w+3*p+7
    GaussianRatFitsBits (9*s+3*p+8) (twoLevelAxisBasisRat b p x y z i j) := by
  intro s
  obtain ⟨hU,hV⟩ := twoLevelSeedRat_bits b p w hx hy hz
  let q := twoLevelSeedRat b p x y z
  have hN := ratFitsBits_nonnegativePart (ratFitsBits_add (gaussianNormSqRat_bits hU) (gaussianNormSqRat_bits hV))
  have hD := ratFitsBits_inv_total (rationalSqrtDyadic_bits hN p)
  have hu := hU.scale hD
  have hv := hV.scale hD
  unfold twoLevelAxisBasisRat
  fin_cases i <;> fin_cases j <;> first
    | exact hu.mono (by change 4*s+3+(4*s+3)+1+3*p+1+s≤_; omega)
    | exact hv.mono (by change 4*s+3+(4*s+3)+1+3*p+1+s≤_; omega)
    | exact hv.star.neg.mono (by change 4*s+3+(4*s+3)+1+3*p+1+s≤_; omega)
    | exact hu.star.mono (by change 4*s+3+(4*s+3)+1+3*p+1+s≤_; omega)

def referenceCoreAxisWidth (c d p : ℕ) : ℕ := 2*referenceControlCompressionBitBound c (responseCoreBasisBitBound d p)+3

theorem referenceCoreZCoordinates_bits : ∃ c d : ℕ, ∀ p,
    let w := referenceCoreAxisWidth c d p
    RatFitsBits w (referenceCoreZX p) ∧ RatFitsBits w (referenceCoreZY p) ∧ RatFitsBits w (referenceCoreZZ p) ∧
      RatFitsBits w (referenceCoreZScalarRat p) := by
  obtain ⟨c,hC,_⟩ := coreControlOperandBits
  obtain ⟨d,hD⟩ := responseRationalCoreBasis_bits
  refine ⟨c,d,?_⟩
  intro p w
  let r := referenceControlCompressionBitBound c (responseCoreBasisBitBound d p)
  have hM (i j) : GaussianRatFitsBits r (referenceCanonicalZRat p i j) :=
    referenceControlCompression_bits _ c _ (hD p) hC .Z i j
  have h₂ : RatFitsBits 2 (2 : ℚ) := by unfold RatFitsBits; decide
  have hr : r≤w := by change r≤2*r+3; omega
  have he : r+r+1+2≤w := by change r+r+1+2≤2*r+3; omega
  exact ⟨ratFitsBits_mono hr (hM 0 1).1,ratFitsBits_mono hr (ratFitsBits_neg (hM 0 1).2),
    ratFitsBits_mono he (ratFitsBits_div_total (ratFitsBits_sub (hM 0 0).1 (hM 1 1).1) h₂),
    ratFitsBits_mono he (ratFitsBits_div_total (ratFitsBits_add (hM 0 0).1 (hM 1 1).1) h₂)⟩

theorem referenceCoreZRotationContractRat_bits : ∃ c d : ℕ, ∀ b C p i j,
    let w := referenceCoreAxisWidth c d p
    let s := 7*w+3*p+7
    GaussianRatFitsBits (C.log2+1+(p+1)+3+(9*s+3*p+8)) (referenceCoreZRotationContractRat b C p i j) := by
  obtain ⟨c,d,h⟩ := referenceCoreZCoordinates_bits
  refine ⟨c,d,?_⟩
  intro b C p i j w s
  obtain ⟨hx,hy,hz,_⟩ := h p
  have hR := twoLevelAxisBasisRat_bits b p w hx hy hz i j
  have hC := ratFitsBits_natCast C Nat.lt_log2_self (by omega)
  have h := ratFitsBits_div_total hC (ratFitsBits_two_pow p)
  have h₁ : RatFitsBits 1 (1:ℚ) := by unfold RatFitsBits; decide
  have hScale := ratFitsBits_div_total h₁ (ratFitsBits_add h₁ h)
  unfold referenceCoreZRotationContractRat
  simp only [Matrix.smul_apply,smul_eq_mul]
  have hSimple (a : ℚ) (z : GaussianRat) : gaussianRatScale a 1*z=gaussianRatScale a z := by
    apply QuadraticAlgebra.ext <;> simp [gaussianRatScale,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  rw [hSimple]
  exact (hR.scale hScale).mono (by change 1+(1+(C.log2+1+(p+1))+1)+(9*s+3*p+8)≤_; dsimp only [s]; omega)

theorem referenceLongitudinalStrengthShift_bits : ∃ c d k : ℕ, ∀ p,
    let w := referenceCoreAxisWidth c d p
    RatFitsBits (6*w+3*p+k+6) (referenceLongitudinalStrengthRat p) ∧
      RatFitsBits (7*w+3*p+k+6) (referenceLongitudinalShiftRat p) := by
  obtain ⟨c,d,hC⟩ := referenceCoreZCoordinates_bits
  obtain ⟨k,hK⟩ := finiteRatEntryBits (fun _ : Unit => responseTargetRat)
  refine ⟨c,d,k,?_⟩
  intro p w
  obtain ⟨hx,hy,hz,hμ⟩ := hC p
  have hr := twoLevelRadiusRat_bits p w hx hy hz
  have h := ratFitsBits_div_total (hK ()) hr
  refine ⟨ratFitsBits_mono (by omega) h,?_⟩
  exact ratFitsBits_mono (by omega) (ratFitsBits_mul h hμ)

end QMA1D

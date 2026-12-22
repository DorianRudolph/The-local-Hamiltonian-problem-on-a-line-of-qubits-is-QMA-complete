import QMA1D.RationalProgramBits
import QMA1D.PartIIRationalRounding

/-! Operand width bounds after directed or nearest dyadic rounding. -/

namespace QMA1D

theorem roundDyadicRat_width {q : ℚ} {w : ℕ} (h : RatFitsBits w q) (p : ℕ) :
    RatFitsBits (w+2*p+2) (roundDyadicRat p q) := by
  have he := ratFitsBits_two_pow p
  have hF := ratFitsBits_floor (ratFitsBits_mul he h)
  have hD := ratFitsBits_div hF he (by positivity)
  exact ratFitsBits_mono (by omega) hD

theorem roundNearestDyadicRat_width {q : ℚ} {w : ℕ} (h : RatFitsBits w q) (p : ℕ) :
    RatFitsBits (w+3*p+5) (roundNearestDyadicRat p q) := by
  have hε : RatFitsBits (p+2) (1/(2*(2 : ℚ)^p)) := by
    rw [← pow_succ',one_div]
    exact ratFitsBits_inv (ratFitsBits_two_pow (p+1)) (by positivity)
  unfold roundNearestDyadicRat
  exact ratFitsBits_mono (by omega) (roundDyadicRat_width (ratFitsBits_add h hε) p)

end QMA1D

import QMA1D.GaussianNeumannBits
import QMA1D.GaussianRationalBits

/-! Reduced coefficient bounds for common-denominator affine matrix recurrences. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000

theorem gaussianIntRat_bits (z : GaussianInt) (p : ℕ) (h : gaussianIntegerMagnitude z≤2^p) :
    GaussianRatFitsBits (p+1) (gaussianIntRat z) := by
  have hw : (2 : ℕ)^p<2^(p+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  unfold gaussianIntegerMagnitude at h
  exact ⟨ratFitsBits_intCast _ ((show z.re.natAbs≤2^p by omega).trans_lt hw) (by omega),
    ratFitsBits_intCast _ ((show z.im.natAbs≤2^p by omega).trans_lt hw) (by omega)⟩

theorem gaussianNeumannRational_bits {n m : ℕ}
    (Q : Matrix (Fin n) (Fin n) GaussianInt) (B : Matrix (Fin n) (Fin m) GaussianInt)
    (d k p q : ℕ) (s : ℚ) (hs : RatFitsBits q s) (hd₀ : 0<d) (hd : d≤2^p) (hn : n≤2^p)
    (hQ : ∀ i j, gaussianIntegerMagnitude (Q i j)≤2^p)
    (hB : ∀ i j, gaussianIntegerMagnitude (B i j)≤2^p) (i : Fin n) (j : Fin m) :
    GaussianRatFitsBits (q+2*p+3+(3*p+2)*k) (gaussianNeumannRational Q B d k s i j) := by
  let S := gaussianNeumannAction Q B d k
  obtain ⟨hD,hM⟩ := gaussianNeumannAction_operand_bits Q B d p k hd (by simpa only [Fintype.card_fin] using hn) hQ hB
  have hD₀ : 0<S.2 := by dsimp only [S]; rw [gaussianNeumannAction_den]; positivity
  have hp (x w : ℕ) (h : x≤2^w) : RatFitsBits (w+1) (x : ℚ) :=
    ratFitsBits_natCast _ (h.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))) (by omega)
  have hScale := ratFitsBits_div (ratFitsBits_mul hs (hp d p hd)) (hp S.2 (p*k) hD)
    (Nat.cast_ne_zero.mpr hD₀.ne')
  have hNum := gaussianIntRat_bits (S.1 i j) (p+(2*p+2)*k) (hM i j)
  change GaussianRatFitsBits _ (gaussianRatScale (s*(d : ℚ)/(S.2 : ℚ)) (gaussianIntRat (S.1 i j)))
  apply (hNum.scale hScale).mono
  ring_nf
  omega

end QMA1D

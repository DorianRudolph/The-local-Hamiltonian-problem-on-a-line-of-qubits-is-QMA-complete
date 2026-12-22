import QMA1D.RationalLagrangeReadout
import QMA1D.RationalTotalBits

/-! Reduced widths of the determinant-free mediator interpolation and its rank-one correction. -/

namespace QMA1D

def rationalReadoutCorrectionBits (n p : ℕ) : ℕ :=
  let w := rationalVandermondeBits n (1+(n+2)*p)
  let u := 1+n*(p+(1+n*p)+w+1)
  2*w+2*u+3

theorem rationalReadoutCorrection_bits {n : ℕ} (a c z g : Fin n → ℚ) (h : ℚ) (p : ℕ)
    (ha : ∀ i, RatFitsBits p (a i)) (hc : ∀ i, RatFitsBits p (c i))
    (hz : ∀ i, RatFitsBits p (z i)) (hg : ∀ i, RatFitsBits p (g i)) (hh : RatFitsBits p h) (i : Fin n) :
    RatFitsBits (rationalReadoutCorrectionBits n p) (rationalReadoutCorrection a c z g h i) := by
  let P := 1+(n+2)*p
  let W := rationalVandermondeBits n P
  let U := 1+n*(p+(1+n*p)+W+1)
  let v := rationalVandermondeSolve a (fun j => z j*g j)
  let w := rationalVandermondeSolve a (fun j => a j^n)
  let ell (x : Fin n → ℚ) := ∑ r : Fin n, c r*h^(n-r.val)*x r
  have hP : 0<P := by unfold P; omega
  have ha' (j : Fin n) : RatFitsBits P (a j) := by
    refine ratFitsBits_mono ?_ (ha j)
    unfold P
    rw [Nat.add_mul]
    omega
  have hV (j : Fin n) : RatFitsBits W (v j) := by
    apply rationalVandermondeSolve_bits a _ P hP ha' _ j
    intro j
    refine ratFitsBits_mono ?_ (ratFitsBits_mul (hz j) (hg j))
    unfold P
    rw [Nat.add_mul]
    omega
  have hW (j : Fin n) : RatFitsBits W (w j) := by
    apply rationalVandermondeSolve_bits a _ P hP ha' _ j
    intro j
    refine ratFitsBits_mono ?_ (ratFitsBits_pow (ha j) n)
    unfold P
    rw [Nat.add_mul]
    omega
  have hL (x : Fin n → ℚ) (hx : ∀ j, RatFitsBits W (x j)) : RatFitsBits U (ell x) := by
    change RatFitsBits U (∑ r : Fin n, c r*h^(n-r.val)*x r)
    have hp (r : Fin n) : RatFitsBits (1+n*p) (h^(n-r.val)) :=
      ratFitsBits_mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _) (ratFitsBits_pow hh _)
    simpa only [Finset.card_univ,Fintype.card_fin,U] using ratFitsBits_finset_sum Finset.univ _ _
      (fun r _ => ratFitsBits_mul (ratFitsBits_mul (hc r) (hp r)) (hx r))
  have he := ratFitsBits_sub (by unfold RatFitsBits; decide : RatFitsBits 1 (1:ℚ)) (hL w hW)
  have hρ := ratFitsBits_mul (hL v hV) (ratFitsBits_inv_total he)
  change RatFitsBits (2*W+2*U+3) (v i+ell v/(1-ell w)*w i)
  rw [div_eq_mul_inv]
  exact ratFitsBits_mono (by omega) (ratFitsBits_add (hV i) (ratFitsBits_mul hρ (hW i)))

end QMA1D

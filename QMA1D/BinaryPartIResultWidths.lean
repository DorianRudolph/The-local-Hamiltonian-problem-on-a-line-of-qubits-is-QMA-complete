import QMA1D.BinaryPartIPolynomial
import QMA1D.RationalOutputBits
import QMA1D.RoundingResultWidths

/-! Polynomial sizes of the binary Part I output, uniform over the positive compiler parameters. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem rationalInputBits_le_of_fits (n : ℕ) {δ : ℚ} {w : ℕ} (h : RatFitsBits w δ) :
    rationalInputBits n δ≤n+w := by
  have hDen : δ.den.log2<w := (Nat.log2_lt δ.den_ne_zero).2 h.2
  have hNum : δ.num.natAbs.log2<w := by
    by_cases hz : δ.num.natAbs=0
    · simpa only [hz,Nat.log2_zero] using ratFitsBits_pos h
    · exact (Nat.log2_lt hz).2 h.1
  exact max_le ((Nat.log2_le_self _).trans (Nat.le_add_right ..))
    (max_le (hNum.le.trans (Nat.le_add_left ..)) (hDen.le.trans (Nat.le_add_left ..)))

theorem partIRationalCompute_polynomial_width (p : PartIRationalParameters) (hp : p.positiveScales) :
    ∃ c d : ℕ, ∀ (x : PartIRationalSize) (w : ℕ)
      (H : Fin (x.length-1) → Matrix (Fin 64) (Fin 64) GaussianRat),
    (∀ e i j, GaussianRatFitsBits w (H e i j)) →
    let R := partIRationalCompute p x.length_ge x.gap H
    let W := c*(partIBinaryInputMeasure x w+1)^d
    R.1.fitsBits W ∧ RatFitsBits W R.2 := by
  obtain ⟨C,K,a,b,M,s,c,d,e,f,g,h⟩ := partIRationalUnrounded_bits p hp
  obtain ⟨D,hD⟩ := partIRationalNormalizer_bits p hp
  obtain ⟨P,hP⟩ := partIRationalOutputBits_linear
  obtain ⟨K₀,L₀,A₀,D₀,M₀,hPrecBits⟩ := partIRationalTables_bits p hp
  let input (i : PartIRationalSize × ℕ) := partIBinaryInputMeasure i.1 i.2
  let n (i : PartIRationalSize × ℕ) := i.1.length
  let w (i : PartIRationalSize × ℕ) := i.2
  let S (i : PartIRationalSize × ℕ) := rationalInputBits i.1.length i.1.gap+1
  let η (i : PartIRationalSize × ℕ) := i.1.gap/64
  let t (i : PartIRationalSize × ℕ) := (rationalPathSiteScales (n i) p.siteDrive (η i)).1
  let r (i : PartIRationalSize × ℕ) := (rationalPathSiteScales (n i) p.siteDrive (η i)).2
  let q (i : PartIRationalSize × ℕ) := rationalPathSiteBits (n i) (η i) (t i) (r i) p.sitePrecision
  let A (i : PartIRationalSize × ℕ) := C*S i+w i
  let B (i : PartIRationalSize × ℕ) := siteLookupTableBitBound a b (A i) (q i+p.siteExtra)
    (siteContactPrecision (q i+p.siteExtra) p.contactExtra) (p.siteStride*q i)
  let U (i : PartIRationalSize × ℕ) := rationalReadoutCorrectionBits medD (M*(A i+B i+1))
  let V (i : PartIRationalSize × ℕ) := rationalPathPhysicalWidth c d e f g (n i) (s*S i) (U i)
  let W (i : PartIRationalSize × ℕ) := V i+2*(P*S i)+2+D*S i+1
  have hn : PolynomialResourceBound input n :=
    PolynomialResourceBound.linear 1 (by intro i; unfold input n partIBinaryInputMeasure; omega)
  have hw : PolynomialResourceBound input w :=
    PolynomialResourceBound.linear 1 (by intro i; unfold input w partIBinaryInputMeasure; omega)
  have hS : PolynomialResourceBound input S :=
    PolynomialResourceBound.linear 1 (by intro i; unfold input S partIBinaryInputMeasure; omega)
  have hq : PolynomialResourceBound input q :=
    ((PolynomialResourceBound.constant input L₀).mul hS).of_le
      (fun i => (hPrecBits i.1 1 (fun _ => 0) (fun _ _ _ => GaussianRatFitsBits.zero)).1)
  have hA : PolynomialResourceBound input A := by unfold A; solve_polynomial_resource
  have hB : PolynomialResourceBound input B := by
    unfold B
    apply siteLookupTableBitBound_polynomial
    all_goals (try simp only [siteContactPrecision]); solve_polynomial_resource
  have hU : PolynomialResourceBound input U := by
    simp only [U,rationalReadoutCorrectionBits,rationalVandermondeBits]
    solve_polynomial_resource
  have hV : PolynomialResourceBound input V := by
    simp only [V,rationalPathPhysicalWidth,longitudinalBlockWidth,mediatorReadoutBlockWidth]
    solve_polynomial_resource
  have hW : PolynomialResourceBound input W := by unfold W; solve_polynomial_resource
  obtain ⟨j,k,hJ⟩ := hW
  refine ⟨j,k,?_⟩
  intro x width H hH R T
  let i := (x,width)
  let p' := sufficientDyadicBits 0 ((x.gap/64)/(xyzCoefficientCount (nPath x.length) : ℚ))
  have hBits := (h x width H hH).2
  have hV' : (partIRationalUnrounded p x.length_ge x.gap H).fitsBits (V i) := hBits
  have hPrec : p'≤P*S i := hP x
  have hBound : V i+2*p'+2≤T := by
    have ht : W i≤T := hJ i
    unfold W at ht
    omega
  have hOut : R.1=(partIRationalUnrounded p x.length_ge x.gap H).roundDown p' :=
    partIRationalUnrounded_round p x.length_ge x.gap H
  have hNorm := hD x
  obtain ⟨q',hEq,hq'⟩ := hNorm
  have hN : R.2=(2 : ℚ)^q' := (partIRationalCompute_normalizer x.length_ge x.gap H).trans hEq
  have hNT : q'+1≤T := by
    have ht : W i≤T := hJ i
    have hq'' : q'≤D*S i := hq'
    unfold W at ht
    omega
  refine ⟨?_,?_⟩
  · rw [hOut]
    exact ⟨ratFitsBits_mono hBound (roundDyadicRat_width hV'.1 p'),
      fun i a => ratFitsBits_mono hBound (roundDyadicRat_width (hV'.2.1 i a) p'),
      fun i a => ratFitsBits_mono hBound (roundDyadicRat_width (hV'.2.2 i a) p')⟩
  · rw [hN]
    exact ratFitsBits_mono hNT (ratFitsBits_two_pow _)

end QMA1D

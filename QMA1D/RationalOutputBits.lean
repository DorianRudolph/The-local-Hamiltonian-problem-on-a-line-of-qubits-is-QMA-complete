import QMA1D.RationalCompilerPrecisionBits
import QMA1D.RationalPartIHandoff

/-! Bounds on the written coefficient encodings and on the Part I handoff. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def RationalXYZChain.fitsBits {n : ℕ} (H : RationalXYZChain n) (w : ℕ) : Prop :=
  RatFitsBits w H.scalar ∧ (∀ e a, RatFitsBits w (H.exchange e a)) ∧ ∀ i a, RatFitsBits w (H.field i a)

theorem ratFitsBits_dyadicBound {p k : ℕ} {x : ℚ} (h : |x|≤2^k)
    (hx : ∃ z : ℤ, x=(z : ℚ)/2^p) : RatFitsBits (p+2*k+2) x := by
  have hB : 0<(2 : ℚ)^k := by positivity
  have hUnit : |x/(2 : ℚ)^k|≤1 := by
    rw [abs_div,abs_of_pos hB]
    exact div_le_one_of_le₀ h hB.le
  have hDyad : ∃ z : ℤ, x/(2 : ℚ)^k=(z : ℚ)/2^(p+k) := by
    obtain ⟨z,hz⟩ := hx
    exact ⟨z,by rw [hz,div_div,pow_add]⟩
  have he := ratFitsBits_mul (ratFitsBits_dyadicUnit hUnit hDyad) (ratFitsBits_two_pow k)
  rw [div_mul_cancel₀ _ hB.ne'] at he
  exact ratFitsBits_mono (by omega) he

private theorem rationalXYZRoundDown_bits {n : ℕ} (p k : ℕ) (H : RationalXYZChain n)
    (hS : |(H.roundDown p).scalar|≤2^k) (hJ : ∀ i a, |(H.roundDown p).exchange i a|≤2^k)
    (hF : ∀ i a, |(H.roundDown p).field i a|≤2^k) :
    (H.roundDown p).fitsBits (p+2*k+2) := by
  refine ⟨ratFitsBits_dyadicBound hS ⟨_,rfl⟩,fun i a => ratFitsBits_dyadicBound (hJ i a) ⟨_,rfl⟩,
    fun i a => ratFitsBits_dyadicBound (hF i a) ⟨_,rfl⟩⟩

theorem partIRationalThresholds_bits {n : ℕ} (H : RationalXYZChain n) {a b B : ℚ} {w u : ℕ}
    (hH : H.fitsBits w) (hB : RatFitsBits w B) (hB₀ : B≠0) (ha : RatFitsBits u a) (hb : RatFitsBits u b) :
    let T := partIRationalThresholds H B a b
    RatFitsBits (2*w+3*u+7) T.1 ∧ RatFitsBits (2*w+3*u+7) T.2 := by
  have hδ := ratFitsBits_div (ratFitsBits_sub hb ha) (by unfold RatFitsBits; decide : RatFitsBits 3 (4:ℚ)) (by decide)
  have h₁ := ratFitsBits_div (ratFitsBits_sub (ratFitsBits_add ha hδ) hH.1) hB hB₀
  have h₂ := ratFitsBits_div (ratFitsBits_sub (ratFitsBits_sub hb hδ) hH.1) hB hB₀
  exact ⟨ratFitsBits_mono (by omega) h₁,ratFitsBits_mono (by omega) h₂⟩

theorem partIRationalNormalize_bits {n : ℕ} (H : RationalXYZChain n) {B : ℚ} {w : ℕ}
    (hH : H.fitsBits w) (hB : RatFitsBits w B) (hB₀ : B≠0) : (partIRationalNormalize H B).fitsBits (2*w+1) := by
  have h := ratFitsBits_div (by unfold RatFitsBits; decide : RatFitsBits 1 (1:ℚ)) hB hB₀
  have h₀ : RatFitsBits (2*w+1) (0 : ℚ) := ratFitsBits_mono (by omega) (by unfold RatFitsBits; decide : RatFitsBits 1 0)
  refine ⟨by simpa only [partIRationalNormalize,RationalXYZChain.scale,RationalXYZChain.scalarless,mul_zero] using h₀,
    fun i a => ?_,fun i a => ?_⟩
  · exact ratFitsBits_mono (by omega) (ratFitsBits_mul h (hH.2.1 i a))
  · exact ratFitsBits_mono (by omega) (ratFitsBits_mul h (hH.2.2 i a))

/-- The returned Part I coefficients, shift, and normalizer all have logarithmic width in the
chain length and linear width in the binary gap encoding. -/
theorem partIRationalCompute_encoding :
    ∃ (p : PartIRationalParameters) (K : ℕ), p.positiveScales ∧ ∀ (I : HNNInput) {δ : ℚ}, (δ : ℝ)=I.δ →
      ∀ H : Fin (I.n-1) → Matrix (Fin 64) (Fin 64) GaussianRat, (∀ e, (H e).map gaussianRatComplex=I.bond e) →
        let O := partIRationalCompute p I.hn δ H
        let w := K*(rationalInputBits I.n δ+1)
        O.1.fitsBits w ∧ RatFitsBits w O.2 ∧ 1≤O.2 ∧
          |Emin O.1.interpret.toMatrix-Emin I.totalHamiltonian|<I.δ/4 := by
  obtain ⟨p,hp,h⟩ := partIRationalCompute_spec
  obtain ⟨B,hB⟩ := partIRationalNormalizer_bits p hp
  obtain ⟨P,hP⟩ := partIRationalOutputBits_linear
  refine ⟨p,P+2*B+2,hp,?_⟩
  intro I δ hδ H hH O w
  have hδ₀ : 0<δ := Rat.cast_pos.mp (by rw [hδ]; exact I.hδ_pos)
  have hδ₁ : δ≤1 := (Rat.cast_le (K := ℝ)).mp (by rw [hδ,Rat.cast_one]; exact I.hδ_le)
  let sz : PartIRationalSize := ⟨I.n,I.hn,δ,hδ₀,hδ₁⟩
  let q := sufficientDyadicBits 0 (δ/64/(xyzCoefficientCount (nPath I.n) : ℚ))
  obtain ⟨d,hD,hd⟩ := hB sz
  have hN : O.2=(2 : ℚ)^d := (partIRationalCompute_normalizer (p := p) I.hn δ H).trans hD
  obtain ⟨hNorm,hE,hScalar,hEx,hF⟩ := h I hδ H hH
  change |(O.1.scalar : ℝ)|≤(O.2 : ℝ) at hScalar
  change ∀ i a, |(O.1.exchange i a : ℝ)|≤(O.2 : ℝ) at hEx
  change ∀ i a, |(O.1.field i a : ℝ)|≤(O.2 : ℝ) at hF
  have hMagnitude {r : ℚ} (h : |(r : ℝ)|≤(O.2 : ℝ)) : |r|≤2^d := by
    rw [hN] at h
    exact_mod_cast h
  have hQ : q≤P*(rationalInputBits I.n δ+1) := hP sz
  have hBW : q+2*d+2≤w := by
    change d≤B*(rationalInputBits I.n δ+1) at hd
    dsimp only [w]
    simp only [Nat.add_mul,Nat.mul_assoc]
    omega
  have hFit : O.1.fitsBits (q+2*d+2) := by
    apply rationalXYZRoundDown_bits q d
    · exact hMagnitude hScalar
    · exact fun i a => hMagnitude (hEx i a)
    · exact fun i a => hMagnitude (hF i a)
  refine ⟨⟨ratFitsBits_mono hBW hFit.1,fun i a => ratFitsBits_mono hBW (hFit.2.1 i a),
    fun i a => ratFitsBits_mono hBW (hFit.2.2 i a)⟩,?_,hNorm,hE⟩
  rw [hN]
  exact ratFitsBits_mono (by omega) (ratFitsBits_two_pow d)

end QMA1D

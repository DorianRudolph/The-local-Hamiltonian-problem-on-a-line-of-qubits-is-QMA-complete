import QMA1D.RationalCoreAxisBits
import QMA1D.RationalLongitudinalCompiler
import QMA1D.RationalPartIIIntermediateBits

/-! The longitudinal specialization uses polynomial-width control and scalar arithmetic. -/

namespace QMA1D

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem width_sum_fin {n w : ℕ} (f : Fin n → ℚ) (h : ∀ i, RatFitsBits w (f i)) :
    RatFitsBits (n*(w+1)+1) (∑ i, f i) := by
  simpa only [Finset.card_univ,Fintype.card_fin,Nat.add_comm 1] using
    ratFitsBits_finset_sum Finset.univ f w (fun i _ => h i)

theorem referenceRationalProgram_addLongitudinal_bits {m p v w l : ℕ}
    (Q : ReferenceRationalProgram m) (u : Fin (m+1) → ℚ)
    (hD : ∀ q a, RatFitsBits v (Q.drive q a)) (hC : ∀ q a, RatFitsBits v (Q.controls q a))
    (hS : RatFitsBits v Q.shift) (hu : ∀ i, RatFitsBits w (u i))
    (hL : RatFitsBits l (referenceLongitudinalStrengthRat p))
    (hT : RatFitsBits l (referenceLongitudinalShiftRat p)) :
    let R := referenceRationalProgram_addLongitudinal p Q u
    let W := v+(m+1)*(w+l+1)+2
    (∀ q a, RatFitsBits W (R.drive q a)) ∧ (∀ q a, RatFitsBits W (R.controls q a)) ∧
      RatFitsBits W R.shift := by
  intro R W
  have hlw : 1≤w+l := by have := ratFitsBits_pos hL; omega
  have hZero : RatFitsBits (w+l) 0 := ratFitsBits_mono hlw (by unfold RatFitsBits; decide : RatFitsBits 1 0)
  have hMul (i : Fin (m+1)) : RatFitsBits (w+l) (referenceLongitudinalStrengthRat p*u i) := by
    rw [Nat.add_comm]
    exact ratFitsBits_mul hL (hu i)
  have hMulS (i : Fin (m+1)) : RatFitsBits (w+l) (referenceLongitudinalShiftRat p*u i) := by
    rw [Nat.add_comm]
    exact ratFitsBits_mul hT (hu i)
  refine ⟨fun q a => ratFitsBits_mono (by dsimp only [W]; omega) (hD q a),?_,?_⟩
  · intro q a
    have hSum := width_sum_fin (w := w+l)
      (fun i => if q=referenceLongitudinalSite i ∧ a=.Z then referenceLongitudinalStrengthRat p*u i else 0)
      (fun i => by split_ifs; exacts [hMul i,hZero])
    have he := ratFitsBits_add (hC q a) hSum
    exact ratFitsBits_mono (by change v+((m+1)*(w+l+1)+1)+1≤v+(m+1)*(w+l+1)+2; omega) he
  · have he := ratFitsBits_add hS (width_sum_fin _ hMulS)
    exact ratFitsBits_mono (by change v+((m+1)*(w+l+1)+1)+1≤v+(m+1)*(w+l+1)+2; omega) he

theorem partIIComputedLongitudinalCoefficients_bits (c₀ : ℚ) :
    ∃ A c d a b e f g h s j cL dL k : ℕ, ∀ {m : ℕ} (δ : ℚ) (C p₀ w : ℕ)
    (J : Fin m → Fin 9 → ℚ) (K : Fin (m+1) → Matrix (Fin 2) (Fin 2) GaussianRat)
    (u : Fin (m+1) → ℚ) (_hK : ∀ i a b, GaussianRatFitsBits w (K i a b))
    (_hu : ∀ i, RatFitsBits w (u i)),
    let p := partIIComputationBits c₀ δ m C p₀
    let E := A*(rationalInputBits m δ+1)
    let V := referenceFieldProgramBitBound c d a b e f g h s j m p w
    let L := 7*referenceCoreAxisWidth cL dL p+3*p+k+6
    let W := V+(m+1)*(w+L+1)+2
    let R := partIIComputedLongitudinalCoefficients c₀ δ C p₀ J K u
    (∀ q a, RatFitsBits (3*E+2*W+5) (R.1 q a)) ∧
      RatFitsBits (2*E+W+2*(rationalInputBits m δ+1)+2*p+13) R.2 := by
  obtain ⟨A,hA⟩ := partIIProgramScale_bits c₀
  obtain ⟨c,d,a,b,e,f,g,h,s,j,hProg⟩ := referenceRationalProgram_bits
  obtain ⟨cL,dL,k,hLong⟩ := referenceLongitudinalStrengthShift_bits
  refine ⟨A,c,d,a,b,e,f,g,h,s,j,cL,dL,k,?_⟩
  intro m δ C p₀ w J K u hK hu p E V L W R
  let ε := partIIProgramScale c₀ δ m
  let P := referenceRationalProgram p J K
  let Q := referenceRationalProgram_addLongitudinal p P u
  have hε : RatFitsBits E ε := hA m δ
  obtain ⟨hD,hC,hS⟩ := hProg p w J K hK
  obtain ⟨hG,hT⟩ := hLong p
  have hL : RatFitsBits L (referenceLongitudinalStrengthRat p) := ratFitsBits_mono (by dsimp only [L]; omega) hG
  obtain ⟨hQD,hQC,hQS⟩ := referenceRationalProgram_addLongitudinal_bits P u hD hC hS hu hL hT
  have hN := rationalInputBits_nat (n := m) (k := m) le_rfl δ
  have hUnit := referenceUnitShiftRat_bits m p _ hN
  refine ⟨fun q a => referenceOutputFieldsRat_bits ε Q.drive Q.controls hε hQD hQC q a,?_⟩
  have hs := ratFitsBits_sub (ratFitsBits_mul (ratFitsBits_pow hε 2) hQS) hUnit
  exact ratFitsBits_mono (by omega) hs

end QMA1D

import QMA1D.RationalRotatedBackgroundBits
import QMA1D.RationalLongitudinalBits
import QMA1D.RationalLongitudinalReduction

/-! Polynomial-width input representations for the calibrated Part II compiler. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000

theorem partIILongitudinalBackgroundBits_linear (C prot : ℕ) : ∃ K : ℕ, ∀ (m : ℕ) (δ : ℚ),
    sufficientDyadicBits prot (partIILongitudinalBackgroundTol δ m C)≤K*(rationalInputBits m δ+1) := by
  let size (x : ℕ × ℚ) := rationalInputBits x.1 x.2
  have hm : LinearRatBits size (fun x => (x.1 : ℚ)) := .of_fits fun x => rationalInputBits_nat le_rfl x.2
  have hN : LinearRatBits size (fun x => (x.1+1 : ℚ)) := hm.add (.constant 1)
  have hδ : LinearRatBits size Prod.snd := .of_fits fun x => rationalInputBits_gap _ _
  have h : LinearRatBits size (fun x => partIILongitudinalBackgroundTol x.2 x.1 C) :=
    hδ.divTotal (((LinearRatBits.constant 7680).mul hN).mul (.constant ((C : ℚ)+1)))
  obtain ⟨K,hK⟩ := h.guardBits prot
  exact ⟨K,fun m δ => hK (m,δ)⟩

theorem referenceLongitudinalInputs_bits : ∃ c d : ℕ, ∀ {m w : ℕ}
    (Hbg : RationalXYZChain (m+1)) (_h : Hbg.fitsBits w)
    (b : Bool) (Crot prot : ℕ) (δ : ℚ),
    let p := sufficientDyadicBits prot (partIILongitudinalBackgroundTol δ m Crot)
    let axis := referenceCoreAxisWidth c d p
    let s := 7*axis+3*p+7
    let v := Crot.log2+1+(p+1)+3+(9*s+3*p+8)
    let R := referenceCoreZRotationContractRat b Crot p
    (∀ i a b, GaussianRatFitsBits (20*v+48*w+137) (referenceRotatedLocalTermsRat Hbg R i a b)) ∧
      (∀ e r, RatFitsBits (3*w+960*v+2110) (referenceRotatedInteractionsRat Hbg R e r)) := by
  obtain ⟨c,d,hC⟩ := referenceCoreZRotationContractRat_bits
  refine ⟨c,d,?_⟩
  intro m w H h b Crot prot δ p axis s v R
  have hR (i j : Fin 2) : GaussianRatFitsBits v (R i j) := hC b Crot p i j
  exact ⟨fun i a b => referenceRotatedLocalTermsRat_bits H h R hR i a b,
    fun e r => referenceRotatedInteractionsRat_bits H h R hR e r⟩

end QMA1D

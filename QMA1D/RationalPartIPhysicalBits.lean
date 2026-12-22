import QMA1D.RationalPartITableBits
import QMA1D.RationalPathParentSiteBits
import QMA1D.RationalPathReadoutBits
import QMA1D.RationalPathSquareBits

/-! Width bounds through the assembly of the complete unrounded Part I output. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000

def rationalPathPhysicalWidth (a b c d e n w v : ℕ) : ℕ :=
  let z := c+2*w+1
  let parent := 1+(4*n)*(a+1)+w
  let square := (1+(n-1)*(2*longitudinalBlockWidth 63 z+longitudinalBlockWidth medD z+3*(w+d)+27))+(8191*w+2)
  let site := 1+(2*n)*(b+130*w+3)
  let readout := 1+(n-1)*(mediatorReadoutBlockWidth e w v+1)
  parent+square+site+readout+3

theorem rationalPathXYZ_bits (β : ℚ) : ∃ a b c d e : ℕ, ∀ {n w v : ℕ} (hn : 1≤n) (Δ : ℕ) (t s τ : ℚ)
    (u : Fin (n-1) → Fin medD → ℚ),
    RatFitsBits w (Δ : ℚ) → RatFitsBits w t → RatFitsBits w s → RatFitsBits w τ → (∀ e i, RatFitsBits v (u e i)) →
    (rationalPathXYZ hn Δ t s τ β u).fitsBits (rationalPathPhysicalWidth a b c d e n w v) := by
  obtain ⟨a,hA⟩ := rationalPathParentXYZ_bits
  obtain ⟨b,hB⟩ := rationalPathSitePenalty_bits
  obtain ⟨c,d,hC⟩ := rationalPathMediatorSquares_bits β
  obtain ⟨e,hE⟩ := rationalPathMediatorReadout_bits
  refine ⟨a,b,c,d,e,?_⟩
  intro n w v hn Δ t s τ u hΔ ht hs hτ hu
  have h₁ : RatFitsBits 1 (1:ℚ) := by unfold RatFitsBits; decide
  have hp := RationalXYZChain.fitsBits_scale (hA hn) hΔ
  have hsq := RationalXYZChain.fitsBits_scale (hC hn τ hτ) (ratFitsBits_div_total h₁ (ratFitsBits_pow hτ 8191))
  have hsi := hB hn t s ht hs
  have hr := hE hn τ u hτ hu
  have h := RationalXYZChain.fitsBits_add hp (RationalXYZChain.fitsBits_add hsq (RationalXYZChain.fitsBits_add hsi hr))
  exact RationalXYZChain.fitsBits_mono h (by unfold rationalPathPhysicalWidth; dsimp only; omega)

def partIRationalUnrounded {n : ℕ} (p : PartIRationalParameters) (hn : 2≤n) (δ : ℚ)
    (H : Fin (n-1) → Matrix (Fin 64) (Fin 64) GaussianRat) : RationalXYZChain (nPath n) :=
  let η := δ/64
  let t := (rationalPathSiteScales n p.siteDrive η).1
  let s := (rationalPathSiteScales n p.siteDrive η).2
  let prec := rationalPathSiteBits n η t s p.sitePrecision
  let Q := rationalPathSiteTables H t s p.siteGram p.siteStride p.siteExtra p.contactExtra prec
  let τ := rationalPathMediatorDrive n p.mediatorDrive η t s p.tableBound p.siteNorm
  let u := rationalPathMediatorSolution p.mediatorAxis τ Q
  let M := rationalPathPerturbationBudget n t s τ p.tableBound p.siteNorm p.mediatorReadNorm p.mediatorSquareNorm
  let Δ := rationalParentPenalty p.parentGap M η
  rationalPathXYZ (show 1≤n by omega) Δ t s τ p.mediatorAxis u

theorem partIRationalUnrounded_round {n : ℕ} (p : PartIRationalParameters) (hn : 2≤n) (δ : ℚ)
    (H : Fin (n-1) → Matrix (Fin 64) (Fin 64) GaussianRat) :
    (partIRationalCompute p hn δ H).1=(partIRationalUnrounded p hn δ H).roundDown
      (sufficientDyadicBits 0 ((δ/64)/(xyzCoefficientCount (nPath n) : ℚ))) := rfl

theorem partIRationalUnrounded_bits (p : PartIRationalParameters) (hp : p.positiveScales) :
    ∃ C K c d M s a b e f g : ℕ, ∀ (x : PartIRationalSize) (w : ℕ)
      (H : Fin (x.length-1) → Matrix (Fin 64) (Fin 64) GaussianRat) (_hH : ∀ i j k, GaussianRatFitsBits w (H i j k)),
      let S := rationalInputBits x.length x.gap+1
      let n := x.length
      let η := x.gap/64
      let t := (rationalPathSiteScales n p.siteDrive η).1
      let r := (rationalPathSiteScales n p.siteDrive η).2
      let prec := rationalPathSiteBits n η t r p.sitePrecision
      let W := C*S+w
      let V := siteLookupTableBitBound c d W (prec+p.siteExtra) (siteContactPrecision (prec+p.siteExtra) p.contactExtra)
        (p.siteStride*prec)
      let U := rationalReadoutCorrectionBits medD (M*(W+V+1))
      prec≤K*S ∧ (partIRationalUnrounded p x.length_ge x.gap H).fitsBits (rationalPathPhysicalWidth a b e f g n (s*S) U) := by
  obtain ⟨C,K,c,d,M,hTables⟩ := partIRationalTables_bits p hp
  obtain ⟨s,hScales⟩ := partIRationalScales_bits p hp
  obtain ⟨a,b,e,f,g,hPhysical⟩ := rationalPathXYZ_bits p.mediatorAxis
  refine ⟨C,K,c,d,M,s,a,b,e,f,g,?_⟩
  intro x w H hH S n η t r prec W V U
  obtain ⟨hp,_,hU⟩ := hTables x w H hH
  obtain ⟨ht,hr,hτ,_,hΔ⟩ := hScales x
  exact ⟨hp,hPhysical (by have := x.length_ge; omega) _ t r _ _ hΔ ht hr hτ hU⟩

end QMA1D

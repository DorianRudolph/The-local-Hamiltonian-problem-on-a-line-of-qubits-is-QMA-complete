import QMA1D.RationalPartIIntermediateBits
import QMA1D.SiteLookupBits
import QMA1D.MediatorTableBits

/-! Uniform rational widths of the two occupation tables used by the Part I compiler. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem rationalPathBondTarget_bits {n w : ℕ} (H : Fin (n-1) → Matrix (Fin 64) (Fin 64) GaussianRat)
    (hH : ∀ e i j, GaussianRatFitsBits w (H e i j)) (e : Fin (n-1)) (i j : Fin 8 × Fin 8) :
    GaussianRatFitsBits w (rationalPathBondTarget H e i j) := by
  unfold rationalPathBondTarget
  split <;> exact hH e _ _

theorem partIRationalTables_bits (p : PartIRationalParameters) (hp : p.positiveScales) :
    ∃ C K c d M : ℕ, ∀ (x : PartIRationalSize) (w : ℕ)
      (H : Fin (x.length-1) → Matrix (Fin 64) (Fin 64) GaussianRat) (_hH : ∀ e i j, GaussianRatFitsBits w (H e i j)),
      let S := rationalInputBits x.length x.gap+1
      let η := x.gap/64
      let t := (rationalPathSiteScales x.length p.siteDrive η).1
      let s := (rationalPathSiteScales x.length p.siteDrive η).2
      let W := C*S+w
      let prec := rationalPathSiteBits x.length η t s p.sitePrecision
      let τ := rationalPathMediatorDrive x.length p.mediatorDrive η t s p.tableBound p.siteNorm
      let Q := rationalPathSiteTables H t s p.siteGram p.siteStride p.siteExtra p.contactExtra prec
      let V := siteLookupTableBitBound c d W (prec+p.siteExtra) (siteContactPrecision (prec+p.siteExtra) p.contactExtra)
        (p.siteStride*prec)
      prec≤K*S ∧ (∀ e j, RatFitsBits V (Q e j)) ∧
        (∀ e j, RatFitsBits (rationalReadoutCorrectionBits medD (M*(W+V+1)))
          (rationalPathMediatorSolution p.mediatorAxis τ Q e j)) := by
  obtain ⟨C,hC⟩ := partIRationalScales_bits p hp
  let size (x : PartIRationalSize) := rationalInputBits x.length x.gap
  let η (x : PartIRationalSize) := x.gap/64
  let t (x : PartIRationalSize) := (rationalPathSiteScales x.length p.siteDrive (η x)).1
  let s (x : PartIRationalSize) := (rationalPathSiteScales x.length p.siteDrive (η x)).2
  have hEta : LinearRatBits size η := (.of_fits (fun x => rationalInputBits_gap x.length x.gap) : LinearRatBits size PartIRationalSize.gap).divTotal (.constant 64)
  have hT : LinearRatBits size t := ⟨C,fun x => (hC x).1⟩
  have hS : LinearRatBits size s := ⟨C,fun x => (hC x).2.1⟩
  have hN : LinearRatBits size (fun x => (x.length : ℚ)) := .of_fits fun x => rationalInputBits_nat le_rfl x.gap
  obtain ⟨K,hK⟩ := (hEta.mul ((hT.pow 126).mul (hS.pow 126)) |>.divTotal
    ((LinearRatBits.constant p.sitePrecision).mul hN)).guardBits 0
  obtain ⟨c,d,hLookup⟩ := siteRationalBondTable_bits
  obtain ⟨M,hMed⟩ := mediatorTableRat_bits p.mediatorAxis
  obtain ⟨g,hg⟩ := finiteRatEntryBits (fun _ : Unit => p.siteGram)
  refine ⟨C+g,K,c,d,M,?_⟩
  intro x w H hH S ηx tx sx W prec τ Q V
  obtain ⟨ht,hs,hτ,_,_⟩ := hC x
  have hCw : C*S≤W := by dsimp only [W]; rw [add_mul]; omega
  have hGw : g≤W := by
    have hG := Nat.le_mul_of_pos_right g (show 0<S by dsimp only [S]; omega)
    dsimp only [W]
    rw [add_mul]
    omega
  have hw : w≤W := by dsimp only [W]; omega
  have hV (e : Fin (x.length-1)) (j : Fin 64 × Fin 64) : RatFitsBits V (Q e j) := by
    have hH' i j := (rationalPathBondTarget_bits H hH e i j).mono hw
    exact hLookup (pathOddPort e) (pathEvenPort e) tx sx p.siteGram W (prec+p.siteExtra)
      (siteContactPrecision (prec+p.siteExtra) p.contactExtra) (p.siteStride*prec) _
      (ratFitsBits_mono hCw ht) (ratFitsBits_mono hCw hs) (ratFitsBits_mono hGw (hg ())) hH' j
  refine ⟨hK x,hV,?_⟩
  intro e j
  have hT (i : Fin medD) : RatFitsBits (W+V) (rationalPathMediatorTarget Q e i) :=
    ratFitsBits_mono (Nat.le_add_left _ _) (hV e _)
  exact hMed (rationalPathMediatorTarget Q e) (W+V) (ratFitsBits_mono (hCw.trans (Nat.le_add_right W V)) hτ) hT j

end QMA1D

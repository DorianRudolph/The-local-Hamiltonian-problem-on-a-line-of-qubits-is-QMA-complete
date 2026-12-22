import QMA1D.BinaryPartISetup
import QMA1D.BinaryPartITables
import QMA1D.BinaryPartIPhysical
import QMA1D.RationalPartIPhysicalBits

/-! End-to-end charged computation of the Part I dyadic chain and normalizer. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def binaryPartICompute {n : ℕ} (p : PartIRationalParameters) (hn : 2≤n) (g : BinaryRational)
    (H : Fin (n-1) → Matrix (Fin 64) (Fin 64) BinaryGaussianRat) : (BinaryXYZChain (nPath n) × BinaryRational) × ℕ :=
  let S := binaryPartISetup p n g
  let Q := binaryPathSiteTables H S.1.oddDrive S.1.evenDrive (binaryEncodeRational p.siteGram)
    p.siteStride p.siteExtra p.contactExtra S.1.sitePrecision
  let U := binaryPathMediatorTables p.mediatorAxis S.1.mediatorDrive Q.1
  let R := binaryPathPhysical (show 1≤n by omega) S.1.outputPrecision S.1.parentPenalty S.1.oddDrive S.1.evenDrive S.1.mediatorDrive p.mediatorAxis U.1
  ((R.1,S.1.normalizer),S.2+Q.2+U.2+R.2+1)

def binaryPartIComputeBudget (p : PartIRationalParameters) (n b w a₁ a₂ c₁ c₂ c₃ prec qBits uBits rBits : ℕ) : ℕ :=
  binaryPartISetupBudget n b+
    ((n-1)*binarySiteBondTableBudget a₁ a₂ w (prec+p.siteExtra) (siteContactPrecision (prec+p.siteExtra) p.contactExtra) (p.siteStride*prec)+
      (n-1)*(4096+n)+1)+
    ((n-1)*binaryMediatorTableBudget c₁ c₂ c₃ (w+qBits)+(n-1)*(medD+n)+1)+
    xyzCoefficientCount (nPath n)*(XYZCoefficientExpressions.roundEntryBudget rBits (w+qBits+uBits) (binaryPathPhysicalExpressionSize n)+1)+1

attribute [local irreducible] binaryPartISetup binaryPathSiteTables binaryPathMediatorTables binaryPathPhysical
  rationalPathSiteTables rationalPathMediatorSolution rationalPathXYZ

theorem binaryPartICompute_spec (p : PartIRationalParameters) (hp : p.positiveScales) :
    ∃ B C F K a₁ a₂ c₁ c₂ c₃ A D M : ℕ, ∀ (x : PartIRationalSize) (w : ℕ) (g : BinaryRational)
      (H : Fin (x.length-1) → Matrix (Fin 64) (Fin 64) BinaryGaussianRat),
    g.Canonical → g.value=x.gap → (∀ e i j, (H e i j).fits w) →
    let b := B*(rationalInputBits x.length x.gap+1)
    let v := C*(rationalInputBits x.length x.gap+1)+w
    let η := x.gap/64
    let S := rationalPathSiteScales x.length p.siteDrive η
    let prec := rationalPathSiteBits x.length η S.1 S.2 p.sitePrecision
    let qBits := siteLookupTableBitBound A D (F*(rationalInputBits x.length x.gap+1)+w)
      (prec+p.siteExtra) (siteContactPrecision (prec+p.siteExtra) p.contactExtra) (p.siteStride*prec)
    let uBits := rationalReadoutCorrectionBits medD (M*(F*(rationalInputBits x.length x.gap+1)+w+qBits+1))
    let rBits := sufficientDyadicBits 0 (η/(xyzCoefficientCount (nPath x.length) : ℚ))
    let R := binaryPartICompute p x.length_ge g H
    (R.1.1.value,R.1.2.value)=partIRationalCompute p x.length_ge x.gap (fun e => (H e).map BinaryGaussianRat.value) ∧
      R.1.2.Canonical ∧ (R.1.1.scalar.Canonical ∧ (∀ e a, (R.1.1.exchange e a).Canonical) ∧ ∀ i a, (R.1.1.field i a).Canonical) ∧
      prec≤K*(rationalInputBits x.length x.gap+1) ∧ rBits≤4*(b+1) ∧
      R.2≤binaryPartIComputeBudget p x.length b v a₁ a₂ c₁ c₂ c₃ prec qBits uBits rBits := by
  obtain ⟨B,hSetup⟩ := binaryPartISetup_spec p hp
  obtain ⟨a₁,a₂,hQ⟩ := binaryPathSiteTables_spec
  obtain ⟨c₁,c₂,c₃,hU⟩ := binaryPathMediatorTables_spec p.mediatorAxis
  obtain ⟨F,K,A,D,M,hTables⟩ := partIRationalTables_bits p hp
  obtain ⟨C₀,hR⟩ := binaryPathPhysical_spec p.mediatorAxis
  obtain ⟨C₁,hGram⟩ := finiteRatEntryBits (fun _ : Unit => p.siteGram)
  let C := B+C₀+C₁
  refine ⟨B,C,F,K,a₁,a₂,c₁,c₂,c₃,A,D,M,?_⟩
  intro x w g H hg hge hH b v η S prec qBits uBits rBits Out
  let n := x.length
  let I := rationalInputBits n x.gap+1
  let E := binaryPartISetup p n g
  let Q := binaryPathSiteTables H E.1.oddDrive E.1.evenDrive (binaryEncodeRational p.siteGram)
    p.siteStride p.siteExtra p.contactExtra E.1.sitePrecision
  let U := binaryPathMediatorTables p.mediatorAxis E.1.mediatorDrive Q.1
  let R := binaryPathPhysical (show 1≤n by have := x.length_ge; omega) E.1.outputPrecision E.1.parentPenalty E.1.oddDrive E.1.evenDrive E.1.mediatorDrive p.mediatorAxis U.1
  let H₀ (e : Fin (n-1)) := (H e).map BinaryGaussianRat.value
  let τ := rationalPathMediatorDrive n p.mediatorDrive η S.1 S.2 p.tableBound p.siteNorm
  let Q₀ := rationalPathSiteTables H₀ S.1 S.2 p.siteGram p.siteStride p.siteExtra p.contactExtra prec
  let U₀ := rationalPathMediatorSolution p.mediatorAxis τ Q₀
  obtain ⟨ht,hs,hτ,hΔ,hB,hPrec,_,hGrid,hGridBound,hEC⟩ := hSetup x g hg hge
  have hIv : 0<I := by dsimp only [I]; omega
  have hb : b≤v := (Nat.mul_le_mul_right I (by dsimp only [C]; omega : B≤C)).trans (Nat.le_add_right ..)
  have hw : w≤v := Nat.le_add_left ..
  have hc : C₀≤v := ((Nat.le_mul_of_pos_right _ hIv).trans (Nat.mul_le_mul_right _ (by dsimp only [C]; omega : C₀≤C))).trans (Nat.le_add_right ..)
  have hgW : C₁≤v := ((Nat.le_mul_of_pos_right _ hIv).trans (Nat.mul_le_mul_right _ (by dsimp only [C]; omega : C₁≤C))).trans (Nat.le_add_right ..)
  have hGram' : (binaryEncodeRational p.siteGram).Canonical ∧ RatFitsBits v (binaryEncodeRational p.siteGram).value :=
    ⟨binaryEncodeRational_canonical _,by rw [binaryEncodeRational_exact]; exact ratFitsBits_mono hgW (hGram ())⟩
  obtain ⟨hQe,hQC⟩ := hQ H E.1.oddDrive E.1.evenDrive (binaryEncodeRational p.siteGram) p.siteStride p.siteExtra p.contactExtra E.1.sitePrecision
    ⟨ht.1,ratFitsBits_mono hb ht.2.1⟩ ⟨hs.1,ratFitsBits_mono hb hs.2.1⟩ hGram'
    (fun e i j => BinaryGaussianRat.fits_mono (hH e i j) hw)
  have hQexact : (fun e j => (Q.1 e j).value)=Q₀ := by
    funext e j
    have he := (hQe e j).2
    change (Q.1 e j).value=rationalPathSiteTables H₀ E.1.oddDrive.value E.1.evenDrive.value
      (binaryEncodeRational p.siteGram).value p.siteStride p.siteExtra p.contactExtra E.1.sitePrecision e j at he
    rw [show E.1.oddDrive.value=S.1 from ht.2.2,show E.1.evenDrive.value=S.2 from hs.2.2,binaryEncodeRational_exact,
      show E.1.sitePrecision=prec from hPrec] at he
    exact he
  obtain ⟨hPrecBound,hQB,hUB⟩ := hTables x w H₀ (fun e i j => BinaryGaussianRat.value_fits (hH e i j))
  have hQf (e : Fin (n-1)) (j : Fin 64 × Fin 64) : (Q.1 e j).Canonical ∧ RatFitsBits (v+qBits) (Q.1 e j).value := by
    refine ⟨(hQe e j).1,?_⟩
    rw [congrFun (congrFun hQexact e) j]
    exact ratFitsBits_mono (Nat.le_add_left ..) (hQB e j)
  obtain ⟨hUe,hUC⟩ := hU E.1.mediatorDrive Q.1 ⟨hτ.1,ratFitsBits_mono (hb.trans (Nat.le_add_right ..)) hτ.2.1⟩ hQf
  have hUexact : (fun e j => (U.1 e j).value)=U₀ := by
    funext e j
    have he := (hUe e j).2
    change (U.1 e j).value=rationalPathMediatorSolution p.mediatorAxis E.1.mediatorDrive.value (fun e j => (Q.1 e j).value) e j at he
    rw [show E.1.mediatorDrive.value=τ from hτ.2.2,hQexact] at he
    exact he
  have hUf (e : Fin (n-1)) (j : Fin medD) : (U.1 e j).Canonical ∧ RatFitsBits (v+qBits+uBits) (U.1 e j).value := by
    refine ⟨(hUe e j).1,?_⟩
    rw [congrFun (congrFun hUexact e) j]
    exact ratFitsBits_mono (Nat.le_add_left ..) (hUB e j)
  have hV : b≤v+qBits+uBits := hb.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  obtain ⟨hRe,hRc,hRC⟩ := hR (show 1≤n by have := x.length_ge; omega) E.1.outputPrecision _ E.1.parentPenalty E.1.oddDrive E.1.evenDrive E.1.mediatorDrive U.1
    (hc.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))) hΔ.2.2 ⟨hΔ.1,ratFitsBits_mono hV hΔ.2.1⟩
    ⟨ht.1,ratFitsBits_mono hV ht.2.1⟩ ⟨hs.1,ratFitsBits_mono hV hs.2.1⟩ ⟨hτ.1,ratFitsBits_mono hV hτ.2.1⟩ hUf
  have hrSize : rBits≤4*(b+1) := by
    rw [← show E.1.outputPrecision=rBits from hGrid]
    exact hGridBound
  refine ⟨?_,hB.1,hRc,hPrecBound,hrSize,?_⟩
  · change (R.1.value,E.1.normalizer.value)=_
    apply Prod.ext
    · change R.1.value=(partIRationalCompute p x.length_ge x.gap H₀).1
      rw [show R.1.value=_ from hRe,hUexact,show E.1.oddDrive.value=S.1 from ht.2.2,
        show E.1.evenDrive.value=S.2 from hs.2.2,show E.1.mediatorDrive.value=τ from hτ.2.2,
        show E.1.outputPrecision=rBits from hGrid,partIRationalUnrounded_round,partIRationalUnrounded]
    · change E.1.normalizer.value=(partIRationalCompute p x.length_ge x.gap H₀).2
      rw [partIRationalCompute_normalizer,hB.2.2]
  · change E.2≤binaryPartISetupBudget n b at hEC
    change Q.2≤_ at hQC
    change U.2≤_ at hUC
    change R.2≤_ at hRC
    rw [show E.1.sitePrecision=prec from hPrec] at hQC
    rw [show E.1.outputPrecision=rBits from hGrid] at hRC
    change E.2+Q.2+U.2+R.2+1≤_
    unfold binaryPartIComputeBudget
    dsimp only [n] at hEC hRC
    omega

end QMA1D

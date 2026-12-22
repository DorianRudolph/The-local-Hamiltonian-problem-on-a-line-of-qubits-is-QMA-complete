import QMA1D.BinaryLongitudinalPreparation
import QMA1D.BinaryLongitudinalPolynomial

/-! Compile the longitudinal fixed-exchange chain from its binary background and strengths. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 400000
set_option maxRecDepth 8192

attribute [local irreducible] binaryLongitudinalPreparation binaryPartIILongitudinalCompute

def binaryPartIICompileXYZLongitudinal {m : ℕ} (b : Bool) (Crot prot C p₀ : ℕ)
    (c g : BinaryRational) (H : BinaryXYZChain (m+1)) (u : Fin (m+1) → BinaryRational) :
    (BinaryXYZChain (referenceChainLength m) × BinaryRational) × ℕ :=
  let R := binaryLongitudinalPreparation (m := m) b Crot prot g H
  let S := binaryPartIILongitudinalCompute (m := m) C p₀ c R.1.2.2 R.1.1 R.1.2.1 u
  (S.1,R.2+S.2+1)

def binaryPartIICompileXYZLongitudinalBudget (a b c d e A D m Crot prot C p₀ p w : ℕ) : ℕ :=
  let W := w+binaryLongitudinalPreparationWidth c d m Crot p w
  binaryLongitudinalPreparationBudget a b c d e m Crot prot p w+A*(m+W+C+p₀+1)^D+1

attribute [local irreducible] partIIComputedLongitudinalCoefficients referenceCoreZRotationContractRat roundNearestDyadicRat

theorem binaryPartIICompileXYZLongitudinal_spec :
    ∃ a b c d e A D : ℕ, ∀ {m : ℕ} (positiveZ : Bool) (Crot prot C p₀ w : ℕ)
    (k g : BinaryRational) (H : BinaryXYZChain (m+1)) (u : Fin (m+1) → BinaryRational),
    (k.Canonical ∧ RatFitsBits w k.value) → (g.Canonical ∧ RatFitsBits w g.value) →
    H.coefficientsFit w → (∀ i, (u i).Canonical ∧ RatFitsBits w (u i).value) →
    let R := binaryPartIICompileXYZLongitudinal (m := m) positiveZ Crot prot C p₀ k g H u
    let Q := partIICompileXYZLongitudinal (m := m) positiveZ Crot prot k.value g.value C p₀ H.value (fun i => (u i).value)
    let p := sufficientDyadicBits prot (partIILongitudinalBackgroundTol g.value m Crot)
    let W := w+binaryLongitudinalPreparationWidth c d m Crot p w
    R.1.1.value=Q.1 ∧ R.1.2.value=Q.2 ∧ R.1.2.Canonical ∧
      R.1.1.scalar.Canonical ∧ (∀ i a, (R.1.1.exchange i a).Canonical) ∧ (∀ q a, (R.1.1.field q a).Canonical) ∧
      RatFitsBits (A*(m+W+C+p₀+1)^D) R.1.2.value ∧ p≤prot+9*(w+m+Crot+14) ∧
      R.2≤binaryPartIICompileXYZLongitudinalBudget a b c d e A D m Crot prot C p₀ p w := by
  obtain ⟨a,b,c,d,e,hPrep⟩ := binaryLongitudinalPreparation_spec
  obtain ⟨A,D,hPoly⟩ := binaryPartIILongitudinalCompute_polynomial
  obtain ⟨B,G,L,S,E,a',b',c',d',e',_,h⟩ := binaryPartIILongitudinalCompute_spec
  refine ⟨a,b,c,d,e,A,D,?_⟩
  intro m positiveZ Crot prot C p₀ w k g H u hk hg hH hu Out Q p W
  let R := binaryLongitudinalPreparation (m := m) positiveZ Crot prot g H
  let U := referenceCoreZRotationContractRat positiveZ Crot p
  let S := binaryPartIILongitudinalCompute (m := m) C p₀ k R.1.2.2 R.1.1 R.1.2.1 u
  obtain ⟨hJ,hK,hg',hp,hRC⟩ := hPrep (m := m) positiveZ Crot prot w g H hg hH
  have hwW : w≤W := Nat.le_add_right ..
  have hV : binaryLongitudinalPreparationWidth c d m Crot p w≤W := Nat.le_add_left ..
  have hK0 : k.Canonical ∧ RatFitsBits W k.value := ⟨hk.1,ratFitsBits_mono hwW hk.2⟩
  have hg0 : R.1.2.2.Canonical ∧ RatFitsBits W R.1.2.2.value := ⟨hg'.1,ratFitsBits_mono hV hg'.2.2⟩
  have hJ0 (i j) : (R.1.1 i j).Canonical ∧ RatFitsBits W (R.1.1 i j).value :=
    ⟨(hJ i j).1,ratFitsBits_mono hV (hJ i j).2.1⟩
  have hK1 (i a b) : (R.1.2.1 i a b).fits W := BinaryGaussianRat.fits_mono ((hK i).1 a b) hV
  have hu0 (i) : (u i).Canonical ∧ RatFitsBits W (u i).value := ⟨(hu i).1,ratFitsBits_mono hwW (hu i).2⟩
  obtain ⟨hSe,hS0,hSJ,hSF,hSc,hSs,_,_,_,_⟩ := h (m := m) C p₀ W k R.1.2.2 R.1.1 R.1.2.1 u hK0 hg0 hJ0 hK1 hu0
  obtain ⟨hSC,hSw⟩ := hPoly (m := m) C p₀ W k R.1.2.2 R.1.1 R.1.2.1 u hK0 hg0 hJ0 hK1 hu0
  have hJe : (fun i j => (R.1.1 i j).value)=referenceRotatedInteractionsRat H.value U := funext (fun i => funext (fun j => (hJ i j).2.2))
  have hKe : (fun i => (R.1.2.1 i).map BinaryGaussianRat.value)=referenceRotatedLocalTermsRat H.value U := funext (fun i => (hK i).2)
  have hgE : R.1.2.2.value=g.value/2 := hg'.2.1
  change S.1.1.value=Q.1 ∧ S.1.2.value=Q.2 ∧ S.1.2.Canonical ∧
    S.1.1.scalar.Canonical ∧ (∀ i a, (S.1.1.exchange i a).Canonical) ∧ (∀ q a, (S.1.1.field q a).Canonical) ∧
    RatFitsBits (A*(m+W+C+p₀+1)^D) S.1.2.value ∧ p≤prot+9*(w+m+Crot+14) ∧
    R.2+S.2+1≤binaryPartIICompileXYZLongitudinalBudget a b c d e A D m Crot prot C p₀ p w
  refine ⟨?_,?_,hSc,hS0,hSJ,hSF,hSw,hp,?_⟩
  · rw [hSe]
    simp only [hJe,hKe,hgE,Q,partIICompileXYZLongitudinal,U,p]
  · rw [hSs]
    simp only [hJe,hKe,hgE,Q,partIICompileXYZLongitudinal,U,p]
  · exact Nat.add_le_add_right (Nat.add_le_add hRC hSC) 1

end QMA1D

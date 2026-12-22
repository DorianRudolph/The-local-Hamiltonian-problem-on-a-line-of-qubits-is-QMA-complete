import QMA1D.BinarySitePortMoments
import QMA1D.BinaryGramNewton
import QMA1D.SiteRationalBondSolve

/-! Charged Gram normalization of the Part I occupation moments. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000

attribute [local irreducible] binarySiteWeightedMoment binarySitePortMoments binaryGaussianRatPullback binaryGramInverseSqrt

def binarySiteNormalizeMoments (q : Fin 64 → BinaryRational)
    (M : Fin 64 → Matrix (Fin 8) (Fin 8) BinaryGaussianRat) (p : ℕ) :
    (Fin 64 → Matrix (Fin 8) (Fin 8) BinaryGaussianRat) × ℕ :=
  let G := binarySiteWeightedMoment q M
  let X := binaryGramInverseSqrt G.1 ((p+1).log2+1)
  let R := eagerFiniteVector (fun k => binaryGaussianRatPullback X.1 (M k))
  ((fun k => (R k).1),G.2+X.2+(∑ k, (R k).2)+1)

def binarySiteNormalizationOperandWidth (w p : ℕ) : ℕ :=
  w+binaryGramInverseSqrtWidth 8 (binarySiteWeightedMomentWidth w) (p+1) 1

def binarySiteNormalizeMomentsWidth (w p : ℕ) : ℕ :=
  binaryGaussianRatPullbackWidth 8 (binarySiteNormalizationOperandWidth w p)

def binarySiteNormalizeMomentsBudget (w p : ℕ) : ℕ :=
  binarySiteWeightedMomentBudget w+binaryGramInverseSqrtBudget 8 (binarySiteWeightedMomentWidth w) (p+1) 1+
    64*binaryGaussianRatPullbackBudget 8 8 (binarySiteNormalizationOperandWidth w p)+1

theorem binarySiteNormalizeMoments_spec (q : Fin 64 → BinaryRational)
    (M : Fin 64 → Matrix (Fin 8) (Fin 8) BinaryGaussianRat) (p w : ℕ) (hw : 0<w)
    (hq : ∀ k, (q k).Canonical ∧ RatFitsBits w (q k).value) (hM : ∀ k i j, (M k i j).fits w) :
    let R := binarySiteNormalizeMoments q M p
    let G := ∑ k, (gaussianRatScale (q k).value 1) • (M k).map BinaryGaussianRat.value
    let X := eagerGramInverseSqrtNewton G ((p+1).log2+1)
    (∀ k, (R.1 k).map BinaryGaussianRat.value=Xᴴ*(M k).map BinaryGaussianRat.value*X ∧
      ∀ i j, (R.1 k i j).fits (binarySiteNormalizeMomentsWidth w p)) ∧ R.2≤binarySiteNormalizeMomentsBudget w p := by
  intro R G X
  let g := binarySiteWeightedMoment q M
  let x := binaryGramInverseSqrt g.1 ((p+1).log2+1)
  let W := binarySiteNormalizationOperandWidth w p
  let T := eagerFiniteVector (fun k => binaryGaussianRatPullback x.1 (M k))
  obtain ⟨hG,hGB,hGC⟩ := binarySiteWeightedMoment_spec q M w hq hM
  have hXV : x.1.map BinaryGaussianRat.value=X := by
    have h := (binaryGramInverseSqrt_exact g.1 ((p+1).log2+1) (fun i j => ⟨(hGB i j).1.1,(hGB i j).2.1⟩)).2
    rw [hG] at h
    exact h
  have hXB (i j : Fin 8) : (x.1 i j).fits W := BinaryGaussianRat.fits_mono
    (binaryGramInverseSqrt_bits g.1 (binarySiteWeightedMomentWidth w) (p+1) 1 hGB i j) (Nat.le_add_left ..)
  have hXCost := binaryGramInverseSqrt_cost g.1 (binarySiteWeightedMomentWidth w) (p+1) 1 hGB
  have hwW : w≤W := Nat.le_add_right ..
  have hR (k : Fin 64) := binaryGaussianRatPullback_spec x.1 (M k) W (hw.trans_le hwW) hXB
    (fun i j => BinaryGaussianRat.fits_mono (hM k i j) hwW)
  refine ⟨fun k => ?_,?_⟩
  · have hEV := (hR k).1
    rw [hXV] at hEV
    simpa only [R,binarySiteNormalizeMoments,eagerFiniteVector_eq,x,g,binarySiteNormalizeMomentsWidth,
      W,binarySiteNormalizationOperandWidth] using And.intro hEV (hR k).2.1
  · have hSum : (∑ k : Fin 64, (T k).2)≤64*binaryGaussianRatPullbackBudget 8 8 W := by
      calc
        _ ≤ ∑ _ : Fin 64, binaryGaussianRatPullbackBudget 8 8 W := Finset.sum_le_sum (fun k _ => by
          simpa only [T,eagerFiniteVector_eq] using (hR k).2.2)
        _ = _ := by simp
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hGC hXCost) hSum) _

def binarySiteScaledMoments (port : SitePort) (A : Matrix (Fin 8) (Fin 8) BinaryGaussianRat)
    (q : Fin 64 → BinaryRational) (p : ℕ) : (Fin 64 → Matrix (Fin 8) (Fin 8) BinaryGaussianRat) × ℕ :=
  let M := binarySitePortMoments port q A
  let R := binarySiteNormalizeMoments q M.1 p
  (R.1,M.2+R.2+1)

def binarySiteScaledMomentsWidth (w p : ℕ) : ℕ := binarySiteNormalizeMomentsWidth (w+binarySitePortWidth w) p

def binarySiteScaledMomentsBudget (w p : ℕ) : ℕ :=
  binarySitePortMomentsBudget w+binarySiteNormalizeMomentsBudget (w+binarySitePortWidth w) p+1

attribute [local irreducible] binarySiteNormalizeMoments

theorem binarySiteScaledMoments_spec (port : SitePort) (A : Matrix (Fin 8) (Fin 8) BinaryGaussianRat)
    (q : Fin 64 → BinaryRational) (t : ℚ) (p w : ℕ) (hw : 0<w)
    (hq : ∀ k, (q k).Canonical ∧ (q k).value=auxSiteOccupationWeightRat t k ∧ RatFitsBits w (q k).value)
    (hA : ∀ i j, (A i j).fits w) :
    let R := binarySiteScaledMoments port A q p
    (∀ k, (R.1 k).map BinaryGaussianRat.value=siteRationalScaledEffect port (A.map BinaryGaussianRat.value) t ((p+1).log2+1) k ∧
      ∀ i j, (R.1 k i j).fits (binarySiteScaledMomentsWidth w p)) ∧ R.2≤binarySiteScaledMomentsBudget w p := by
  intro R
  let M := binarySitePortMoments port q A
  let Z := binarySiteNormalizeMoments q M.1 p
  let W := w+binarySitePortWidth w
  obtain ⟨hM,hMC⟩ := binarySitePortMoments_spec port q A t w hq hA
  have hW : 0<W := hw.trans_le (Nat.le_add_right ..)
  obtain ⟨hR,hRC⟩ := binarySiteNormalizeMoments_spec q M.1 p W hW
    (fun k => ⟨(hq k).1,ratFitsBits_mono (Nat.le_add_right ..) (hq k).2.2⟩)
    (fun k i j => BinaryGaussianRat.fits_mono ((hM k).2 i j) (Nat.le_add_left ..))
  have hG : ∑ k, (gaussianRatScale (q k).value 1) • (M.1 k).map BinaryGaussianRat.value =
      siteRationalGram port (A.map BinaryGaussianRat.value) t := by
    rw [siteRationalGram]
    apply Finset.sum_congr rfl
    intro k _
    rw [(hq k).2.1,show (M.1 k).map BinaryGaussianRat.value=_ from (hM k).1]
    cases port <;> rfl
  simp only [R,binarySiteScaledMoments,binarySiteScaledMomentsWidth,binarySiteScaledMomentsBudget]
  refine ⟨fun k => ?_,?_⟩
  · obtain ⟨hV,hF⟩ := hR k
    change (Z.1 k).map BinaryGaussianRat.value=_ at hV
    refine ⟨?_,fun i j => hF i j⟩
    change (Z.1 k).map BinaryGaussianRat.value=_
    rw [hV,hG,show (M.1 k).map BinaryGaussianRat.value=_ from (hM k).1,siteRationalScaledEffect.eq_def,eagerFiniteMatrix_eq]
    cases port <;> rfl
  · change M.2≤binarySitePortMomentsBudget w at hMC
    change Z.2≤binarySiteNormalizeMomentsBudget W p at hRC
    exact Nat.add_le_add_right (Nat.add_le_add hMC hRC) 1

end QMA1D

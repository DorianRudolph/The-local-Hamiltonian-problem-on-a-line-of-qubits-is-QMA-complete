import QMA1D.BinaryGaussianRatMatrixOps
import QMA1D.BinaryRationalSquareRoot
import QMA1D.SiteRationalMoments

/-! Charged contact coefficients and occupation weights for the site lookup. -/

namespace QMA1D

open BinaryRationalExpression Matrix

set_option maxHeartbeats 1500000

def binaryDataContactEntry (p : ℕ) (i j : Fin 8) : BinaryGaussianRat × ℕ :=
  let r := binaryRationalSqrtDyadic (binaryEncodeRational (dataContactDickeRatio i j)) p
  let f := (inputConstant (if i=j then 2 else 0)).add ((inputConstant (dataContactOffDiagonalCoefficient i j)).mul (word r.1))
  let z := f.run
  (⟨z.1,binaryEncodeRational (if i=j then 1 else 0)⟩,r.2+z.2+4)

theorem binaryDataContactEntry_spec : ∃ c : ℕ, ∀ p i j,
    let R := binaryDataContactEntry p i j
    R.1.value=dataRationalContact p i j ∧ R.1.fits (5*(c+3*p+2)) ∧
      R.2≤binaryRationalSqrtDyadicBudget c p+5*stepBudget (5*(c+3*p+2))+4 := by
  obtain ⟨a,ha⟩ := finiteRatEntryBits (fun ij : Fin 8 × Fin 8 => dataContactDickeRatio ij.1 ij.2)
  obtain ⟨b,hb⟩ := finiteRatEntryBits (fun ij : Fin 8 × Fin 8 => dataContactOffDiagonalCoefficient ij.1 ij.2)
  refine ⟨a+b+2,?_⟩
  intro p i j R
  let c := a+b+2
  let q := binaryEncodeRational (dataContactDickeRatio i j)
  let r := binaryRationalSqrtDyadic q p
  let f := (inputConstant (if i=j then 2 else 0)).add ((inputConstant (dataContactOffDiagonalCoefficient i j)).mul (word r.1))
  let W := c+3*p+1
  have hq : RatFitsBits c q.value := by rw [show q.value=_ from binaryEncodeRational_exact _]; exact ratFitsBits_mono (by dsimp only [c]; omega) (ha (i,j))
  obtain ⟨hr,he⟩ := binaryRationalSqrtDyadic_exact q p (binaryEncodeRational_canonical _)
  have hV : RatFitsBits W r.1.value := by
    rw [show r.1.value=_ from he]
    exact rationalSqrtDyadic_bits hq p
  have hTwo {p : ℕ} (h : 2≤p) : RatFitsBits p (if i=j then (2:ℚ) else 0) := by
    split_ifs <;> exact ratFitsBits_mono h (by unfold RatFitsBits; decide)
  have hF : f.literalsBounded W := ⟨inputConstant_bound _ _ (hTwo (by dsimp only [W,c]; omega)),
    inputConstant_bound _ _ (ratFitsBits_mono (by dsimp only [W,c]; omega) (hb (i,j))),hr,hV⟩
  obtain ⟨hCan,hExact⟩ := f.run_exact W hF
  have hSize : f.size=5 := rfl
  have hBits := f.value_bits W hF
  rw [hSize] at hBits
  have hIm : RatFitsBits (5*(c+3*p+2)) (binaryEncodeRational (if i=j then 1 else 0)).value := by
    rw [binaryEncodeRational_exact]
    split_ifs <;> exact ratFitsBits_mono (p := 1) (by dsimp only [c]; omega) (by unfold RatFitsBits; decide)
  refine ⟨?_,⟨⟨hCan,?_⟩,⟨binaryEncodeRational_canonical _,hIm⟩⟩,?_⟩
  · apply QuadraticAlgebra.ext
    · change f.run.1.value=(dataRationalContact p i j).re
      rw [hExact]
      simp [f,dataRationalContact,show r.1.value=_ from he,q]
    · change (binaryEncodeRational (if i=j then 1 else 0)).value=(dataRationalContact p i j).im
      simp [dataRationalContact]
  · change RatFitsBits _ f.run.1.value
    rw [hExact]
    exact hBits
  · have hRC := binaryRationalSqrtDyadic_cost q p c (binaryEncodeRational_canonical _) hq
    have hFC := f.run_cost W (5*(c+3*p+2)) hF (by rw [hSize])
    rw [hSize] at hFC
    change r.2+f.run.2+4≤binaryRationalSqrtDyadicBudget c p+5*stepBudget (5*(c+3*p+2))+4
    change r.2≤binaryRationalSqrtDyadicBudget c p at hRC
    omega

def binaryOccupationWeightExpression (t : BinaryRational) (k : Fin 64) : BinaryRationalExpression :=
  (((word t).pow 2).pow k.val).div (inputConstant (auxSiteProductRat k))

theorem binaryOccupationWeightExpression_spec : ∃ c : ℕ, ∀ w (t : BinaryRational) (k : Fin 64),
    t.Canonical → RatFitsBits w t.value →
    let R := (binaryOccupationWeightExpression t k).run
    R.1.Canonical ∧ R.1.value=auxSiteOccupationWeightRat t.value k ∧
      RatFitsBits (384*(w+c+1)) R.1.value ∧ R.2≤384*stepBudget (384*(w+c+1)) := by
  obtain ⟨c,hC⟩ := finiteRatEntryBits auxSiteProductRat
  refine ⟨c,?_⟩
  intro w t k ht htw R
  let W := w+c
  let E := binaryOccupationWeightExpression t k
  have hw : 0<W := by have := ratFitsBits_pos htw; dsimp only [W]; omega
  have hT : (word t).literalsBounded W := ⟨ht,ratFitsBits_mono (Nat.le_add_right ..) htw⟩
  have hE : E.literalsBounded W := ⟨pow_bounded _ k.val W hw (pow_bounded _ 2 W hw hT),
    inputConstant_bound _ _ (ratFitsBits_mono (Nat.le_add_left ..) (hC k))⟩
  have hSize : E.size≤384 := by
    change (((word t).pow 2).pow k.val).size+2+1≤384
    rw [pow_size,pow_size]
    simp only [size]
    have := k.isLt
    omega
  obtain ⟨hc,he⟩ := E.run_exact W hE
  have hB := ratFitsBits_mono (Nat.mul_le_mul_right _ hSize) (E.value_bits W hE)
  have hCost := (E.run_cost W (384*(W+1)) hE (Nat.mul_le_mul_right _ hSize)).trans (Nat.mul_le_mul_right _ hSize)
  refine ⟨hc,?_,he.symm ▸ hB,hCost⟩
  exact he.trans (by simp [E,binaryOccupationWeightExpression,auxSiteOccupationWeightRat])

def binaryDataContact (p : ℕ) : Matrix (Fin 8) (Fin 8) BinaryGaussianRat × ℕ :=
  let R := eagerFiniteMatrix (Matrix.of (binaryDataContactEntry p))
  (Matrix.of fun i j => (R i j).1,(∑ i, ∑ j, (R i j).2)+1)

theorem binaryDataContact_spec : ∃ c : ℕ, ∀ p,
    let R := binaryDataContact p
    R.1.map BinaryGaussianRat.value=dataRationalContact p ∧ (∀ i j, (R.1 i j).fits (5*(c+3*p+2))) ∧
      R.2≤64*(binaryRationalSqrtDyadicBudget c p+5*stepBudget (5*(c+3*p+2))+4)+1 := by
  obtain ⟨c,h⟩ := binaryDataContactEntry_spec
  refine ⟨c,?_⟩
  intro p R
  refine ⟨?_,fun i j => ?_,?_⟩
  · ext i j : 1
    simpa only [R,binaryDataContact,eagerFiniteMatrix_apply,Matrix.of_apply,Matrix.map_apply] using (h p i j).1
  · simpa only [R,binaryDataContact,eagerFiniteMatrix_apply,Matrix.of_apply] using (h p i j).2.1
  · simp only [R,binaryDataContact,eagerFiniteMatrix_apply,Matrix.of_apply]
    apply Nat.add_le_add_right
    calc
      _ ≤ ∑ _ : Fin 8, ∑ _ : Fin 8, (binaryRationalSqrtDyadicBudget c p+5*stepBudget (5*(c+3*p+2))+4) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => (h p i j).2.2))
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Nat.mul_assoc]
        rfl

def binaryOccupationWeights (t : BinaryRational) : (Fin 64 → BinaryRational) × ℕ :=
  let R := eagerFiniteVector (fun k => (binaryOccupationWeightExpression t k).run)
  ((fun k => (R k).1),(∑ k, (R k).2)+1)

theorem binaryOccupationWeights_spec : ∃ c : ℕ, ∀ w (t : BinaryRational),
    t.Canonical → RatFitsBits w t.value →
    let R := binaryOccupationWeights t
    (∀ k, (R.1 k).Canonical ∧ (R.1 k).value=auxSiteOccupationWeightRat t.value k ∧ RatFitsBits (384*(w+c+1)) (R.1 k).value) ∧
      R.2≤64*(384*stepBudget (384*(w+c+1)))+1 := by
  obtain ⟨c,h⟩ := binaryOccupationWeightExpression_spec
  refine ⟨c,?_⟩
  intro w t hc hw R
  refine ⟨fun k => ?_,?_⟩
  · simp only [R,binaryOccupationWeights,eagerFiniteVector_eq]
    obtain ⟨hCan,hExact,hWidth,_⟩ := h w t k hc hw
    exact ⟨hCan,hExact,hWidth⟩
  · simp only [R,binaryOccupationWeights,eagerFiniteVector_eq]
    apply Nat.add_le_add_right
    calc
      _ ≤ ∑ _ : Fin 64, (384*stepBudget (384*(w+c+1))) :=
        Finset.sum_le_sum (fun k _ => (h w t k hc hw).2.2.2)
      _ = _ := by simp

end QMA1D

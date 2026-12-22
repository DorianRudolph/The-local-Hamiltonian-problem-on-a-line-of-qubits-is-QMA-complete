import QMA1D.BinarySiteNormalization
import QMA1D.SiteLookupBits

/-! Charged construction of the scaled Part I bond table. -/

namespace QMA1D

open Matrix BinaryRationalExpression

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local irreducible] binarySiteScaledMoments binaryLeastSquaresInverse binaryGaussianRatMatrixMultiply

def binarySiteScaledTable (u v : SitePort) (A : Matrix (Fin 8) (Fin 8) BinaryGaussianRat)
    (q s : Fin 64 → BinaryRational) (μ : BinaryRational) (p steps : ℕ)
    (H : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) BinaryGaussianRat) :
    Matrix (Fin 64) (Fin 64) BinaryGaussianRat × ℕ :=
  let L := binarySiteScaledMoments u A q p
  let R := binarySiteScaledMoments v A s p
  let M := binaryLeastSquaresInverse (siteMomentBasisMatrix L.1) μ steps
  let N := binaryLeastSquaresInverse (siteMomentBasisMatrix R.1) μ steps
  let P := binaryGaussianRatMatrixMultiply M.1 (siteBondEntryReshape H)
  let Q := binaryGaussianRatMatrixMultiply P.1 N.1ᵀ
  (Q.1,L.2+R.2+M.2+N.2+P.2+Q.2+1)

def binarySiteTableSolveWidth (w p : ℕ) : ℕ := w+binarySiteScaledMomentsWidth w p

def binarySiteTableMultiplyWidth (w p steps : ℕ) : ℕ :=
  let r := binarySiteTableSolveWidth w p
  w+siteLeastSquaresWidth 64 r r steps

def binarySiteScaledTableWidth (w p steps : ℕ) : ℕ :=
  let a := binarySiteTableMultiplyWidth w p steps
  577*(577*(a+1)+1)

def binarySiteScaledTableBudget (w p steps : ℕ) : ℕ :=
  let r := binarySiteTableSolveWidth w p
  let a := binarySiteTableMultiplyWidth w p steps
  let b := 577*(a+1)
  2*binarySiteScaledMomentsBudget w p+2*binaryLeastSquaresInverseBudget 64 r steps+
    (4096*(binaryGaussianRatMatrixEntryBudget 64 a+1)+1)+(4096*(binaryGaussianRatMatrixEntryBudget 64 b+1)+1)+1

private theorem siteMomentBasisMatrix_map {X Y : Type*} (f : X → Y) (A : Fin 64 → Matrix (Fin 8) (Fin 8) X) :
    (siteMomentBasisMatrix A).map f=siteMomentBasisMatrix (fun k => (A k).map f) := by
  ext i j : 1
  rfl

private theorem siteBondEntryReshape_map {X Y : Type*} (f : X → Y) (A : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) X) :
    (siteBondEntryReshape A).map f=siteBondEntryReshape (A.map f) := by
  ext i j : 1
  rfl

private theorem momentBasisMatrix_fits (M : Fin 64 → Matrix (Fin 8) (Fin 8) BinaryGaussianRat) (w : ℕ)
    (hM : ∀ k i j, (M k i j).fits w) (i j : Fin 64) : ((siteMomentBasisMatrix M) i j).fits w :=
  hM j (siteMatrixEntryIndex.symm i).1 (siteMatrixEntryIndex.symm i).2

theorem binarySiteScaledTable_spec (u v : SitePort) (A : Matrix (Fin 8) (Fin 8) BinaryGaussianRat)
    (q s : Fin 64 → BinaryRational) (t x : ℚ) (μ : BinaryRational) (p c steps w : ℕ)
    (H : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) BinaryGaussianRat)
    (hA : A.map BinaryGaussianRat.value=dataRationalContact c) (hw : 0<w)
    (hq : ∀ k, (q k).Canonical ∧ (q k).value=auxSiteOccupationWeightRat t k ∧ RatFitsBits w (q k).value)
    (hs : ∀ k, (s k).Canonical ∧ (s k).value=auxSiteOccupationWeightRat x k ∧ RatFitsBits w (s k).value)
    (hμ : μ.Canonical ∧ RatFitsBits w μ.value) (hAf : ∀ i j, (A i j).fits w) (hH : ∀ i j, (H i j).fits w) :
    let R := binarySiteScaledTable u v A q s μ p steps H
    R.1.map BinaryGaussianRat.value=siteRationalScaledTable u v t x μ.value p c steps (H.map BinaryGaussianRat.value) ∧
      (∀ i j, (R.1 i j).fits (binarySiteScaledTableWidth w p steps)) ∧ R.2≤binarySiteScaledTableBudget w p steps := by
  intro Out
  let L := binarySiteScaledMoments u A q p
  let R := binarySiteScaledMoments v A s p
  let M := binaryLeastSquaresInverse (siteMomentBasisMatrix L.1) μ steps
  let N := binaryLeastSquaresInverse (siteMomentBasisMatrix R.1) μ steps
  let P := binaryGaussianRatMatrixMultiply M.1 (siteBondEntryReshape H)
  let Q := binaryGaussianRatMatrixMultiply P.1 N.1ᵀ
  let r := binarySiteTableSolveWidth w p
  let a := binarySiteTableMultiplyWidth w p steps
  let b := 577*(a+1)
  obtain ⟨hL,hLC⟩ := binarySiteScaledMoments_spec u A q t p w hw hq hAf
  obtain ⟨hR,hRC⟩ := binarySiteScaledMoments_spec v A s x p w hw hs hAf
  have hr : w≤r := Nat.le_add_right ..
  have hμr : μ.Canonical ∧ RatFitsBits r μ.value := ⟨hμ.1,ratFitsBits_mono hr hμ.2⟩
  have hLf (i j : Fin 64) : ((siteMomentBasisMatrix L.1) i j).fits r :=
    BinaryGaussianRat.fits_mono (momentBasisMatrix_fits L.1 _ (fun k => (hL k).2) i j) (Nat.le_add_left ..)
  have hRf (i j : Fin 64) : ((siteMomentBasisMatrix R.1) i j).fits r :=
    BinaryGaussianRat.fits_mono (momentBasisMatrix_fits R.1 _ (fun k => (hR k).2) i j) (Nat.le_add_left ..)
  obtain ⟨hMc,hM,hMC⟩ := binaryLeastSquaresInverse_spec (siteMomentBasisMatrix L.1) μ steps r (hw.trans_le hr) hLf hμr
  obtain ⟨hNc,hN,hNC⟩ := binaryLeastSquaresInverse_spec (siteMomentBasisMatrix R.1) μ steps r (hw.trans_le hr) hRf hμr
  have hSolveFits (X : Matrix (Fin 64) (Fin 64) BinaryGaussianRat) (hX : ∀ i j, (X i j).fits r)
      (i j : Fin 64) : ((binaryLeastSquaresInverse X μ steps).1 i j).fits a := by
    obtain ⟨hc,he,_⟩ := binaryLeastSquaresInverse_spec X μ steps r (hw.trans_le hr) hX hμr
    have h := finiteLeastSquaresInverse_bits (X.map BinaryGaussianRat.value) μ.value r r steps
      (fun i j => BinaryGaussianRat.value_fits (hX i j)) hμr.2 i j
    have hEq := congrArg (fun Z : Matrix (Fin 64) (Fin 64) GaussianRat => Z i j) he
    change ((binaryLeastSquaresInverse X μ steps).1 i j).value=_ at hEq
    rw [← hEq] at h
    exact BinaryGaussianRat.fits_mono (BinaryGaussianRat.fits_of_value (hc i j) h) (Nat.le_add_left ..)
  have ha : w≤a := Nat.le_add_right ..
  have hb : a+1≤b := Nat.le_mul_of_pos_left _ (by decide)
  have hHf (i j : Fin 64) : ((siteBondEntryReshape H) i j).fits a :=
    BinaryGaussianRat.fits_mono (hH ((siteMatrixEntryIndex.symm i).1,(siteMatrixEntryIndex.symm j).1)
      ((siteMatrixEntryIndex.symm i).2,(siteMatrixEntryIndex.symm j).2)) ha
  obtain ⟨hPf,hP,hPC⟩ := binaryGaussianRatMatrixMultiply_spec M.1 (siteBondEntryReshape H) a (hw.trans_le ha)
    (hSolveFits _ hLf) hHf
  obtain ⟨hQf,hQ,hQC⟩ := binaryGaussianRatMatrixMultiply_spec P.1 N.1ᵀ b (by omega) hPf
    (fun i j => BinaryGaussianRat.fits_mono (hSolveFits _ hRf j i) (by omega))
  change Q.1.map BinaryGaussianRat.value=_ ∧ (∀ i j, (Q.1 i j).fits _) ∧ L.2+R.2+M.2+N.2+P.2+Q.2+1≤_
  refine ⟨?_,hQf,?_⟩
  · change Q.1.map BinaryGaussianRat.value=_ at hQ
    change P.1.map BinaryGaussianRat.value=_ at hP
    change M.1.map BinaryGaussianRat.value=_ at hM
    change N.1.map BinaryGaussianRat.value=_ at hN
    have hLV : (siteMomentBasisMatrix L.1).map BinaryGaussianRat.value=siteMomentBasisMatrix (siteRationalMoments u t p c) := by
      rw [siteMomentBasisMatrix_map]
      congr 1
      funext k
      exact (hL k).1.trans (by rw [hA,siteRationalMoments])
    have hRV : (siteMomentBasisMatrix R.1).map BinaryGaussianRat.value=siteMomentBasisMatrix (siteRationalMoments v x p c) := by
      rw [siteMomentBasisMatrix_map]
      congr 1
      funext k
      exact (hR k).1.trans (by rw [hA,siteRationalMoments])
    rw [hQ,hP,hM,show N.1ᵀ.map BinaryGaussianRat.value=(N.1.map BinaryGaussianRat.value)ᵀ by rfl,hN,
      hLV,hRV,siteBondEntryReshape_map,siteRationalScaledTable]
  · change L.2≤_ at hLC
    change R.2≤_ at hRC
    change M.2≤_ at hMC
    change N.2≤_ at hNC
    change P.2≤4096*(binaryGaussianRatMatrixEntryBudget 64 a+1)+1 at hPC
    change Q.2≤4096*(binaryGaussianRatMatrixEntryBudget 64 b+1)+1 at hQC
    change _≤2*binarySiteScaledMomentsBudget w p+2*binaryLeastSquaresInverseBudget 64 r steps+
      (4096*(binaryGaussianRatMatrixEntryBudget 64 a+1)+1)+(4096*(binaryGaussianRatMatrixEntryBudget 64 b+1)+1)+1
    omega

def binarySiteBondEntryExpression (a q s : BinaryRational) : BinaryRationalExpression :=
  ((word a).mul (word q).reciprocal).mul (word s).reciprocal

private theorem binarySiteBondEntryExpression_spec (a q s : BinaryRational) (w : ℕ)
    (ha : a.Canonical ∧ RatFitsBits w a.value) (hq : q.Canonical ∧ RatFitsBits w q.value)
    (hs : s.Canonical ∧ RatFitsBits w s.value) :
    let R := (binarySiteBondEntryExpression a q s).run
    R.1.Canonical ∧ R.1.value=a.value*q.value⁻¹*s.value⁻¹ ∧ R.2≤7*BinaryRationalExpression.stepBudget (7*(w+1)) := by
  let e := binarySiteBondEntryExpression a q s
  have h : e.literalsBounded w := ⟨⟨ha,hq⟩,hs⟩
  have hSize : e.size=7 := rfl
  obtain ⟨hc,he⟩ := e.run_exact w h
  have hC := e.run_cost w (7*(w+1)) h (by rw [hSize])
  rw [hSize] at hC
  exact ⟨hc,he,hC⟩

def binarySiteBondTable (u v : SitePort) (t x μ : BinaryRational) (p c steps : ℕ)
    (H : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) BinaryGaussianRat) :
    (Fin 64 × Fin 64 → BinaryRational) × ℕ :=
  let A := binaryDataContact c
  let q := binaryOccupationWeights t
  let s := binaryOccupationWeights x
  let Z := binarySiteScaledTable u v A.1 q.1 s.1 μ p steps H
  let D := eagerFiniteMatrix (Matrix.of fun i j => (binarySiteBondEntryExpression (Z.1 i j).re (q.1 i) (s.1 j)).run)
  ((fun ij => (D ij.1 ij.2).1),A.2+q.2+s.2+Z.2+(∑ i, ∑ j, (D i j).2)+1)

def binarySiteBondTableBudget (a b w p c steps : ℕ) : ℕ :=
  let W := 5*(a+3*c+2)+384*(w+b+1)+w
  let V := W+binarySiteScaledTableWidth W p steps
  let B := BinaryRationalExpression.stepBudget
  (64*(binaryRationalSqrtDyadicBudget a c+5*B (5*(a+3*c+2))+4)+1)+2*(64*(384*B (384*(w+b+1)))+1)+
    binarySiteScaledTableBudget W p steps+4096*(7*B (7*(V+1)))+1

attribute [local irreducible] binarySiteScaledTable binaryDataContact binaryOccupationWeights binarySiteBondEntryExpression

theorem binarySiteBondTable_spec : ∃ a b : ℕ, ∀ (u v : SitePort) (t x μ : BinaryRational)
    (w p c steps : ℕ) (H : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) BinaryGaussianRat),
    t.Canonical → RatFitsBits w t.value → x.Canonical → RatFitsBits w x.value →
    μ.Canonical → RatFitsBits w μ.value → (∀ i j, (H i j).fits w) →
    let R := binarySiteBondTable u v t x μ p c steps H
    (∀ k, (R.1 k).Canonical ∧ (R.1 k).value=siteRationalBondTable u v t.value x.value μ.value p c steps (H.map BinaryGaussianRat.value) k) ∧
      R.2≤binarySiteBondTableBudget a b w p c steps := by
  obtain ⟨a,hA⟩ := binaryDataContact_spec
  obtain ⟨b,hB⟩ := binaryOccupationWeights_spec
  refine ⟨a,b,?_⟩
  intro u v t x μ w p c steps H ht htw hx hxw hμ hμw hH Out
  let A := binaryDataContact c
  let q := binaryOccupationWeights t
  let s := binaryOccupationWeights x
  let Z := binarySiteScaledTable u v A.1 q.1 s.1 μ p steps H
  let E (i j : Fin 64) := (binarySiteBondEntryExpression (Z.1 i j).re (q.1 i) (s.1 j)).run
  let D := eagerFiniteMatrix (Matrix.of E)
  let W := 5*(a+3*c+2)+384*(w+b+1)+w
  let V := W+binarySiteScaledTableWidth W p steps
  obtain ⟨hAe,hAw,hAC⟩ := hA c
  obtain ⟨hq,hqC⟩ := hB w t ht htw
  obtain ⟨hs,hsC⟩ := hB w x hx hxw
  have h₀ : 0<w := ratFitsBits_pos htw
  have h₁ : w≤W := by dsimp only [W]; omega
  have h₂ : W≤V := Nat.le_add_right ..
  have h₃ : 384*(w+b+1)≤W := by dsimp only [W]; omega
  have hqm (k : Fin 64) : (q.1 k).Canonical ∧ (q.1 k).value=auxSiteOccupationWeightRat t.value k ∧ RatFitsBits W (q.1 k).value :=
    ⟨(hq k).1,(hq k).2.1,ratFitsBits_mono h₃ (hq k).2.2⟩
  have hsm (k : Fin 64) : (s.1 k).Canonical ∧ (s.1 k).value=auxSiteOccupationWeightRat x.value k ∧ RatFitsBits W (s.1 k).value :=
    ⟨(hs k).1,(hs k).2.1,ratFitsBits_mono h₃ (hs k).2.2⟩
  obtain ⟨hZ,hZw,hZC⟩ := binarySiteScaledTable_spec u v A.1 q.1 s.1 t.value x.value μ p c steps W H hAe
    (h₀.trans_le h₁) hqm hsm ⟨hμ,ratFitsBits_mono h₁ hμw⟩
    (fun i j => BinaryGaussianRat.fits_mono (hAw i j) (by dsimp only [W]; omega))
    (fun i j => BinaryGaussianRat.fits_mono (hH i j) h₁)
  have hE (i j : Fin 64) := binarySiteBondEntryExpression_spec (Z.1 i j).re (q.1 i) (s.1 j) V
    (BinaryGaussianRat.fits_mono (hZw i j) (show binarySiteScaledTableWidth W p steps≤V from Nat.le_add_left ..)).1
    ⟨(hqm i).1,ratFitsBits_mono h₂ (hqm i).2.2⟩ ⟨(hsm j).1,ratFitsBits_mono h₂ (hsm j).2.2⟩
  refine ⟨?_,?_⟩
  · intro ⟨i,j⟩
    simp only [Out,binarySiteBondTable,eagerFiniteMatrix_apply,Matrix.of_apply]
    obtain ⟨hc,he,_⟩ := hE i j
    refine ⟨hc,?_⟩
    change (E i j).1.value=_ at he ⊢
    have hEntry := congrArg (fun U : Matrix (Fin 64) (Fin 64) GaussianRat => (U i j).re) hZ
    change (Z.1 i j).re.value=_ at hEntry
    rw [he,hEntry,(hqm i).2.1,(hsm j).2.1,siteRationalBondTable]
  · have hSum : (∑ i : Fin 64, ∑ j : Fin 64, (D i j).2)≤4096*(7*BinaryRationalExpression.stepBudget (7*(V+1))) := by
      calc
        _ ≤ ∑ _ : Fin 64, ∑ _ : Fin 64, (7*BinaryRationalExpression.stepBudget (7*(V+1))) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => by simpa only [D,eagerFiniteMatrix_apply,Matrix.of_apply,E] using (hE i j).2.2))
        _ = _ := by
          simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Nat.mul_assoc]
          rfl
    change A.2≤_ at hAC
    change q.2≤_ at hqC
    change s.2≤_ at hsC
    change Z.2≤_ at hZC
    simp only [Out,binarySiteBondTable]
    change A.2+q.2+s.2+Z.2+(∑ i : Fin 64, ∑ j : Fin 64, (D i j).2)+1≤_
    change _≤(64*(binaryRationalSqrtDyadicBudget a c+5*BinaryRationalExpression.stepBudget (5*(a+3*c+2))+4)+1)+
      2*(64*(384*BinaryRationalExpression.stepBudget (384*(w+b+1)))+1)+binarySiteScaledTableBudget W p steps+
      4096*(7*BinaryRationalExpression.stepBudget (7*(V+1)))+1
    omega

end QMA1D

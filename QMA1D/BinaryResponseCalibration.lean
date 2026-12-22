import QMA1D.BinaryResponseForms

/-! Charged construction of the rounded calibration parameters from the exchange target. -/

namespace QMA1D

open BinaryRationalExpression Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def binaryComputedForms (p : ℕ) : (Fin 9 → Fin 12 → Fin 12 → BinaryRational) × ℕ :=
  let G := binaryResponseGram responseInverseScale p
  let F := binaryResponseFormTable G.1
  (F.1,G.2+F.2+1)

def binaryComputedFormsWidth (j k l p : ℕ) : ℕ :=
  binaryResponsePauliFormWidth (responseSparseGramBitBound responseInverseScale j k p+l)

def binaryComputedFormsBudget (a b c d e f j k l p : ℕ) : ℕ :=
  binaryResponseGramBudget responseInverseScale a b c d e f p+
    1296*(binaryResponsePauliFormBudget (responseSparseGramBitBound responseInverseScale j k p+l)+4)+2

attribute [local irreducible] binaryResponseGram binaryResponseFormTable

theorem binaryComputedForms_spec : ∃ a b c d e f j k l : ℕ, ∀ p,
    let R := binaryComputedForms p
    (∀ i u v, (R.1 i u v).Canonical ∧ RatFitsBits (binaryComputedFormsWidth j k l p) (R.1 i u v).value ∧
      (R.1 i u v).value=responseRationalForms (responseSparseRationalGram responseInverseScale p) i u v) ∧
      R.2≤binaryComputedFormsBudget a b c d e f j k l p := by
  obtain ⟨a,b,c,d,e,f,hG⟩ := binaryResponseGram_spec responseInverseScale (by decide)
  obtain ⟨j,k,hW⟩ := responseSparseRationalGram_bits responseInverseScale (by decide)
  obtain ⟨l,hF⟩ := binaryResponseFormTable_spec
  refine ⟨a,b,c,d,e,f,j,k,l,?_⟩
  intro p R
  let G := binaryResponseGram responseInverseScale p
  let F := binaryResponseFormTable G.1
  let W := responseSparseGramBitBound responseInverseScale j k p
  obtain ⟨hGe,hGc,hGCost⟩ := hG p
  have hFit (i j : Fin 24) : (G.1 i j).fits W := by
    have h := hW p i j
    have hEq := congrArg (fun A : Matrix (Fin 24) (Fin 24) GaussianRat => A i j) hGe
    change (G.1 i j).value=_ at hEq
    rw [← hEq] at h
    exact BinaryGaussianRat.fits_of_value (hGc i j) h
  obtain ⟨hFe,hFCost⟩ := hF G.1 W hFit
  simp only [R,binaryComputedForms]
  refine ⟨fun i u v => ?_,?_⟩
  · have h := hFe i u v
    rwa [show G.1.map BinaryGaussianRat.value=_ from hGe] at h
  · change G.2≤_ at hGCost
    change F.2≤_ at hFCost
    change G.2+F.2+1≤_
    change _≤binaryResponseGramBudget responseInverseScale a b c d e f p+1296*(binaryResponsePauliFormBudget (W+l)+4)+2
    omega

theorem binaryChartPointExpression_spec : ∃ c : ℕ, ∀ (x : Fin 9 → BinaryRational) (w : ℕ) (j : Fin 12),
    (∀ i, (x i).Canonical ∧ RatFitsBits w (x i).value) →
    let R := (binaryChartPointExpression x j).run
    R.1.Canonical ∧ R.1.value=responseRationalChartPoint (fun k => (x k).value) j ∧ R.2≤21*stepBudget (21*(w+c+1)) := by
  obtain ⟨c,hC⟩ := finiteRatEntryBits (fun j : Fin 12 => (responseCenterNumerator j : ℚ)/2^24)
  refine ⟨c+1,?_⟩
  intro x w j hx R
  let W := w+(c+1)
  have hW : 0<W := by dsimp only [W]; omega
  have hL : (binaryChartPointExpression x j).literalsBounded W := by
    refine ⟨inputConstant_bound _ _ (ratFitsBits_mono (by dsimp only [W]; omega) (hC j)),sumFin_bounded _ W hW ?_⟩
    intro i
    split_ifs
    · exact ⟨(hx i).1,ratFitsBits_mono (Nat.le_add_right ..) (hx i).2⟩
    · exact inputConstant_bound 0 W (ratFitsBits_mono hW (by unfold RatFitsBits; decide : RatFitsBits 1 (0:ℚ)))
  obtain ⟨hc,he,_,hCost⟩ := (binaryChartPointExpression x j).run_spec W 21 hL (binaryChartPointExpression_size x j)
  exact ⟨hc,he.trans (binaryChartPointExpression_value x j),hCost⟩

def binaryResponseCalibration (p : ℕ) (t : Fin 9 → BinaryRational) : (Fin 12 → BinaryRational) × ℕ :=
  let F := binaryComputedForms (p+64)
  let x := binaryCalibrationLoop (p+3) F.1 t (p+1)
  let R := eagerFiniteVector fun j => (binaryChartPointExpression x.1 j).run
  ((fun j => (R j).1),F.2+x.2+(∑ j, (R j).2)+1)

def binaryResponseCalibrationBudget (a b c d e f j k l h g p w : ℕ) : ℕ :=
  let W := w+binaryComputedFormsWidth j k l (p+64)
  let v := max (p+3) 20+1
  binaryComputedFormsBudget a b c d e f j k l (p+64)+
    (1+(p+1)*(9*binaryCalibrationCoordinateBudget h (W+v) (p+3)+9))+
    12*(21*stepBudget (21*(v+g+1)))+1

attribute [local irreducible] binaryComputedForms binaryCalibrationLoop binaryChartPointExpression

theorem binaryResponseCalibration_spec : ∃ a b c d e f j k l h g : ℕ, ∀ (p w : ℕ) (t : Fin 9 → BinaryRational),
    (∀ i, (t i).Canonical ∧ RatFitsBits w (t i).value) →
    let R := binaryResponseCalibration p t
    (∀ i, (R.1 i).Canonical ∧ (R.1 i).value=responseRationalCalibration p (fun k => (t k).value) i) ∧
      R.2≤binaryResponseCalibrationBudget a b c d e f j k l h g p w := by
  obtain ⟨a,b,c,d,e,f,j,k,l,hF⟩ := binaryComputedForms_spec
  obtain ⟨h,hX⟩ := binaryCalibrationLoop_spec
  obtain ⟨g,hChart⟩ := binaryChartPointExpression_spec
  refine ⟨a,b,c,d,e,f,j,k,l,h,g,?_⟩
  intro p w t ht Out
  let F := binaryComputedForms (p+64)
  let x := binaryCalibrationLoop (p+3) F.1 t (p+1)
  let R := eagerFiniteVector fun j => (binaryChartPointExpression x.1 j).run
  let W := w+binaryComputedFormsWidth j k l (p+64)
  let v := max (p+3) 20+1
  obtain ⟨hFe,hFC⟩ := hF (p+64)
  obtain ⟨hXe,hXC⟩ := hX (p+64) W (p+3) (p+1) F.1 t
    (fun i j k => ⟨(hFe i j k).1,ratFitsBits_mono (Nat.le_add_left ..) (hFe i j k).2.1,(hFe i j k).2.2⟩)
    (fun i => ⟨(ht i).1,ratFitsBits_mono (Nat.le_add_right ..) (ht i).2⟩)
  have hV : (fun i => (x.1 i).value)=responseRationalCalibrationIterate (responseRationalCalibrationMap (p+64) (fun k => (t k).value))
      (1/2^20) (p+3) (p+1) := funext (fun i => (hXe i).2)
  have hW (i : Fin 9) : (x.1 i).Canonical ∧ RatFitsBits v (x.1 i).value := by
    refine ⟨(hXe i).1,?_⟩
    rw [congrFun hV i]
    exact responseRationalCalibrationIterate_bits _ _ _ i
  have hR (i : Fin 12) := hChart x.1 v i hW
  refine ⟨fun i => ?_,?_⟩
  · simp only [Out,binaryResponseCalibration,eagerFiniteVector_eq]
    have he := (hR i).2.1
    rw [hV] at he
    exact ⟨(hR i).1,he⟩
  · have hSum : (∑ i : Fin 12, (R i).2)≤12*(21*stepBudget (21*(v+g+1))) := by
      calc
        _ ≤ ∑ _ : Fin 12, (21*stepBudget (21*(v+g+1))) := Finset.sum_le_sum (fun i _ => by
          simpa only [R,eagerFiniteVector_eq] using (hR i).2.2)
        _ = _ := by simp
    change F.2≤_ at hFC
    change x.2≤1+(p+1)*(9*binaryCalibrationCoordinateBudget h (W+v) (p+3)+9) at hXC
    change F.2+x.2+(∑ i : Fin 12, (R i).2)+1≤_
    dsimp only [binaryResponseCalibrationBudget]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hFC hXC) hSum) _

end QMA1D

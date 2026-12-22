import QMA1D.BinaryPartIIXYZ
import QMA1D.BinaryReferenceTrace
import QMA1D.RationalRotatedBackground

/-! Rotate the input fields and interactions by the computed longitudinal basis. -/

namespace QMA1D

open Matrix BinaryRationalExpression

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def binaryRotateLocalMatrix (U A : Matrix (Fin 2) (Fin 2) BinaryGaussianRat) :
    Matrix (Fin 2) (Fin 2) BinaryGaussianRat × ℕ :=
  let R := binaryGaussianRatMatrixMultiply U A
  let S := binaryGaussianRatMatrixMultiply R.1 (binaryGaussianRatMatrixStar U)
  (S.1,R.2+S.2+5)

def binaryRotateLocalMatrixWidth (w : ℕ) : ℕ := 19*(w+1)+w

def binaryRotateLocalMatrixBudget (w : ℕ) : ℕ :=
  (4*(binaryGaussianRatMatrixEntryBudget 2 w+1)+1)+
    (4*(binaryGaussianRatMatrixEntryBudget 2 (binaryRotateLocalMatrixWidth w)+1)+1)+5

attribute [local irreducible] binaryGaussianRatMatrixMultiply

theorem binaryRotateLocalMatrix_spec (U A : Matrix (Fin 2) (Fin 2) BinaryGaussianRat) (w : ℕ) (hw : 0<w)
    (hU : ∀ i j, (U i j).fits w) (hA : ∀ i j, (A i j).fits w) :
    let R := binaryRotateLocalMatrix U A
    let W := binaryRotateLocalMatrixWidth w
    R.1.map BinaryGaussianRat.value=U.map BinaryGaussianRat.value*A.map BinaryGaussianRat.value*(U.map BinaryGaussianRat.value)ᴴ ∧
      (∀ i j, (R.1 i j).fits (19*(W+1))) ∧ R.2≤binaryRotateLocalMatrixBudget w := by
  let R := binaryGaussianRatMatrixMultiply U A
  let S := binaryGaussianRatMatrixMultiply R.1 (binaryGaussianRatMatrixStar U)
  let W := binaryRotateLocalMatrixWidth w
  obtain ⟨hRF,hRe,hRC⟩ := binaryGaussianRatMatrixMultiply_spec U A w hw hU hA
  have hwW : w≤W := Nat.le_add_left ..
  obtain ⟨hSF,hSe,hSC⟩ := binaryGaussianRatMatrixMultiply_spec R.1 (binaryGaussianRatMatrixStar U) W (hw.trans_le hwW)
    (fun i j => BinaryGaussianRat.fits_mono (hRF i j) (Nat.le_add_right ..))
    (binaryGaussianRatMatrixStar_bits U (fun i j => BinaryGaussianRat.fits_mono (hU i j) hwW))
  refine ⟨?_,hSF,?_⟩
  · change S.1.map BinaryGaussianRat.value=_
    exact hSe.trans (by rw [hRe,binaryGaussianRatMatrixStar_exact])
  · exact Nat.add_le_add_right (Nat.add_le_add hRC hSC) _

def binaryPauliMatrix (a : PauliAxis) : Matrix (Fin 2) (Fin 2) BinaryGaussianRat :=
  eagerFiniteMatrix ((gaussianRatPauli a).map binaryEncodeGaussianRat)

theorem binaryPauliMatrix_exact (a : PauliAxis) :
    (binaryPauliMatrix a).map BinaryGaussianRat.value=gaussianRatPauli a := by
  ext i j : 1
  simp [binaryPauliMatrix]

theorem binaryPauliMatrix_fits (a : PauliAxis) (w : ℕ) (hw : 0<w) (i j : Fin 2) :
    (binaryPauliMatrix a i j).fits w := by
  have h : GaussianRatFitsBits 1 (gaussianRatPauli a i j) := by
    cases a <;> fin_cases i <;> fin_cases j <;> constructor <;> unfold RatFitsBits <;> decide
  simpa only [binaryPauliMatrix,eagerFiniteMatrix_apply,Matrix.map_apply] using binaryEncodeGaussianRat_fits (h.mono hw)

def binaryPauliRotation (U : Matrix (Fin 2) (Fin 2) BinaryGaussianRat) (a b : PauliAxis) :
    BinaryRational × ℕ :=
  let Z := binaryRotateLocalMatrix U (binaryPauliMatrix b)
  let R := binaryGaussianRatMatrixMultiply (binaryPauliMatrix a) Z.1
  let T := ((binaryCoreTraceExpression R.1).div (inputConstant 2)).run
  (T.1,Z.2+R.2+T.2+9)

def binaryPauliRotationOperandWidth (w : ℕ) : ℕ := w+19*(binaryRotateLocalMatrixWidth w+1)

def binaryPauliRotationWidth (w : ℕ) : ℕ := 6*(19*(binaryPauliRotationOperandWidth w+1)+3)

def binaryPauliRotationBudget (w : ℕ) : ℕ :=
  binaryRotateLocalMatrixBudget w+(4*(binaryGaussianRatMatrixEntryBudget 2 (binaryPauliRotationOperandWidth w)+1)+1)+
    6*stepBudget (binaryPauliRotationWidth w)+9

attribute [local irreducible] binaryRotateLocalMatrix

theorem binaryPauliRotation_spec (U : Matrix (Fin 2) (Fin 2) BinaryGaussianRat) (a b : PauliAxis)
    (w : ℕ) (hw : 0<w) (hU : ∀ i j, (U i j).fits w) :
    let R := binaryPauliRotation U a b
    R.1.Canonical ∧ R.1.value=rationalPauliRotation (U.map BinaryGaussianRat.value) a b ∧
      RatFitsBits (binaryPauliRotationWidth w) R.1.value ∧ R.2≤binaryPauliRotationBudget w := by
  let Z := binaryRotateLocalMatrix U (binaryPauliMatrix b)
  let R := binaryGaussianRatMatrixMultiply (binaryPauliMatrix a) Z.1
  let E := (binaryCoreTraceExpression R.1).div (inputConstant 2)
  let V := binaryPauliRotationOperandWidth w
  let W := 19*(V+1)+2
  obtain ⟨hZe,hZF,hZC⟩ := binaryRotateLocalMatrix_spec U (binaryPauliMatrix b) w hw hU (binaryPauliMatrix_fits b w hw)
  have hV : 0<V := hw.trans_le (Nat.le_add_right ..)
  obtain ⟨hRF,hRe,hRC⟩ := binaryGaussianRatMatrixMultiply_spec (binaryPauliMatrix a) Z.1 V hV
    (binaryPauliMatrix_fits a V hV) (fun i j => BinaryGaussianRat.fits_mono (hZF i j) (Nat.le_add_left ..))
  have h₂ : RatFitsBits W (2:ℚ) := ratFitsBits_mono (Nat.le_add_left ..) (by norm_num [RatFitsBits])
  have hL : E.literalsBounded W := ⟨⟨⟨(hRF 0 0).1.1,ratFitsBits_mono (Nat.le_add_right ..) (hRF 0 0).1.2⟩,
    ⟨(hRF 1 1).1.1,ratFitsBits_mono (Nat.le_add_right ..) (hRF 1 1).1.2⟩⟩,inputConstant_bound _ _ h₂⟩
  obtain ⟨hc,he,hB,hC⟩ := E.run_spec W 6 hL le_rfl
  refine ⟨hc,he.trans ?_,hB,?_⟩
  · simp only [E,div_value,binaryCoreTraceExpression_value,inputConstant_value]
    rw [show R.1.map BinaryGaussianRat.value=_ from hRe,binaryPauliMatrix_exact,
      show Z.1.map BinaryGaussianRat.value=_ from hZe,binaryPauliMatrix_exact]
    simp only [rationalPauliRotation,mul_assoc]
  · change Z.2+R.2+E.run.2+9≤_
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hZC hRC) hC) 9

def binaryRotatedInteractionExpression {m : ℕ} (H : BinaryXYZChain (m+1))
    (R : PauliAxis → PauliAxis → BinaryRational) (e : Fin m) (r : Fin 9) : BinaryRationalExpression :=
  let ab := responseAxisPairEquiv.symm r
  let S := sumFin fun i : Fin 3 =>
    let k := responseAxisEquiv.symm i
    ((word (H.exchange e k)).mul (word (R ab.1 k))).mul (word (R ab.2 k))
  (inputConstant (-1)).max ((inputConstant 1).min S)

theorem binaryRotatedInteractionExpression_spec {m : ℕ} (H : BinaryXYZChain (m+1))
    (R : PauliAxis → PauliAxis → BinaryRational) (e : Fin m) (r : Fin 9) (w : ℕ)
    (hw : 0<w) (hH : H.coefficientsFit w) (hR : ∀ a b, (R a b).Canonical ∧ RatFitsBits w (R a b).value) :
    let E := binaryRotatedInteractionExpression H R e r
    E.run.1.Canonical ∧ E.run.1.value=
      max (-1) (min 1 (∑ k : PauliAxis, (H.exchange e k).value*(R (responseAxisPairEquiv.symm r).1 k).value*
        (R (responseAxisPairEquiv.symm r).2 k).value)) ∧
      RatFitsBits (100*(w+1)) E.run.1.value ∧ E.run.2≤100*stepBudget (100*(w+1)) := by
  intro E
  let ab := responseAxisPairEquiv.symm r
  let f (k : PauliAxis) := ((word (H.exchange e k)).mul (word (R ab.1 k))).mul (word (R ab.2 k))
  let S := sumFin fun i : Fin 3 => f (responseAxisEquiv.symm i)
  have h₁ := inputConstant_bound 1 w (ratFitsBits_mono hw (by unfold RatFitsBits; decide : RatFitsBits 1 (1:ℚ)))
  have hNegOne := inputConstant_bound (-1) w (ratFitsBits_mono hw (by unfold RatFitsBits; decide : RatFitsBits 1 (-1:ℚ)))
  have hL : E.literalsBounded w := max_bounded _ _ hNegOne (min_bounded _ _ h₁
    (sumFin_bounded _ w hw (fun i => ⟨⟨hH.1 e _,hR ab.1 _⟩,hR ab.2 _⟩)))
  have hS : S.size≤19 := sumFin_size_le _ 5 (fun _ => le_rfl)
  have hSize : E.size≤100 := by
    change ((inputConstant (-1)).max ((inputConstant 1).min S)).size≤100
    rw [max_size,min_size]
    change 2*1+2*(2*1+2*S.size+3)+3≤100
    omega
  obtain ⟨hc,he,hB,hC⟩ := E.run_spec w 100 hL hSize
  refine ⟨hc,he.trans ?_,hB,hC⟩
  simp only [E,binaryRotatedInteractionExpression,max_value,min_value,inputConstant_value,sumFin_value,mul_value,word_value]
  congr 2

def binaryRotatedBackground {m : ℕ} (H : BinaryXYZChain (m+1)) (U : Matrix (Fin 2) (Fin 2) BinaryGaussianRat) :
    ((Fin m → Fin 9 → BinaryRational) × (Fin (m+1) → Matrix (Fin 2) (Fin 2) BinaryGaussianRat)) × ℕ :=
  let R := eagerFiniteMatrix (Matrix.of fun a b => binaryPauliRotation U (responseAxisEquiv.symm a) (responseAxisEquiv.symm b))
  let r (a b : PauliAxis) := (R (responseAxisEquiv a) (responseAxisEquiv b)).1
  let J := eagerFiniteMatrix (Matrix.of fun i j => (binaryRotatedInteractionExpression H r i j).run)
  let K := eagerFiniteVector fun i => binaryRotateLocalMatrix U (binaryReferenceXYZLocalTerms H i)
  ((fun i j => (J i j).1,fun i => (K i).1),
    (∑ a, ∑ b, (R a b).2)+(∑ i, ∑ j, (J i j).2)+(∑ i, (K i).2)+20*(m+1))

def binaryRotatedBackgroundWidth (w : ℕ) : ℕ :=
  100*(w+binaryPauliRotationWidth w+1)+19*(binaryRotateLocalMatrixWidth w+1)

def binaryRotatedBackgroundBudget (m w : ℕ) : ℕ :=
  9*binaryPauliRotationBudget w+(m*9)*(100*stepBudget (100*(w+binaryPauliRotationWidth w+1)))+
    (m+1)*binaryRotateLocalMatrixBudget w+20*(m+1)

attribute [local irreducible] binaryPauliRotation binaryRotatedInteractionExpression

theorem binaryRotatedBackground_spec {m : ℕ} (H : BinaryXYZChain (m+1)) (U : Matrix (Fin 2) (Fin 2) BinaryGaussianRat)
    (w : ℕ) (hw : 0<w) (hH : H.coefficientsFit w) (hU : ∀ i j, (U i j).fits w) :
    let R := binaryRotatedBackground H U
    let W := binaryRotatedBackgroundWidth w
    (∀ e i, (R.1.1 e i).Canonical ∧ RatFitsBits W (R.1.1 e i).value ∧
      (R.1.1 e i).value=referenceRotatedInteractionsRat H.value (U.map BinaryGaussianRat.value) e i) ∧
    (∀ i, (∀ a b, (R.1.2 i a b).fits W) ∧
      (R.1.2 i).map BinaryGaussianRat.value=referenceRotatedLocalTermsRat H.value (U.map BinaryGaussianRat.value) i) ∧
    R.2≤binaryRotatedBackgroundBudget m w := by
  intro Out W
  let R := Matrix.of fun a b => binaryPauliRotation U (responseAxisEquiv.symm a) (responseAxisEquiv.symm b)
  let r (a b : PauliAxis) := (R (responseAxisEquiv a) (responseAxisEquiv b)).1
  let J (i : Fin m) (j : Fin 9) := (binaryRotatedInteractionExpression H r i j).run
  let K (i : Fin (m+1)) := binaryRotateLocalMatrix U (binaryReferenceXYZLocalTerms H i)
  let V := w+binaryPauliRotationWidth w
  have hR (a b : Fin 3) := binaryPauliRotation_spec U (responseAxisEquiv.symm a) (responseAxisEquiv.symm b) w hw hU
  have hR' (a b) : (r a b).Canonical ∧ RatFitsBits V (r a b).value := by
    simp only [r,R,Matrix.of_apply,Equiv.symm_apply_apply]
    have h := binaryPauliRotation_spec U a b w hw hU
    exact ⟨h.1,ratFitsBits_mono (Nat.le_add_left ..) h.2.2.1⟩
  have hr (a b) : (r a b).value=rationalPauliRotation (U.map BinaryGaussianRat.value) a b := by
    simpa only [r,R,Matrix.of_apply,Equiv.symm_apply_apply] using
      (binaryPauliRotation_spec U a b w hw hU).2.1
  have hWV : w≤V := Nat.le_add_right ..
  have hHV : H.coefficientsFit V :=
    ⟨fun i a => ⟨(hH.1 i a).1,ratFitsBits_mono hWV (hH.1 i a).2⟩,fun i a => ⟨(hH.2 i a).1,ratFitsBits_mono hWV (hH.2 i a).2⟩⟩
  have hJ (i j) := binaryRotatedInteractionExpression_spec H r i j V (hw.trans_le hWV)
    hHV hR'
  have hK (i) := binaryRotateLocalMatrix_spec U (binaryReferenceXYZLocalTerms H i) w hw hU
    (binaryReferenceXYZLocalTerms_spec H hw hH i).1
  simp only [Out,binaryRotatedBackground,eagerFiniteMatrix_apply,Matrix.of_apply,eagerFiniteVector_eq]
  refine ⟨fun i j => ⟨(hJ i j).1,ratFitsBits_mono (Nat.le_add_right ..) (hJ i j).2.2.1,?_⟩,
    fun i => ⟨fun a b => BinaryGaussianRat.fits_mono ((hK i).2.1 a b) (Nat.le_add_left ..),?_⟩,?_⟩
  · have h : (J i j).1.value=_ := (hJ i j).2.1
    change (J i j).1.value=_
    simpa only [hr,referenceRotatedInteractionsRat,BinaryXYZChain.value] using h
  · have h : (K i).1.map BinaryGaussianRat.value=_ := (hK i).1
    rw [(binaryReferenceXYZLocalTerms_spec H hw hH i).2] at h
    exact h
  · have hRrow (a : Fin 3) : (∑ b : Fin 3, (R a b).2)≤3*binaryPauliRotationBudget w := by
      calc
        _ ≤ ∑ _ : Fin 3, binaryPauliRotationBudget w := Finset.sum_le_sum (fun b _ => by
          simpa only [R,Matrix.of_apply] using (hR a b).2.2.2)
        _ = _ := by simp
    have hRC : (∑ a : Fin 3, ∑ b : Fin 3, (R a b).2)≤9*binaryPauliRotationBudget w := by
      calc
        _ ≤ ∑ _ : Fin 3, 3*binaryPauliRotationBudget w := Finset.sum_le_sum (fun a _ => hRrow a)
        _ = _ := by simp [← Nat.mul_assoc]
    let jPrice := 100*stepBudget (100*(V+1))
    have hJrow (i : Fin m) : (∑ j : Fin 9, (J i j).2)≤9*jPrice := by
      calc
        _ ≤ ∑ _ : Fin 9, jPrice := Finset.sum_le_sum (fun j _ => (hJ i j).2.2.2)
        _ = _ := by simp
    have hJC : (∑ i, ∑ j : Fin 9, (J i j).2)≤(m*9)*jPrice := by
      calc
        _ ≤ ∑ _ : Fin m, 9*jPrice := Finset.sum_le_sum (fun i _ => hJrow i)
        _ = _ := by simp [Nat.mul_assoc]
    have hKC : (∑ i, (K i).2)≤(m+1)*binaryRotateLocalMatrixBudget w := by
      calc
        _ ≤ ∑ _ : Fin (m+1), binaryRotateLocalMatrixBudget w := Finset.sum_le_sum (fun i _ => (hK i).2.2)
        _ = _ := by simp
    change (∑ a : Fin 3, ∑ b : Fin 3, (R a b).2)+(∑ i, ∑ j : Fin 9, (J i j).2)+(∑ i, (K i).2)+20*(m+1)≤_
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hRC hJC) hKC) _

end QMA1D

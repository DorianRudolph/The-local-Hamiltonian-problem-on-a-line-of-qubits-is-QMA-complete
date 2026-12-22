import QMA1D.BinaryLongitudinalXYZ

/-! Polynomial resource bound for preparing and compiling the rotated longitudinal chain. -/

namespace QMA1D

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

attribute [local irreducible] binaryPartIICompileXYZLongitudinal

theorem binaryPartIICompileXYZLongitudinalBudget_polynomial {ι : Type*} {input m Crot prot C p₀ p w : ι → ℕ}
    (a b c d e A D : ℕ) (hm : PolynomialResourceBound input m) (hCr : PolynomialResourceBound input Crot)
    (hPr : PolynomialResourceBound input prot) (hC : PolynomialResourceBound input C)
    (hp₀ : PolynomialResourceBound input p₀) (hp : PolynomialResourceBound input p) (hw : PolynomialResourceBound input w) :
    PolynomialResourceBound input (fun i => binaryPartIICompileXYZLongitudinalBudget a b c d e A D
      (m i) (Crot i) (prot i) (C i) (p₀ i) (p i) (w i)) := by
  have hU := binaryCoreAxisRotationBudget_polynomial a b c d e hCr hp
  let v (i : ι) := w i+2*binaryCoreAxisRotationWidth (binaryCoreAxisCoordinateWidth c d (p i)) (Crot i) (p i)
  let r (i : ι) := w i+m i+Crot i+13
  have hV : PolynomialResourceBound input v := by
    simp only [v,binaryCoreAxisRotationWidth,binaryCoreAxisRotationOperandWidth,binaryCoreAxisCoordinateWidth,
      binaryCoreAxisInputWidth,binaryGaussianRatPullbackWidth,responseCoreBasisBitBound]
    solve_polynomial_resource
  have hRest : PolynomialResourceBound input (fun i =>
      binaryRotatedBackgroundBudget (m i) (v i)+4*BinaryRationalExpression.stepBudget (4*(r i+1))+m i+Crot i+prot i+9) := by
    simp only [r,binaryRotatedBackgroundBudget,binaryPauliRotationBudget,binaryPauliRotationWidth,binaryPauliRotationOperandWidth,
      binaryRotateLocalMatrixBudget,binaryRotateLocalMatrixWidth,binaryGaussianRatMatrixEntryBudget,BinaryRationalExpression.stepBudget,
      rationalInstructionBudget,binaryRationalNormalizeBudget]
    solve_polynomial_resource
  have hInit : PolynomialResourceBound input (fun i => 9*BinaryRationalExpression.stepBudget (9*(r i+1))+9*(r i+1)+1) := by
    simp only [r,BinaryRationalExpression.stepBudget,rationalInstructionBudget,binaryRationalNormalizeBudget]
    solve_polynomial_resource
  have hOut : PolynomialResourceBound input (fun i =>
      A*(m i+(w i+binaryLongitudinalPreparationWidth c d (m i) (Crot i) (p i) (w i))+C i+p₀ i+1)^D) := by
    change PolynomialResourceBound input (fun i =>
      A*(m i+(w i+(4*(r i+1)+binaryRotatedBackgroundWidth (v i)))+C i+p₀ i+1)^D)
    simp only [r,binaryRotatedBackgroundWidth,binaryPauliRotationWidth,binaryPauliRotationOperandWidth,binaryRotateLocalMatrixWidth]
    solve_polynomial_resource
  simpa only [binaryPartIICompileXYZLongitudinalBudget,binaryLongitudinalPreparationBudget,r,v,Nat.add_assoc] using
    ((((hInit.add hU).add hRest).add hOut).add (PolynomialResourceBound.constant input 1))

structure LongitudinalCompilerSize where
  edges : ℕ
  width : ℕ
  rotationBound : ℕ
  rotationMinimum : ℕ
  coefficientBound : ℕ
  coefficientMinimum : ℕ
  rotationBits : ℕ
  rotationBits_le : rotationBits≤rotationMinimum+9*(width+edges+rotationBound+14)

def LongitudinalCompilerSize.measure (x : LongitudinalCompilerSize) : ℕ :=
  x.edges+x.width+x.rotationBound+x.rotationMinimum+x.coefficientBound+x.coefficientMinimum

theorem binaryPartIICompileXYZLongitudinal_polynomial_work :
    ∃ a d : ℕ, ∀ {m : ℕ} (positiveZ : Bool) (Crot prot C p₀ w : ℕ)
      (k g : BinaryRational) (H : BinaryXYZChain (m+1)) (u : Fin (m+1) → BinaryRational),
    (k.Canonical ∧ RatFitsBits w k.value) → (g.Canonical ∧ RatFitsBits w g.value) →
    H.coefficientsFit w → (∀ i, (u i).Canonical ∧ RatFitsBits w (u i).value) →
    let R := binaryPartIICompileXYZLongitudinal positiveZ Crot prot C p₀ k g H u
    let W := a*(m+w+Crot+prot+C+p₀+1)^d
    R.2≤W ∧ RatFitsBits W R.1.2.value := by
  obtain ⟨a,b,c,d,e,A,D,h⟩ := binaryPartIICompileXYZLongitudinal_spec
  let input := LongitudinalCompilerSize.measure
  let m := LongitudinalCompilerSize.edges
  let w := LongitudinalCompilerSize.width
  let Q := LongitudinalCompilerSize.rotationBound
  let q := LongitudinalCompilerSize.rotationMinimum
  let C := LongitudinalCompilerSize.coefficientBound
  let p₀ := LongitudinalCompilerSize.coefficientMinimum
  let p := LongitudinalCompilerSize.rotationBits
  have hm : PolynomialResourceBound input m := PolynomialResourceBound.linear 1 (by intro i; unfold input m LongitudinalCompilerSize.measure; omega)
  have hw : PolynomialResourceBound input w := PolynomialResourceBound.linear 1 (by intro i; unfold input w LongitudinalCompilerSize.measure; omega)
  have hQ : PolynomialResourceBound input Q := PolynomialResourceBound.linear 1 (by intro i; unfold input Q LongitudinalCompilerSize.measure; omega)
  have hq : PolynomialResourceBound input q := PolynomialResourceBound.linear 1 (by intro i; unfold input q LongitudinalCompilerSize.measure; omega)
  have hC : PolynomialResourceBound input C := PolynomialResourceBound.linear 1 (by intro i; unfold input C LongitudinalCompilerSize.measure; omega)
  have hp₀ : PolynomialResourceBound input p₀ := PolynomialResourceBound.linear 1 (by intro i; unfold input p₀ LongitudinalCompilerSize.measure; omega)
  have hp' : PolynomialResourceBound input (fun i => q i+9*(w i+m i+Q i+14)) := by solve_polynomial_resource
  have hp : PolynomialResourceBound input p := hp'.of_le LongitudinalCompilerSize.rotationBits_le
  obtain ⟨j,l,hCost⟩ := binaryPartIICompileXYZLongitudinalBudget_polynomial a b c d e A D hm hQ hq hC hp₀ hp hw
  refine ⟨j,l,?_⟩
  intro m positiveZ Crot prot C p₀ w k g H u hk hg hH hu R W
  obtain ⟨_,_,_,_,_,_,hS,hp,hB⟩ := h positiveZ Crot prot C p₀ w k g H u hk hg hH hu
  let r := sufficientDyadicBits prot (partIILongitudinalBackgroundTol g.value m Crot)
  let i : LongitudinalCompilerSize := ⟨m,w,Crot,prot,C,p₀,r,hp⟩
  have hB' : binaryPartIICompileXYZLongitudinalBudget a b c d e A D m Crot prot C p₀ r w≤W := hCost i
  have hS' : A*(m+(w+binaryLongitudinalPreparationWidth c d m Crot r w)+C+p₀+1)^D≤
      binaryPartIICompileXYZLongitudinalBudget a b c d e A D m Crot prot C p₀ r w := by
    exact (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  exact ⟨hB.trans hB',ratFitsBits_mono (hS'.trans hB') hS⟩

end QMA1D

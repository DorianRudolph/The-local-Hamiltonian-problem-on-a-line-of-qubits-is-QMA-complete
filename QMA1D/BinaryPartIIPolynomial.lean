import QMA1D.BinaryPartIICompiler

/-! Polynomial total charged work for the Part II field compiler. -/

namespace QMA1D

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure PartIIResourceSizes where
  edges : ℕ
  inputWidth : ℕ
  calibrationConstant : ℕ
  minimumPrecision : ℕ
  internalBits : ℕ
  outputBits : ℕ
  internalBound : internalBits≤minimumPrecision+24*(binaryPartIIPrecisionWidth (inputWidth+edges+calibrationConstant+91)+1)
  outputBound : outputBits≤85*(inputWidth+edges+calibrationConstant+91+1)

def PartIIResourceSizes.inputMeasure (x : PartIIResourceSizes) : ℕ :=
  x.edges+x.inputWidth+x.calibrationConstant+x.minimumPrecision

def binaryPartIIComputeBudget (B G : ℕ → ℕ) (L S E : ℕ → ℕ → ℕ) (x : PartIIResourceSizes) : ℕ :=
  let m := x.edges
  let w := x.inputWidth
  let p := x.internalBits
  let b := x.outputBits
  let W := w+m+x.calibrationConstant+91
  binaryPartIIPrecisionBudget m x.calibrationConstant x.minimumPrecision W+B p+G p+
    (m+1)*(S p w+1)+m*(E p w+1)+binaryReferenceProgramAssemblyBudget m (L p w)+
    binaryReferenceScaledEmissionBudget m p b (binaryPartIIComputeWidth W (L p w) m)+
    6*referenceChainLength m+1

theorem binaryPartIIComputeBudget_polynomial (B G : ℕ → ℕ) (L S E : ℕ → ℕ → ℕ)
    (h : PolynomialReferenceProgramBudget B G L S E) :
    PolynomialResourceBound PartIIResourceSizes.inputMeasure (binaryPartIIComputeBudget B G L S E) := by
  let input := PartIIResourceSizes.inputMeasure
  let m := PartIIResourceSizes.edges
  let w := PartIIResourceSizes.inputWidth
  let c := PartIIResourceSizes.calibrationConstant
  let p₀ := PartIIResourceSizes.minimumPrecision
  let p := PartIIResourceSizes.internalBits
  let b := PartIIResourceSizes.outputBits
  let W (i : PartIIResourceSizes) := w i+m i+c i+91
  have hm : PolynomialResourceBound input m := PolynomialResourceBound.linear 1 (by intro i; unfold input m PartIIResourceSizes.inputMeasure; omega)
  have hw : PolynomialResourceBound input w := PolynomialResourceBound.linear 1 (by intro i; unfold input w PartIIResourceSizes.inputMeasure; omega)
  have hc : PolynomialResourceBound input c := PolynomialResourceBound.linear 1 (by intro i; unfold input c PartIIResourceSizes.inputMeasure; omega)
  have hp₀ : PolynomialResourceBound input p₀ := PolynomialResourceBound.linear 1 (by intro i; unfold input p₀ PartIIResourceSizes.inputMeasure; omega)
  have hW : PolynomialResourceBound input W := by
    unfold W
    solve_polynomial_resource
  have hpUpper : PolynomialResourceBound input (fun i => p₀ i+24*(binaryPartIIPrecisionWidth (W i)+1)) := by
    simp only [binaryPartIIPrecisionWidth]
    solve_polynomial_resource
  have hbUpper : PolynomialResourceBound input (fun i => 85*(W i+1)) := by solve_polynomial_resource
  have hp : PolynomialResourceBound input p := hpUpper.of_le PartIIResourceSizes.internalBound
  have hb : PolynomialResourceBound input b := hbUpper.of_le PartIIResourceSizes.outputBound
  let k := PolynomialResourceBound.constant input
  obtain ⟨hB,hG,hL,hS,hE⟩ := h
  have hB' := PolynomialResourceBound.comp p hB hp (fun _ => le_rfl)
  have hG' := PolynomialResourceBound.comp p hG hp (fun _ => le_rfl)
  have hL' := PolynomialResourceBound.comp (fun i => (p i,w i)) hL (hp.add hw) (fun _ => le_rfl)
  have hS' := PolynomialResourceBound.comp (fun i => (p i,w i)) hS (hp.add hw) (fun _ => le_rfl)
  have hE' := PolynomialResourceBound.comp (fun i => (p i,w i)) hE (hp.add hw) (fun _ => le_rfl)
  let V (i : PartIIResourceSizes) := L (p i) (w i)
  have hV : PolynomialResourceBound input V := hL'
  have hSetup : PolynomialResourceBound input (fun i => binaryPartIIPrecisionBudget (m i) (c i) (p₀ i) (W i)) := by
    simp only [binaryPartIIPrecisionBudget,binaryPartIIPrecisionWidth,BinaryRationalExpression.stepBudget,
      rationalInstructionBudget,binaryRationalNormalizeBudget]
    solve_polynomial_resource
  have hAsm : PolynomialResourceBound input (fun i => binaryReferenceProgramAssemblyBudget (m i) (V i)) := by
    simp only [binaryReferenceProgramAssemblyBudget,referenceChainLength,BinaryRationalExpression.stepBudget,
      rationalInstructionBudget,binaryRationalNormalizeBudget]
    solve_polynomial_resource
  have hEmission : PolynomialResourceBound input (fun i =>
      binaryReferenceScaledEmissionBudget (m i) (p i) (b i) (binaryPartIIComputeWidth (W i) (V i) (m i))) := by
    simp only [binaryReferenceScaledEmissionBudget,binaryPartIIComputeWidth,binaryReferenceProgramOutputWidth,
      binaryCoreBisectionBudget,binaryReferenceOutputFieldBudget,referenceChainLength,BinaryRationalExpression.stepBudget,
      rationalInstructionBudget,binaryRationalNormalizeBudget]
    solve_polynomial_resource
  have hWrite : PolynomialResourceBound input (fun i => 6*referenceChainLength (m i)) := by
    simp only [referenceChainLength]
    solve_polynomial_resource
  exact (((((((hSetup.add hB').add hG').add ((hm.add (k 1)).mul (hS'.add (k 1)))).add
    (hm.mul (hE'.add (k 1)))).add hAsm).add hEmission).add hWrite).add (k 1)

theorem binaryPartIICompute_polynomial_work :
    ∃ a d : ℕ, ∀ {m : ℕ} (C p₀ w : ℕ) (c g : BinaryRational) (J : Fin m → Fin 9 → BinaryRational)
      (K : Fin (m+1) → Matrix (Fin 2) (Fin 2) BinaryGaussianRat),
    (c.Canonical ∧ RatFitsBits w c.value) → (g.Canonical ∧ RatFitsBits w g.value) →
    (∀ e i, (J e i).Canonical ∧ RatFitsBits w (J e i).value) →
    (∀ i a b, (K i a b).fits w) →
    (binaryPartIICompute C p₀ c g J K).2≤a*(m+w+C+p₀+1)^d := by
  obtain ⟨B,G,L,S,E,hPoly,h⟩ := binaryPartIICompute_spec
  obtain ⟨a,d,hCost⟩ := binaryPartIIComputeBudget_polynomial B G L S E hPoly
  refine ⟨a,d,?_⟩
  intro m C p₀ w c g J K hc hg hJ hK
  obtain ⟨_,_,_,_,_,_,_,hp,hb,hbnd⟩ := h C p₀ w c g J K hc hg hJ hK
  let x : PartIIResourceSizes := ⟨m,w,C,p₀,partIIComputationBits c.value g.value m C p₀,partIIOutputGrid c.value g.value m,hp,hb⟩
  exact (show (binaryPartIICompute C p₀ c g J K).2≤binaryPartIIComputeBudget B G L S E x from hbnd).trans (hCost x)

theorem binaryPartIICompute_shiftPolynomialWidth :
    ∃ a d : ℕ, ∀ {m : ℕ} (C p₀ w : ℕ) (c g : BinaryRational) (J : Fin m → Fin 9 → BinaryRational)
      (K : Fin (m+1) → Matrix (Fin 2) (Fin 2) BinaryGaussianRat),
    (c.Canonical ∧ RatFitsBits w c.value) → (g.Canonical ∧ RatFitsBits w g.value) →
    (∀ e i, (J e i).Canonical ∧ RatFitsBits w (J e i).value) →
    (∀ i a b, (K i a b).fits w) →
    RatFitsBits (a*(m+w+C+p₀+1)^d) (binaryPartIICompute C p₀ c g J K).1.2.value := by
  obtain ⟨B,G,L,S,E,hPoly,h⟩ := binaryPartIICompute_spec
  let input := PartIIResourceSizes.inputMeasure
  let m := PartIIResourceSizes.edges
  let w := PartIIResourceSizes.inputWidth
  let p := PartIIResourceSizes.internalBits
  let b := PartIIResourceSizes.outputBits
  let W (i : PartIIResourceSizes) := w i+m i+i.calibrationConstant+91
  let V (i : PartIIResourceSizes) := L (p i) (w i)
  have hm : PolynomialResourceBound input m := PolynomialResourceBound.linear 1 (by intro i; unfold input m PartIIResourceSizes.inputMeasure; omega)
  have hw : PolynomialResourceBound input w := PolynomialResourceBound.linear 1 (by intro i; unfold input w PartIIResourceSizes.inputMeasure; omega)
  let base := PartIIResourceSizes.minimumPrecision
  have hBase : PolynomialResourceBound input base := PolynomialResourceBound.linear 1 (by
    intro i; unfold input base PartIIResourceSizes.inputMeasure; omega)
  have hW : PolynomialResourceBound input W := PolynomialResourceBound.linear 92 (by
    intro i; unfold W input w m PartIIResourceSizes.inputMeasure; omega)
  have hpUpper : PolynomialResourceBound input (fun i => base i+24*(binaryPartIIPrecisionWidth (W i)+1)) := by
    simp only [binaryPartIIPrecisionWidth]
    solve_polynomial_resource
  have hbUpper : PolynomialResourceBound input (fun i => 85*(W i+1)) := by solve_polynomial_resource
  have hp : PolynomialResourceBound input p := hpUpper.of_le PartIIResourceSizes.internalBound
  have hb : PolynomialResourceBound input b := hbUpper.of_le PartIIResourceSizes.outputBound
  have hV : PolynomialResourceBound input V :=
    PolynomialResourceBound.comp (fun i => (p i,w i)) hPoly.2.2.1 (hp.add hw) (fun _ => le_rfl)
  have hWidth : PolynomialResourceBound input
      (fun i => 21*(binaryPartIIComputeWidth (W i) (V i) (m i)+p i+5)+3*b i+5) := by
    simp only [binaryPartIIComputeWidth,binaryReferenceProgramOutputWidth]
    solve_polynomial_resource
  obtain ⟨a,d,hB⟩ := hWidth
  refine ⟨a,d,?_⟩
  intro m C p₀ w c g J K hc hg hJ hK
  obtain ⟨_,_,_,_,_,_,hS,hp,hb,_⟩ := h C p₀ w c g J K hc hg hJ hK
  let x : PartIIResourceSizes := ⟨m,w,C,p₀,partIIComputationBits c.value g.value m C p₀,partIIOutputGrid c.value g.value m,hp,hb⟩
  exact ratFitsBits_mono (hB x) hS

end QMA1D

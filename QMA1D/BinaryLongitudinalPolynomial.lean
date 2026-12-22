import QMA1D.BinaryLongitudinalCompiler

/-! Polynomial total charged work and offset width for the longitudinal field compiler. -/

namespace QMA1D

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def binaryLongitudinalParameters (L : ℕ → ℕ → ℕ) (c d : ℕ) (i : PartIIResourceSizes) : ℕ × ℕ :=
  let m := i.edges
  let w := i.inputWidth
  let p := i.internalBits
  let W := w+m+i.calibrationConstant+91
  let X := w+binaryReferenceProgramOutputWidth m (L p w)
  let Y := binaryLongitudinalUpdateWidth c d p m X
  (X,binaryPartIILongitudinalOperandWidth W (X+Y))

def binaryLongitudinalComputeBound (B G : ℕ → ℕ) (L S E : ℕ → ℕ → ℕ) (a b c d e : ℕ)
    (i : PartIIResourceSizes) : ℕ :=
  let m := i.edges
  let w := i.inputWidth
  let p := i.internalBits
  let bits := i.outputBits
  let W := w+m+i.calibrationConstant+91
  let (X,Z) := binaryLongitudinalParameters L c d i
  binaryPartIIPrecisionBudget m i.calibrationConstant i.minimumPrecision W+B p+G p+
    (m+1)*(S p w+1)+m*(E p w+1)+binaryReferenceProgramAssemblyBudget m (L p w)+
    binaryLongitudinalUpdateBudget a b c d e p m X+binaryReferenceScaledEmissionBudget m p bits Z+
    6*referenceChainLength m+1+ (21*(Z+p+5)+3*bits+5)

theorem binaryLongitudinalComputeBound_polynomial (B G : ℕ → ℕ) (L S E : ℕ → ℕ → ℕ) (a b c d e : ℕ)
    (h : PolynomialReferenceProgramBudget B G L S E) :
    PolynomialResourceBound PartIIResourceSizes.inputMeasure (binaryLongitudinalComputeBound B G L S E a b c d e) := by
  let input := PartIIResourceSizes.inputMeasure
  let m := PartIIResourceSizes.edges
  let w := PartIIResourceSizes.inputWidth
  let C := PartIIResourceSizes.calibrationConstant
  let p₀ := PartIIResourceSizes.minimumPrecision
  let p := PartIIResourceSizes.internalBits
  let bits := PartIIResourceSizes.outputBits
  let W (i : PartIIResourceSizes) := w i+m i+C i+91
  let v (i : PartIIResourceSizes) := L (p i) (w i)
  let X (i : PartIIResourceSizes) := (binaryLongitudinalParameters L c d i).1
  let Z (i : PartIIResourceSizes) := (binaryLongitudinalParameters L c d i).2
  have hm : PolynomialResourceBound input m := PolynomialResourceBound.linear 1 (by intro i; unfold input m PartIIResourceSizes.inputMeasure; omega)
  have hw : PolynomialResourceBound input w := PolynomialResourceBound.linear 1 (by intro i; unfold input w PartIIResourceSizes.inputMeasure; omega)
  have hC : PolynomialResourceBound input C := PolynomialResourceBound.linear 1 (by intro i; unfold input C PartIIResourceSizes.inputMeasure; omega)
  have hp₀ : PolynomialResourceBound input p₀ := PolynomialResourceBound.linear 1 (by intro i; unfold input p₀ PartIIResourceSizes.inputMeasure; omega)
  have hW : PolynomialResourceBound input W := by unfold W; solve_polynomial_resource
  have hpB : PolynomialResourceBound input (fun i => p₀ i+24*(binaryPartIIPrecisionWidth (W i)+1)) := by
    simp only [binaryPartIIPrecisionWidth]
    solve_polynomial_resource
  have hbB : PolynomialResourceBound input (fun i => 85*(W i+1)) := by solve_polynomial_resource
  have hp : PolynomialResourceBound input p := hpB.of_le PartIIResourceSizes.internalBound
  have hb : PolynomialResourceBound input bits := hbB.of_le PartIIResourceSizes.outputBound
  have hv : PolynomialResourceBound input v :=
    PolynomialResourceBound.comp (fun i => (p i,w i)) h.2.2.1 (hp.add hw) (fun _ => le_rfl)
  have hX : PolynomialResourceBound input X := by
    change PolynomialResourceBound input (fun i => w i+binaryReferenceProgramOutputWidth (m i) (v i))
    simp only [binaryReferenceProgramOutputWidth]
    solve_polynomial_resource
  have hZ : PolynomialResourceBound input Z := by
    change PolynomialResourceBound input (fun i => binaryPartIILongitudinalOperandWidth (W i)
      (X i+binaryLongitudinalUpdateWidth c d (p i) (m i) (X i)))
    simp only [binaryPartIILongitudinalOperandWidth,binaryLongitudinalUpdateWidth,binaryLongitudinalUpdateOperandWidth,
      binaryCoreAxisCoordinateWidth,binaryCoreAxisInputWidth,binaryGaussianRatPullbackWidth,responseCoreBasisBitBound]
    solve_polynomial_resource
  have hBase := binaryPartIIComputeBudget_polynomial B G L S E h
  have hU := binaryLongitudinalUpdateBudget_polynomial a b c d e hp hm hX
  have hEmission : PolynomialResourceBound input (fun i => binaryReferenceScaledEmissionBudget (m i) (p i) (bits i) (Z i)) := by
    simp only [binaryReferenceScaledEmissionBudget,binaryCoreBisectionBudget,binaryReferenceOutputFieldBudget,
      referenceChainLength,BinaryRationalExpression.stepBudget,rationalInstructionBudget,binaryRationalNormalizeBudget]
    solve_polynomial_resource
  have hShift : PolynomialResourceBound input (fun i => 21*(Z i+p i+5)+3*bits i+5) := by solve_polynomial_resource
  apply (((hBase.add hU).add hEmission).add hShift).of_le
  intro i
  let u := binaryLongitudinalUpdateBudget a b c d e (p i) (m i) (X i)
  let s := binaryReferenceScaledEmissionBudget (m i) (p i) (bits i) (Z i)
  let t := 21*(Z i+p i+5)+3*bits i+5
  let Base := binaryPartIIPrecisionBudget (m i) (C i) (p₀ i) (W i)+B (p i)+G (p i)+
    (m i+1)*(S (p i) (w i)+1)+m i*(E (p i) (w i)+1)+binaryReferenceProgramAssemblyBudget (m i) (v i)
  let bill := binaryReferenceScaledEmissionBudget (m i) (p i) (bits i) (binaryPartIIComputeWidth (W i) (v i) (m i))
  change Base+u+s+6*referenceChainLength (m i)+1+t≤Base+bill+6*referenceChainLength (m i)+1+u+s+t
  omega

theorem binaryPartIILongitudinalCompute_polynomial :
    ∃ a d : ℕ, ∀ {m : ℕ} (C p₀ w : ℕ) (c g : BinaryRational) (J : Fin m → Fin 9 → BinaryRational)
      (K : Fin (m+1) → Matrix (Fin 2) (Fin 2) BinaryGaussianRat) (u : Fin (m+1) → BinaryRational),
    (c.Canonical ∧ RatFitsBits w c.value) → (g.Canonical ∧ RatFitsBits w g.value) →
    (∀ i j, (J i j).Canonical ∧ RatFitsBits w (J i j).value) →
    (∀ i a b, (K i a b).fits w) → (∀ i, (u i).Canonical ∧ RatFitsBits w (u i).value) →
    let R := binaryPartIILongitudinalCompute C p₀ c g J K u
    let W := a*(m+w+C+p₀+1)^d
    R.2≤W ∧ RatFitsBits W R.1.2.value := by
  obtain ⟨B,G,L,S,E,a,b,c,d,e,hPoly,h⟩ := binaryPartIILongitudinalCompute_spec
  obtain ⟨j,k,hCost⟩ := binaryLongitudinalComputeBound_polynomial B G L S E a b c d e hPoly
  refine ⟨j,k,?_⟩
  intro m C p₀ w u g J K v hc hg hJ hK hv R W
  obtain ⟨_,_,_,_,_,_,hS,hp,hb,hbnd⟩ := h C p₀ w u g J K v hc hg hJ hK hv
  let p := partIIComputationBits u.value g.value m C p₀
  let b' := partIIOutputGrid u.value g.value m
  let x : PartIIResourceSizes := ⟨m,w,C,p₀,p,b',hp,hb⟩
  let Z := (binaryLongitudinalParameters L c d x).2
  let t := 21*(Z+p+5)+3*b'+5
  have hT : RatFitsBits t R.1.2.value := hS
  have hVal : t≤binaryLongitudinalComputeBound B G L S E a b c d e x := Nat.le_add_left ..
  have hbnd' : R.2≤binaryLongitudinalComputeBound B G L S E a b c d e x :=
    hbnd.trans (Nat.le_add_right ..)
  exact ⟨hbnd'.trans (hCost x),ratFitsBits_mono (hVal.trans (hCost x)) hT⟩

end QMA1D

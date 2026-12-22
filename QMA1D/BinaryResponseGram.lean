import QMA1D.BinaryResponseInverse
import QMA1D.BinaryCoreBasis

/-! Charged construction of all 24 by 24 rational response Gram entries. -/

namespace QMA1D

open Matrix BinaryRationalExpression

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def binaryResponseGramFromBasis (b bits : ℕ) (W : Matrix (Fin 8) (Fin 2) BinaryGaussianRat) :
    Matrix (Fin 24) (Fin 24) BinaryGaussianRat × ℕ :=
  let C := binaryPackGaussianRect W
  let B := binaryResponseIntegerSource C.1.num
  let F := (binaryResponseFactorExpression 0 C.1.den).run
  let V := binaryPackedMatrixRational F.1 ⟨B.1,[true]⟩
  let X := binaryDecodedResponseInverse bits b B.1 (responseInverseSteps b bits) C.1.den
  let R := binaryGaussianRatMatrixMultiply (binaryGaussianRatMatrixStar V.1) X.1
  (R.1,C.2+B.2+F.2+V.2+X.2+R.2+65472*24+1)

def binaryResponseGramOperandWidth (b c e bits w : ℕ) : ℕ :=
  let P := binaryPackGaussianRectWidth 8 2 w
  let B := 3*(3*P)+1
  let V := binaryResponseFactorWidth 0 P+2*B+2
  let X := binaryDecodedResponseInverseWidth b c e bits B P (responseInverseSteps b bits)
  V+X

def binaryResponseGramFromBasisBudget (b c e bits w : ℕ) : ℕ :=
  let P := binaryPackGaussianRectWidth 8 2 w
  let B := 3*(3*P)+1
  let V := binaryResponseFactorWidth 0 P
  let Z := binaryResponseGramOperandWidth b c e bits w
  binaryPackGaussianRectBudget 8 2 w+(65472*24*binaryResponseSourceEntryBudget (3*P)+1)+
    8*stepBudget V+binaryPackedMatrixRationalBudget 65472 24 B V+
    binaryDecodedResponseInverseBudget 24 b c e bits B P (responseInverseSteps b bits)+
    (24*24*(binaryGaussianRatMatrixEntryBudget 65472 Z+1)+1)+65472*24+1

attribute [local irreducible] binaryPackGaussianRect binaryResponseIntegerSource binaryPackedMatrixRational
  binaryDecodedResponseInverse binaryGaussianRatMatrixMultiply

theorem binaryResponseGramFromBasis_spec (b : ℕ) (hb : 0<b) : ∃ c e : ℕ,
    ∀ (bits w : ℕ) (W : Matrix (Fin 8) (Fin 2) BinaryGaussianRat), (∀ i j, (W i j).fits w) →
    let R := binaryResponseGramFromBasis b bits W
    let U := W.map BinaryGaussianRat.value
    let D := responseSourceBasisDenominator U
    let B := responseIntegerSourceFromBasis (responseSourceBasisNumerator U)
    let V := responseRationalSourceFromBasis U
    let X := responseSparseRationalInverseAction bits b B (responseInverseSteps b bits) (1/((b : ℚ)*(D : ℚ)^2))
    R.1.map BinaryGaussianRat.value=Vᴴ*X ∧
      (∀ i j, (R.1 i j).re.Canonical ∧ (R.1 i j).im.Canonical) ∧ R.2≤binaryResponseGramFromBasisBudget b c e bits w := by
  obtain ⟨c,e,hInv⟩ := binaryDecodedResponseInverse_spec b hb
  refine ⟨c,e,?_⟩
  intro bits w W hW R U D B₀ V₀ X₀
  let C := binaryPackGaussianRect W
  let B := binaryResponseIntegerSource C.1.num
  let F := (binaryResponseFactorExpression 0 C.1.den).run
  let V := binaryPackedMatrixRational F.1 (⟨B.1,[true]⟩ : BinaryNeumannState 65472 24)
  let X := binaryDecodedResponseInverse bits b B.1 (responseInverseSteps b bits) C.1.den
  let Q := binaryGaussianRatMatrixMultiply (binaryGaussianRatMatrixStar V.1) X.1
  let P := binaryPackGaussianRectWidth 8 2 w
  let I := 3*(3*P)+1
  let J := binaryResponseFactorWidth 0 P
  let S := J+2*I+2
  let T := binaryDecodedResponseInverseWidth b c e bits I P (responseInverseSteps b bits)
  let Z := S+T
  obtain ⟨hCn,hCd⟩ := binaryPackGaussianRect_exact W (fun i j => ⟨(hW i j).1.1,(hW i j).2.1⟩)
  obtain ⟨hD,hCW,hCC⟩ := binaryPackGaussianRect_resources W w hW
  obtain ⟨hBe,hBf,hBC⟩ := binaryResponseIntegerSource_spec C.1.num (3*P) hCW
  change C.1.num.map BinaryGaussianInteger.value=_ at hCn
  change binaryValueLE C.1.den=_ at hCd
  change B.1.map BinaryGaussianInteger.value=_ at hBe
  rw [gaussianRectNumerator_response] at hCn
  rw [gaussianRectDenominator_response] at hCd
  rw [hCn] at hBe
  obtain ⟨hFc,hFe,hFf,hFC⟩ := binaryResponseFactorExpression_spec 0 P C.1.den hD
  have h₁ : [true].length≤I := by dsimp only [I]; simp
  have hVf (i : Fin 65472) (j : Fin 24) : (V.1 i j).fits S :=
    binaryPackedMatrixRational_bits F.1 ⟨B.1,[true]⟩ I J ⟨hFc,hFf⟩ h₁ hBf i j
  have hVC := binaryPackedMatrixRational_cost F.1 (⟨B.1,[true]⟩ : BinaryNeumannState 65472 24) I J ⟨hFc,hFf⟩ h₁ hBf
  have hV := (binaryPackedMatrixRational_exact F.1 (⟨B.1,[true]⟩ : BinaryNeumannState 65472 24) hFc).2
  have hVe : V.1.map BinaryGaussianRat.value=V₀ := by
    change V.1.map BinaryGaussianRat.value=(B.1.map BinaryGaussianInteger.value).map (gaussianRatScale (F.1.value/(binaryValueLE [true] : ℚ)) ∘ gaussianIntRat) at hV
    rw [hV,hBe,show F.1.value=_ from hFe,hCd,pow_zero,show binaryValueLE [true]=1 from rfl,Nat.cast_one,div_one]
    exact responseRationalSourceFromBasis_packed U
  obtain ⟨hXe,hXf,hXC⟩ := hInv bits I P (responseInverseSteps b bits) B.1 C.1.den hBf hD
  change X.1.map BinaryGaussianRat.value=_ at hXe
  rw [hBe,hCd] at hXe
  have hZ : 0<Z := (ratFitsBits_pos (hVf 0 0).1.2).trans_le (Nat.le_add_right ..)
  obtain ⟨hQf,hQe,hQC⟩ := binaryGaussianRatMatrixMultiply_spec (binaryGaussianRatMatrixStar V.1) X.1 Z hZ
    (binaryGaussianRatMatrixStar_bits V.1 (fun i j => BinaryGaussianRat.fits_mono (hVf i j) (Nat.le_add_right ..)))
    (fun i j => BinaryGaussianRat.fits_mono (hXf i j) (Nat.le_add_left ..))
  simp only [R,binaryResponseGramFromBasis]
  refine ⟨?_,fun i j => ⟨(hQf i j).1.1,(hQf i j).2.1⟩,?_⟩
  · change Q.1.map BinaryGaussianRat.value=_
    rw [show Q.1.map BinaryGaussianRat.value=_ from hQe,binaryGaussianRatMatrixStar_exact,hVe,hXe]
  · change C.2≤_ at hCC
    change B.2≤_ at hBC
    change F.2≤8*stepBudget J at hFC
    change V.2≤binaryPackedMatrixRationalBudget 65472 24 I J at hVC
    change X.2≤_ at hXC
    change Q.2≤_ at hQC
    change C.2+B.2+F.2+V.2+X.2+Q.2+65472*24+1≤_
    change _≤binaryPackGaussianRectBudget 8 2 w+(65472*24*binaryResponseSourceEntryBudget (3*P)+1)+
      8*stepBudget J+binaryPackedMatrixRationalBudget 65472 24 I J+
      binaryDecodedResponseInverseBudget 24 b c e bits I P (responseInverseSteps b bits)+
      (24*24*(binaryGaussianRatMatrixEntryBudget 65472 Z+1)+1)+65472*24+1
    omega

def binaryResponseGram (b p : ℕ) : Matrix (Fin 24) (Fin 24) BinaryGaussianRat × ℕ :=
  let bits := p+13
  let W := binaryResponseCoreBasis bits
  let R := binaryResponseGramFromBasis b bits W.1
  (R.1,W.2+R.2+1)

def binaryResponseGramBudget (b a c d e f g p : ℕ) : ℕ :=
  binaryResponseCoreBasisBudget a c d (p+13)+binaryResponseGramFromBasisBudget b e f (p+13) (responseCoreBasisBitBound g (p+13))+1

attribute [local irreducible] binaryResponseCoreBasis binaryResponseGramFromBasis

theorem binaryResponseGram_spec (b : ℕ) (hb : 0<b) : ∃ a c d e f g : ℕ, ∀ p,
    let R := binaryResponseGram b p
    R.1.map BinaryGaussianRat.value=responseSparseRationalGram b p ∧
      (∀ i j, (R.1 i j).re.Canonical ∧ (R.1 i j).im.Canonical) ∧ R.2≤binaryResponseGramBudget b a c d e f g p := by
  obtain ⟨a,c,d,hU⟩ := binaryResponseCoreBasis_spec
  obtain ⟨e,f,hA⟩ := binaryResponseGramFromBasis_spec b hb
  obtain ⟨g,hUfit⟩ := responseRationalCoreBasis_bits
  refine ⟨a,c,d,e,f,g,?_⟩
  intro p R
  let bits := p+13
  let W := binaryResponseCoreBasis bits
  let G := binaryResponseGramFromBasis b bits W.1
  obtain ⟨hW,hWc,hWC⟩ := hU bits
  have hFit (i : Fin 8) (j : Fin 2) : (W.1 i j).fits (responseCoreBasisBitBound g bits) := by
    have h := hUfit bits i j
    have hEq := congrArg (fun Q : Matrix (Fin 8) (Fin 2) GaussianRat => Q i j) hW
    change (W.1 i j).value=_ at hEq
    rw [← hEq] at h
    exact BinaryGaussianRat.fits_of_value (hWc i j) h
  obtain ⟨hG,hGc,hGC⟩ := hA bits (responseCoreBasisBitBound g bits) W.1 hFit
  simp only [R,binaryResponseGram]
  refine ⟨?_,hGc,?_⟩
  · change G.1.map BinaryGaussianRat.value=_
    rw [show G.1.map BinaryGaussianRat.value=_ from hG,show W.1.map BinaryGaussianRat.value=_ from hW,
      responseSparseRationalGram]
    simp only [bits,eagerFiniteMatrix_eq]
  · change W.2≤_ at hWC
    change G.2≤_ at hGC
    change W.2+G.2+1≤_
    exact Nat.add_le_add_right (Nat.add_le_add hWC hGC) 1

end QMA1D

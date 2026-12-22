import QMA1D.BinaryCoreFieldSolve
import QMA1D.BinaryCoreBasis
import QMA1D.BinaryRationalSquareRoot
import QMA1D.RationalCoreAxis
import QMA1D.RationalTotalBits

/-! Charged computation of the compressed longitudinal axis and its spectral radius. -/

namespace QMA1D

open Matrix BinaryRationalExpression

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def binaryCoreZCoordinateExpression (A : Matrix (Fin 2) (Fin 2) BinaryGaussianRat) (scalar : Bool) :
    BinaryRationalExpression :=
  let x := word (A 0 0).re
  let y := word (A 1 1).re
  (if scalar then x.add y else x.sub y).div (inputConstant 2)

theorem binaryCoreZCoordinateExpression_spec (A : Matrix (Fin 2) (Fin 2) BinaryGaussianRat)
    (scalar : Bool) (w : ℕ) (hw : 2≤w) (hA : ∀ i j, (A i j).fits w) :
    let R := (binaryCoreZCoordinateExpression A scalar).run
    let x := (A 0 0).value.re
    let y := (A 1 1).value.re
    R.1.Canonical ∧ R.1.value=(if scalar then (x+y)/2 else (x-y)/2) ∧
      RatFitsBits (7*(w+1)) R.1.value ∧ R.2≤7*stepBudget (7*(w+1)) := by
  let E := binaryCoreZCoordinateExpression A scalar
  have h₂ : RatFitsBits w (2:ℚ) := ratFitsBits_mono hw (by norm_num [RatFitsBits])
  have hL : E.literalsBounded w := by cases scalar <;> exact ⟨⟨(hA 0 0).1,(hA 1 1).1⟩,inputConstant_bound _ _ h₂⟩
  have hS : E.size≤7 := by cases scalar <;> simp [E,binaryCoreZCoordinateExpression,BinaryRationalExpression.sub,size]
  obtain ⟨hc,he,hB,hC⟩ := E.run_spec w 7 hL hS
  exact ⟨hc,he.trans (by cases scalar <;> simp [E,binaryCoreZCoordinateExpression,BinaryGaussianRat.value]),hB,hC⟩

def binaryAxisRadiusExpression (x y z : BinaryRational) : BinaryRationalExpression :=
  (inputConstant 0).max ((((word x).pow 2).add ((word y).pow 2)).add ((word z).pow 2))

def binaryAxisRadius (p : ℕ) (x y z : BinaryRational) : BinaryRational × ℕ :=
  let A := (binaryAxisRadiusExpression x y z).run
  let R := binaryRationalSqrtDyadic A.1 p
  (R.1,A.2+R.2+1)

def binaryAxisRadiusBudget (p w : ℕ) : ℕ :=
  40*stepBudget (40*(w+1))+binaryRationalSqrtDyadicBudget (40*(w+1)) p+1

theorem binaryAxisRadius_spec (p w : ℕ) (x y z : BinaryRational) (hw : 0<w)
    (hx : x.Canonical ∧ RatFitsBits w x.value) (hy : y.Canonical ∧ RatFitsBits w y.value)
    (hz : z.Canonical ∧ RatFitsBits w z.value) :
    let R := binaryAxisRadius p x y z
    R.1.Canonical ∧ R.1.value=twoLevelRadiusRat p x.value y.value z.value ∧
      RatFitsBits (40*(w+1)+3*p+1) R.1.value ∧ R.2≤binaryAxisRadiusBudget p w := by
  let E := binaryAxisRadiusExpression x y z
  have h₀ : RatFitsBits w (0:ℚ) := ratFitsBits_mono hw (by unfold RatFitsBits; decide : RatFitsBits 1 (0:ℚ))
  have hL : E.literalsBounded w := max_bounded _ _ (inputConstant_bound _ _ h₀)
    ⟨⟨pow_bounded _ 2 w hw hx,pow_bounded _ 2 w hw hy⟩,pow_bounded _ 2 w hw hz⟩
  have hS : E.size≤40 := by simp [E,binaryAxisRadiusExpression,max_size,pow_size]
  obtain ⟨hc,he,hB,hC⟩ := E.run_spec w 40 hL hS
  obtain ⟨hr,hrE⟩ := binaryRationalSqrtDyadic_exact E.run.1 p hc
  have hrV := rationalSqrtDyadic_bits hB p
  refine ⟨hr,hrE.trans ?_,hrE.symm ▸ hrV,?_⟩
  · rw [he]
    simp only [E,binaryAxisRadiusExpression,max_value,pow_value,word_value,add_value,inputConstant_value,twoLevelRadiusRat]
  · exact Nat.add_le_add_right (Nat.add_le_add hC (binaryRationalSqrtDyadic_cost E.run.1 p _ hc hB)) 1

structure BinaryCoreAxisCoordinates where
  x : BinaryRational
  y : BinaryRational
  z : BinaryRational
  center : BinaryRational
  radius : BinaryRational

def binaryCoreAxisCoordinates (p : ℕ) : BinaryCoreAxisCoordinates × ℕ :=
  let W := binaryResponseCoreBasis p
  let A := binaryCoreControlCompression W.1 .Z
  let x := (A.1 0 1).re
  let y := (A.1 0 1).im.negate
  let z := (binaryCoreZCoordinateExpression A.1 false).run
  let μ := (binaryCoreZCoordinateExpression A.1 true).run
  let r := binaryAxisRadius p x y z.1
  (⟨x,y,z.1,μ.1,r.1⟩,W.2+A.2+z.2+μ.2+r.2+3)

def binaryCoreAxisInputWidth (c d p : ℕ) : ℕ :=
  let v := responseCoreBasisBitBound c p
  binaryGaussianRatPullbackWidth 8 (v+d)+2

def binaryCoreAxisCoordinateWidth (c d p : ℕ) : ℕ :=
  let w := binaryCoreAxisInputWidth c d p
  let v := w+7*(w+1)
  v+40*(v+1)+3*p+1

def binaryCoreAxisCoordinateBudget (a b c d e p : ℕ) : ℕ :=
  let v := responseCoreBasisBitBound c p
  let w := binaryCoreAxisInputWidth c d p
  binaryResponseCoreBasisBudget a b e p+binaryGaussianRatPullbackBudget 8 2 (v+d)+
    2*(7*stepBudget (7*(w+1)))+binaryAxisRadiusBudget p (w+7*(w+1))+3

attribute [local irreducible] binaryResponseCoreBasis binaryCoreControlCompression binaryAxisRadius
  responseRationalCoreBasis referenceCanonicalZRat

theorem binaryCoreAxisCoordinates_spec : ∃ a b c d e : ℕ, ∀ p,
    let R := binaryCoreAxisCoordinates p
    let W := binaryCoreAxisCoordinateWidth c d p
    (R.1.x.Canonical ∧ R.1.x.value=referenceCoreZX p ∧ RatFitsBits W R.1.x.value) ∧
    (R.1.y.Canonical ∧ R.1.y.value=referenceCoreZY p ∧ RatFitsBits W R.1.y.value) ∧
    (R.1.z.Canonical ∧ R.1.z.value=referenceCoreZZ p ∧ RatFitsBits W R.1.z.value) ∧
    (R.1.center.Canonical ∧ R.1.center.value=referenceCoreZScalarRat p ∧ RatFitsBits W R.1.center.value) ∧
    (R.1.radius.Canonical ∧ R.1.radius.value=referenceCoreZSplittingRat p ∧ RatFitsBits W R.1.radius.value) ∧
    R.2≤binaryCoreAxisCoordinateBudget a b c d e p := by
  obtain ⟨a,b,e,hBasis⟩ := binaryResponseCoreBasis_spec
  obtain ⟨c,hWidth⟩ := responseRationalCoreBasis_bits
  obtain ⟨d,hAxis⟩ := binaryCoreControlCompression_spec
  refine ⟨a,b,c,d,e,?_⟩
  intro p R W
  let B := binaryResponseCoreBasis p
  let A := binaryCoreControlCompression B.1 .Z
  let x := (A.1 0 1).re
  let y := (A.1 0 1).im.negate
  let z := (binaryCoreZCoordinateExpression A.1 false).run
  let μ := (binaryCoreZCoordinateExpression A.1 true).run
  let r := binaryAxisRadius p x y z.1
  let v := responseCoreBasisBitBound c p
  let w := binaryCoreAxisInputWidth c d p
  let U := w+7*(w+1)
  obtain ⟨hBe,hBc,hBC⟩ := hBasis p
  have hB (i j) : (B.1 i j).fits v := by
    have he := congrArg (fun M : Matrix (Fin 8) (Fin 2) GaussianRat => M i j) hBe
    change (B.1 i j).value=_ at he
    exact BinaryGaussianRat.fits_of_value (hBc i j) (he.symm ▸ hWidth p i j)
  obtain ⟨hAe,hAF,hAC⟩ := hAxis B.1 .Z v hB
  have hA : A.1.map BinaryGaussianRat.value=referenceCanonicalZRat p := by
    change A.1.map BinaryGaussianRat.value=_ at hAe
    rw [hBe] at hAe
    simpa only [referenceCanonicalZRat] using hAe
  have hAX (i j) : (A.1 i j).value=referenceCanonicalZRat p i j :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) GaussianRat => M i j) hA
  have hF (i j) : (A.1 i j).fits w := BinaryGaussianRat.fits_mono (hAF i j) (Nat.le_add_right ..)
  have hw : 2≤w := by dsimp only [w,binaryCoreAxisInputWidth]; omega
  obtain ⟨hzc,hze,hzB,hzC⟩ := binaryCoreZCoordinateExpression_spec A.1 false w hw hF
  obtain ⟨hμc,hμe,hμB,hμC⟩ := binaryCoreZCoordinateExpression_spec A.1 true w hw hF
  have hXe : x.value=referenceCoreZX p := congrArg QuadraticAlgebra.re (hAX 0 1)
  have hYe : y.value=referenceCoreZY p := by
    rw [show y.value=-(A.1 0 1).im.value from BinaryRational.negate_exact _]
    exact congrArg (fun z : GaussianRat => -z.im) (hAX 0 1)
  have hZe : z.1.value=referenceCoreZZ p := by simpa only [z,Bool.false_eq_true,ite_false,hAX,referenceCoreZZ] using hze
  have hMe : μ.1.value=referenceCoreZScalarRat p := by simpa only [μ,ite_true,hAX,referenceCoreZScalarRat] using hμe
  have hXv : x.Canonical ∧ RatFitsBits U x.value := ⟨(hF 0 1).1.1,ratFitsBits_mono (Nat.le_add_right ..) (hF 0 1).1.2⟩
  have hYv : y.Canonical ∧ RatFitsBits U y.value := ⟨BinaryRational.negate_canonical (hF 0 1).2.1,by
    rw [show y.value=-(A.1 0 1).im.value from BinaryRational.negate_exact _]
    exact ratFitsBits_mono (Nat.le_add_right ..) (ratFitsBits_neg (hF 0 1).2.2)⟩
  have hZv : z.1.Canonical ∧ RatFitsBits U z.1.value := ⟨hzc,ratFitsBits_mono (Nat.le_add_left ..) hzB⟩
  obtain ⟨hrc,hre,hrF,hrC⟩ := binaryAxisRadius_spec p U x y z.1 (by dsimp only [U]; omega) hXv hYv hZv
  have hUW : U≤W := by dsimp only [W,binaryCoreAxisCoordinateWidth,U,w]; omega
  have hRW : 40*(U+1)+3*p+1≤W := by dsimp only [W,binaryCoreAxisCoordinateWidth,U,w]; omega
  refine ⟨⟨hXv.1,hXe,ratFitsBits_mono hUW hXv.2⟩,⟨hYv.1,hYe,ratFitsBits_mono hUW hYv.2⟩,
    ⟨hzc,hZe,ratFitsBits_mono hUW hZv.2⟩,⟨hμc,hMe,ratFitsBits_mono ((Nat.le_add_left .. : 7*(w+1)≤U).trans hUW) hμB⟩,
    ⟨hrc,hre.trans (by rw [hXe,hYe,hZe]; rfl),ratFitsBits_mono hRW hrF⟩,?_⟩
  have hA' : A.2≤binaryGaussianRatPullbackBudget 8 2 (v+d) := hAC
  have hz' : z.2≤7*stepBudget (7*(w+1)) := hzC
  have hμ' : μ.2≤7*stepBudget (7*(w+1)) := hμC
  have hr' : r.2≤binaryAxisRadiusBudget p U := hrC
  have hB' : B.2≤binaryResponseCoreBasisBudget a b e p := hBC
  change B.2+A.2+z.2+μ.2+r.2+3≤_
  change _≤binaryResponseCoreBasisBudget a b e p+binaryGaussianRatPullbackBudget 8 2 (v+d)+
    2*(7*stepBudget (7*(w+1)))+binaryAxisRadiusBudget p U+3
  omega

end QMA1D

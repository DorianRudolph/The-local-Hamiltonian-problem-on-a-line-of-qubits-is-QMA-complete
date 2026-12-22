import QMA1D.BinaryCoreAxisCoordinates
import QMA1D.RationalCoreAxisContraction

/-! Normalize the binary longitudinal basis and apply its rational contraction. -/

namespace QMA1D

open Matrix BinaryRationalExpression

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def binaryCoreAxisSeedExpression (positiveZ : Bool) (z r : BinaryRational) : BinaryRationalExpression :=
  if positiveZ then (word r).add (word z) else (word r).sub (word z)

theorem binaryCoreAxisSeedExpression_spec (b : Bool) (z r : BinaryRational) (w : ℕ)
    (hz : z.Canonical ∧ RatFitsBits w z.value) (hr : r.Canonical ∧ RatFitsBits w r.value) :
    let R := (binaryCoreAxisSeedExpression b z r).run
    R.1.Canonical ∧ R.1.value=(if b then r.value+z.value else r.value-z.value) ∧
      RatFitsBits (4*(w+1)) R.1.value ∧ R.2≤4*stepBudget (4*(w+1)) := by
  let E := binaryCoreAxisSeedExpression b z r
  have hL : E.literalsBounded w := by cases b <;> exact ⟨hr,hz⟩
  have hS : E.size≤4 := by cases b <;> simp [E,binaryCoreAxisSeedExpression,BinaryRationalExpression.sub,size]
  obtain ⟨hc,he,hB,hC⟩ := E.run_spec w 4 hL hS
  exact ⟨hc,he.trans (by cases b <;> simp [E,binaryCoreAxisSeedExpression]),hB,hC⟩

def binaryCoreAxisRawMatrix (b : Bool) (x y v : BinaryRational) : Matrix (Fin 2) (Fin 2) BinaryGaussianRat :=
  let zero := binaryEncodeRational 0
  let u : BinaryGaussianRat := if b then ⟨v,zero⟩ else ⟨x,y.negate⟩
  let s : BinaryGaussianRat := if b then ⟨x,y⟩ else ⟨v,zero⟩
  !![u,s.star.neg; s,u.star]

theorem binaryCoreAxisRawMatrix_spec (b : Bool) (x y z v : BinaryRational) (p w : ℕ)
    (hx : x.Canonical ∧ RatFitsBits w x.value) (hy : y.Canonical ∧ RatFitsBits w y.value)
    (hv : v.Canonical ∧ RatFitsBits w v.value)
    (hV : v.value=(if b then twoLevelRadiusRat p x.value y.value z.value+z.value
      else twoLevelRadiusRat p x.value y.value z.value-z.value)) :
    let R := binaryCoreAxisRawMatrix b x y v
    let Q := twoLevelSeedRat b p x.value y.value z.value
    (∀ i j, (R i j).fits w) ∧ R.map BinaryGaussianRat.value=!![Q.1,-star Q.2; Q.2,star Q.1] := by
  intro R Q
  have hw := ratFitsBits_pos hx.2
  have h₀ : (binaryEncodeRational 0).Canonical ∧ RatFitsBits w (binaryEncodeRational 0).value :=
    ⟨binaryEncodeRational_canonical _,(binaryEncodeRational_exact _).symm ▸
      ratFitsBits_mono hw (by unfold RatFitsBits; decide : RatFitsBits 1 (0:ℚ))⟩
  have hYn : y.negate.Canonical ∧ RatFitsBits w y.negate.value :=
    ⟨BinaryRational.negate_canonical hy.1,y.negate_exact.symm ▸ ratFitsBits_neg hy.2⟩
  let u : BinaryGaussianRat := if b then ⟨v,binaryEncodeRational 0⟩ else ⟨x,y.negate⟩
  let s : BinaryGaussianRat := if b then ⟨x,y⟩ else ⟨v,binaryEncodeRational 0⟩
  have hu : u.fits w := by cases b <;> first | exact ⟨hv,h₀⟩ | exact ⟨hx,hYn⟩
  have hs : s.fits w := by cases b <;> first | exact ⟨hv,h₀⟩ | exact ⟨hx,hy⟩
  have hu' : u.value=Q.1 := by cases b <;> simp [u,Q,twoLevelSeedRat,BinaryGaussianRat.value,BinaryRational.negate_exact,hV]
  have hs' : s.value=Q.2 := by cases b <;> simp [s,Q,twoLevelSeedRat,BinaryGaussianRat.value,hV]
  refine ⟨?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · exact hu
    · exact BinaryGaussianRat.neg_fits (BinaryGaussianRat.star_fits hs)
    · exact hs
    · exact BinaryGaussianRat.star_fits hu
  · change (!![u,s.star.neg; s,u.star] : Matrix (Fin 2) (Fin 2) BinaryGaussianRat).map BinaryGaussianRat.value=_
    ext i j : 1
    fin_cases i <;> fin_cases j
    · exact hu'
    · change s.star.neg.value=-star Q.2
      rw [BinaryGaussianRat.neg_value,BinaryGaussianRat.star_value,hs']
    · exact hs'
    · change u.star.value=star Q.1
      rw [BinaryGaussianRat.star_value,hu']

def binaryCoreAxisScaleExpression (C dyadic radius : BinaryRational) : BinaryRationalExpression :=
  ((inputConstant 1).div ((inputConstant 1).add ((word C).div (word dyadic)))).div (word radius)

theorem binaryCoreAxisScaleExpression_spec (C dyadic radius : BinaryRational) (w : ℕ) (hw : 0<w)
    (hC : C.Canonical ∧ RatFitsBits w C.value) (hd : dyadic.Canonical ∧ RatFitsBits w dyadic.value)
    (hr : radius.Canonical ∧ RatFitsBits w radius.value) :
    let R := (binaryCoreAxisScaleExpression C dyadic radius).run
    R.1.Canonical ∧ R.1.value=1/(1+C.value/dyadic.value)/radius.value ∧
      RatFitsBits (12*(w+1)) R.1.value ∧ R.2≤12*stepBudget (12*(w+1)) := by
  let E := binaryCoreAxisScaleExpression C dyadic radius
  have h₁ := inputConstant_bound 1 w (ratFitsBits_mono hw (by unfold RatFitsBits; decide : RatFitsBits 1 (1:ℚ)))
  have hl : E.literalsBounded w := ⟨⟨h₁,⟨h₁,hC,hd⟩⟩,hr⟩
  have hs : E.size≤12 := by simp [E,binaryCoreAxisScaleExpression,size]
  obtain ⟨hc,he,hB,hCost⟩ := E.run_spec w 12 hl hs
  exact ⟨hc,he.trans (by simp [E,binaryCoreAxisScaleExpression]),hB,hCost⟩

def binaryCoreAxisRotation (b : Bool) (C p : ℕ) : Matrix (Fin 2) (Fin 2) BinaryGaussianRat × ℕ :=
  let A := binaryCoreAxisCoordinates p
  let z := (binaryCoreAxisSeedExpression b A.1.z A.1.radius).run
  let r := binaryAxisRadius p A.1.x A.1.y z.1
  let q := (binaryCoreAxisScaleExpression (binaryEncodeRational (C : ℚ)) (binaryTwoPower p) r.1).run
  let B := binaryCoreAxisRawMatrix b A.1.x A.1.y z.1
  let R := binaryGaussianRatMatrixScale q.1 B
  (R.1,A.2+z.2+r.2+q.2+R.2+C+p+13)

def binaryCoreAxisRotationOperandWidth (w C p : ℕ) : ℕ :=
  let v := w+4*(w+1)
  v+40*(v+1)+4*p+C+3

def binaryCoreAxisRotationWidth (w C p : ℕ) : ℕ :=
  let v := binaryCoreAxisRotationOperandWidth w C p
  v+12*(v+1)

def binaryCoreAxisRotationBudget (a b c d e C p : ℕ) : ℕ :=
  let w := binaryCoreAxisCoordinateWidth c d p
  let v := binaryCoreAxisRotationOperandWidth w C p
  let V := binaryCoreAxisRotationWidth w C p
  binaryCoreAxisCoordinateBudget a b c d e p+4*stepBudget (4*(w+1))+binaryAxisRadiusBudget p (w+4*(w+1))+
    12*stepBudget (12*(v+1))+(4*(2*rationalInstructionBudget 0 V+3)+1)+C+p+13

attribute [local irreducible] binaryCoreAxisCoordinates binaryCoreAxisSeedExpression binaryAxisRadius
  binaryCoreAxisScaleExpression binaryGaussianRatMatrixScale

private theorem rotationScale_combined (c d : ℚ) (u v : GaussianRat) :
    (!![u,-star v; v,star u] : Matrix (Fin 2) (Fin 2) GaussianRat).map (gaussianRatScale (c/d)) =
      gaussianRatScale c 1 •
        !![gaussianRatScale d⁻¹ u,-star (gaussianRatScale d⁻¹ v); gaussianRatScale d⁻¹ v,star (gaussianRatScale d⁻¹ u)] := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply QuadraticAlgebra.ext <;>
    simp [gaussianRatScale,div_eq_mul_inv,smul_eq_mul,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_one,QuadraticAlgebra.im_one] <;> ring

theorem binaryCoreAxisRotation_spec : ∃ a b c d e : ℕ, ∀ (positiveZ : Bool) (C p : ℕ),
    let R := binaryCoreAxisRotation positiveZ C p
    let w := binaryCoreAxisCoordinateWidth c d p
    R.1.map BinaryGaussianRat.value=referenceCoreZRotationContractRat positiveZ C p ∧
    (∀ i j, (R.1 i j).fits (2*binaryCoreAxisRotationWidth w C p)) ∧ R.2≤binaryCoreAxisRotationBudget a b c d e C p := by
  obtain ⟨a,b,c,d,e,hAxis⟩ := binaryCoreAxisCoordinates_spec
  refine ⟨a,b,c,d,e,?_⟩
  intro positiveZ C p Out w
  let A := binaryCoreAxisCoordinates p
  let z := (binaryCoreAxisSeedExpression positiveZ A.1.z A.1.radius).run
  let r := binaryAxisRadius p A.1.x A.1.y z.1
  let n := binaryEncodeRational (C : ℚ)
  let T := binaryTwoPower p
  let q := (binaryCoreAxisScaleExpression n T r.1).run
  let B := binaryCoreAxisRawMatrix positiveZ A.1.x A.1.y z.1
  let R := binaryGaussianRatMatrixScale q.1 B
  let v := w+4*(w+1)
  let U := binaryCoreAxisRotationOperandWidth w C p
  let V := binaryCoreAxisRotationWidth w C p
  obtain ⟨hx,hy,hz,hμ,hr,hAC⟩ := hAxis p
  have hw : 0<w := ratFitsBits_pos hx.2.2
  obtain ⟨hzc,hze,hzf,hzC⟩ := binaryCoreAxisSeedExpression_spec positiveZ A.1.z A.1.radius w ⟨hz.1,hz.2.2⟩ ⟨hr.1,hr.2.2⟩
  have lift {x : BinaryRational} {s t : ℕ} (h : x.Canonical ∧ RatFitsBits s x.value) (hle : s≤t) :
      x.Canonical ∧ RatFitsBits t x.value := ⟨h.1,ratFitsBits_mono hle h.2⟩
  have hX : A.1.x.Canonical ∧ RatFitsBits v A.1.x.value := lift ⟨hx.1,hx.2.2⟩ (Nat.le_add_right ..)
  have hY : A.1.y.Canonical ∧ RatFitsBits v A.1.y.value := lift ⟨hy.1,hy.2.2⟩ (Nat.le_add_right ..)
  have hZ : z.1.Canonical ∧ RatFitsBits v z.1.value := lift ⟨hzc,hzf⟩ (Nat.le_add_left ..)
  obtain ⟨hrc,hre,hrB,hrC⟩ := binaryAxisRadius_spec p v A.1.x A.1.y z.1 (ratFitsBits_pos hX.2) hX hY hZ
  have hze' : z.1.value=(if positiveZ then
      twoLevelRadiusRat p A.1.x.value A.1.y.value A.1.z.value+A.1.z.value
        else twoLevelRadiusRat p A.1.x.value A.1.y.value A.1.z.value-A.1.z.value) := by
    rw [show z.1.value=_ from hze,hr.2.1,hx.2.1,hy.2.1,hz.2.1]
    rfl
  obtain ⟨hB,hBe⟩ := binaryCoreAxisRawMatrix_spec positiveZ A.1.x A.1.y A.1.z z.1 p v hX hY hZ hze'
  let seed := twoLevelSeedRat positiveZ p (referenceCoreZX p) (referenceCoreZY p) (referenceCoreZZ p)
  let radius := rationalSqrtDyadic (max 0 (gaussianNormSqRat seed.1+gaussianNormSqRat seed.2)) p
  have hRadius : r.1.value=radius := by
    change (binaryAxisRadius p A.1.x A.1.y z.1).1.value=_
    refine hre.trans ?_
    rw [hze',hx.2.1,hy.2.1,hz.2.1]
    cases positiveZ <;> unfold radius seed twoLevelSeedRat twoLevelRadiusRat gaussianNormSqRat <;> simp <;> ring_nf
  have hU : 0<U := by dsimp only [U,binaryCoreAxisRotationOperandWidth,v]; omega
  have hvV : v≤V := by dsimp only [V,U,binaryCoreAxisRotationWidth,binaryCoreAxisRotationOperandWidth,v]; omega
  have hN : n.Canonical ∧ RatFitsBits U n.value := ⟨binaryEncodeRational_canonical _,by
    rw [show n.value=(C : ℚ) from binaryEncodeRational_exact _]
    exact ratFitsBits_natCast _ (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide)
      (by dsimp only [U,binaryCoreAxisRotationOperandWidth,v]; omega))) hU⟩
  have hT : T.Canonical ∧ RatFitsBits U T.value := ⟨binaryTwoPower_canonical p,by
    rw [show T.value=(2:ℚ)^p from binaryTwoPower_exact _]
    exact ratFitsBits_mono (by dsimp only [U,binaryCoreAxisRotationOperandWidth,v]; omega) (ratFitsBits_two_pow _)⟩
  have hrU : r.1.Canonical ∧ RatFitsBits U r.1.value := lift ⟨hrc,hrB⟩
    (by dsimp only [U,binaryCoreAxisRotationOperandWidth,v]; omega)
  obtain ⟨hqc,hqe,hqf,hqC⟩ := binaryCoreAxisScaleExpression_spec n T r.1 U hU hN hT hrU
  have hq : q.1.Canonical ∧ RatFitsBits V q.1.value := lift ⟨hqc,hqf⟩ (Nat.le_add_left ..)
  obtain ⟨hRe,hRF,hRC⟩ := binaryGaussianRatMatrixScale_spec q.1 B V hq
    (fun i j => BinaryGaussianRat.fits_mono (hB i j) hvV)
  refine ⟨?_,hRF,?_⟩
  · change R.1.map BinaryGaussianRat.value=_
    rw [hRe,show B.map BinaryGaussianRat.value=_ from hBe,show q.1.value=_ from hqe,hRadius,
      show n.value=(C:ℚ) from binaryEncodeRational_exact _,show T.value=(2:ℚ)^p from binaryTwoPower_exact _,
      hx.2.1,hy.2.1,hz.2.1]
    exact rotationScale_combined (1/(1+(C:ℚ)/(2:ℚ)^p)) radius seed.1 seed.2
  · have hA' : A.2≤binaryCoreAxisCoordinateBudget a b c d e p := hAC
    have hz' : z.2≤4*stepBudget (4*(w+1)) := hzC
    have hr' : r.2≤binaryAxisRadiusBudget p v := hrC
    have hq' : q.2≤12*stepBudget (12*(U+1)) := hqC
    have hR' : R.2≤4*(2*rationalInstructionBudget 0 V+3)+1 := hRC
    change A.2+z.2+r.2+q.2+R.2+C+p+13≤_
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hA' hz') hr') hq') hR') C) p) 13

end QMA1D

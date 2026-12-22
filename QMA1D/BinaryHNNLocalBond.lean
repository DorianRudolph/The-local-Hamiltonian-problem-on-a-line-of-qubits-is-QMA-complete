import QMA1D.HNNHamiltonianBits
import QMA1D.BinaryGaussianExpressions
import QMA1D.BinaryHNNGateTable

/-! Charged arithmetic for a local HNN bond entry, with the original finite rewrite rules. -/

namespace QMA1D

open Matrix BinaryRationalExpression
open scoped Kronecker

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace BinaryGaussianExpression

def add (a b : BinaryGaussianExpression) : BinaryGaussianExpression := ⟨a.re.add b.re,a.im.add b.im⟩

@[simp] theorem add_value (a b : BinaryGaussianExpression) : (a.add b).value=a.value+b.value := rfl

theorem add_literals {a b : BinaryGaussianExpression} {w : ℕ} (ha : a.literalsBounded w) (hb : b.literalsBounded w) :
    (a.add b).literalsBounded w := ⟨⟨ha.1,hb.1⟩,⟨ha.2,hb.2⟩⟩

theorem add_size {a b : BinaryGaussianExpression} {s t : ℕ} (ha : a.sizeBounded s) (hb : b.sizeBounded t) :
    (a.add b).sizeBounded (s+t+1) :=
  ⟨Nat.add_le_add_right (Nat.add_le_add ha.1 hb.1) _,Nat.add_le_add_right (Nat.add_le_add ha.2 hb.2) _⟩

def real (x : BinaryRationalExpression) : BinaryGaussianExpression := ⟨x,inputConstant 0⟩

@[simp] theorem real_value (x : BinaryRationalExpression) : (real x).value=gaussianRatScale x.value 1 := by
  apply QuadraticAlgebra.ext <;> simp [real,value,gaussianRatScale,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]

def projector (b : Bool) : BinaryGaussianExpression := constant (if b then 1 else 0)

theorem projector_literals (b : Bool) (w : ℕ) (hw : 0<w) : (projector b).literalsBounded w := by
  apply constant_literals
  cases b
  · exact GaussianRatFitsBits.zero.mono hw
  · exact (show GaussianRatFitsBits 1 (1:GaussianRat) from by
      constructor <;> unfold RatFitsBits <;> decide).mono hw

theorem projector_size (b : Bool) : (projector b).sizeBounded 1 := ⟨le_rfl,le_rfl⟩

theorem real_literals (x : BinaryRationalExpression) (w : ℕ) (hw : 0<w) (hx : x.literalsBounded w) :
    (real x).literalsBounded w :=
  ⟨hx,inputConstant_bound 0 w (ratFitsBits_mono hw (by unfold RatFitsBits; decide : RatFitsBits 1 (0:ℚ)))⟩

end BinaryGaussianExpression

open BinaryGaussianExpression

def hnnRuleByIndex : Fin 14 ≃ HNNRule where
  toFun i := HNNRule.all[i.val]'(by change i.val<14; exact i.isLt)
  invFun r := ⟨HNNRule.all.idxOf r,by cases r <;> decide⟩
  left_inv i := by fin_cases i <;> decide
  right_inv r := by cases r <;> decide

def binaryHNNTransitionExpression (G : Matrix (Fin 4) (Fin 4) BinaryGaussianRat) (r : HNNRule)
    (y x : HNNPairBasis) : BinaryGaussianExpression :=
  if hnnPairLabel x = r.rewrite.fromPair ∧ hnnPairLabel y = r.rewrite.toPair then
    if r=.gate then word (G (hnnPairGateIndex y) (hnnPairGateIndex x))
    else projector (decide (hnnPairContent y=hnnPairContent x))
  else projector false

theorem binaryHNNTransitionExpression_value (G : Matrix (Fin 4) (Fin 4) BinaryGaussianRat) (r : HNNRule)
    (y x : HNNPairBasis) :
    (binaryHNNTransitionExpression G r y x).value=hnnRationalTransition r (G.map BinaryGaussianRat.value) y x := by
  simp only [binaryHNNTransitionExpression,hnnRationalTransition,Matrix.of_apply]
  split_ifs <;> simp_all [projector,Matrix.map_apply]

theorem binaryHNNTransitionExpression_literals (G : Matrix (Fin 4) (Fin 4) BinaryGaussianRat) (r : HNNRule)
    (y x : HNNPairBasis) (w : ℕ) (hw : 0<w) (hG : ∀ i j, (G i j).fits w) :
    (binaryHNNTransitionExpression G r y x).literalsBounded w := by
  unfold binaryHNNTransitionExpression
  split
  · split
    · exact word_literals (hG ..)
    · exact projector_literals _ w hw
  · exact projector_literals _ w hw

theorem binaryHNNTransitionExpression_size (G : Matrix (Fin 4) (Fin 4) BinaryGaussianRat) (r : HNNRule)
    (y x : HNNPairBasis) : (binaryHNNTransitionExpression G r y x).sizeBounded 1 := by
  unfold binaryHNNTransitionExpression
  split
  · split
    · exact ⟨le_rfl,le_rfl⟩
    · exact projector_size _
  · exact projector_size _

def binaryHNNRuleExpression (w i : ℕ) (G : Matrix (Fin 4) (Fin 4) BinaryGaussianRat) (r : HNNRule)
    (y x : HNNPairBasis) : BinaryGaussianExpression :=
  if r.atBond w i then ((binaryHNNTransitionExpression G r y x).add (binaryHNNTransitionExpression G r x y).star).neg
  else projector false

def binaryHNNPropagationExpression (w i : ℕ) (G : Matrix (Fin 4) (Fin 4) BinaryGaussianRat)
    (y x : HNNPairBasis) : BinaryGaussianExpression :=
  let pos := hnnBondPosition w i
  let f := projector (decide (y=x) && hnnForwardDiagonalAt pos (hnnPairLabel y))
  let b := projector (decide (y=x) && hnnBackwardDiagonalAt pos (hnnPairLabel y))
  (f.add b).add (BinaryGaussianExpression.sumFin fun r => binaryHNNRuleExpression w i G (hnnRuleByIndex r) y x)

theorem projector_value_diagonal {ι : Type*} [DecidableEq ι] (f : ι → Bool) (y x : ι) :
    (projector (decide (y=x) && f y)).value=hnnRationalProjector f y x := by
  by_cases h : y=x <;> simp [projector,hnnRationalProjector,h]

theorem binaryHNNPropagationExpression_value (w i : ℕ) (G : Matrix (Fin 4) (Fin 4) BinaryGaussianRat)
    (y x : HNNPairBasis) :
    (binaryHNNPropagationExpression w i G y x).value=hnnRationalPropagation w i (G.map BinaryGaussianRat.value) y x := by
  simp only [binaryHNNPropagationExpression,BinaryGaussianExpression.add_value,BinaryGaussianExpression.sumFin_value,
    hnnRationalPropagation,Matrix.add_apply,Matrix.sum_apply]
  rw [projector_value_diagonal (fun x => hnnForwardDiagonalAt (hnnBondPosition w i) (hnnPairLabel x)),
    projector_value_diagonal (fun x => hnnBackwardDiagonalAt (hnnBondPosition w i) (hnnPairLabel x))]
  congr 1
  apply Fintype.sum_equiv hnnRuleByIndex
  intro r
  unfold binaryHNNRuleExpression
  split <;> simp_all [binaryHNNTransitionExpression_value,Matrix.conjTranspose_apply,projector]

theorem binaryHNNPropagationExpression_resources (w i : ℕ) (G : Matrix (Fin 4) (Fin 4) BinaryGaussianRat)
    (y x : HNNPairBasis) (b : ℕ) (hb : 0<b) (hG : ∀ i j, (G i j).fits b) :
    (binaryHNNPropagationExpression w i G y x).literalsBounded b ∧
      (binaryHNNPropagationExpression w i G y x).sizeBounded 89 := by
  have hL (r) : (binaryHNNRuleExpression w i G r y x).literalsBounded b := by
    unfold binaryHNNRuleExpression
    split
    · exact neg_literals (add_literals (binaryHNNTransitionExpression_literals G r y x b hb hG)
        (star_literals (binaryHNNTransitionExpression_literals G r x y b hb hG)))
    · exact projector_literals _ b hb
  have hS (r) : (binaryHNNRuleExpression w i G r y x).sizeBounded 5 := by
    unfold binaryHNNRuleExpression
    split
    · exact neg_size (add_size (binaryHNNTransitionExpression_size G r y x) (star_size (binaryHNNTransitionExpression_size G r x y)))
    · exact ⟨(projector_size _).1.trans (by decide),(projector_size _).2.trans (by decide)⟩
  exact ⟨add_literals (add_literals (projector_literals _ b hb) (projector_literals _ b hb))
    (sumFin_literals _ hb (fun _ => hL _)),
    add_size (add_size (projector_size _) (projector_size _)) (sumFin_size _ (fun _ => hS _))⟩

def binaryHNNPhysicalBondExpression (w i : ℕ) (D J : BinaryRational) (G : Matrix (Fin 4) (Fin 4) BinaryGaussianRat)
    (y x : HNNPairBasis) : BinaryGaussianExpression :=
  ((real (.word D)).mul (projector (decide (y=x) && !hnnAllowedPair (hnnBondPosition w i) (hnnPairLabel y)))).add
    ((real (.word J)).mul (binaryHNNPropagationExpression w i G y x))

theorem binaryHNNPhysicalBondExpression_value (w i : ℕ) (D J : BinaryRational)
    (G : Matrix (Fin 4) (Fin 4) BinaryGaussianRat) (y x : HNNPairBasis) :
    (binaryHNNPhysicalBondExpression w i D J G y x).value=hnnRationalPhysicalBond w i D.value J.value (G.map BinaryGaussianRat.value) y x := by
  simp only [binaryHNNPhysicalBondExpression,BinaryGaussianExpression.add_value,BinaryGaussianExpression.mul_value,
    real_value,BinaryRationalExpression.word_value,binaryHNNPropagationExpression_value,
    hnnRationalPhysicalBond,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  rw [projector_value_diagonal (fun x => !hnnAllowedPair (hnnBondPosition w i) (hnnPairLabel x))]

theorem binaryHNNPhysicalBondExpression_resources (w i : ℕ) (D J : BinaryRational)
    (G : Matrix (Fin 4) (Fin 4) BinaryGaussianRat) (y x : HNNPairBasis) (b : ℕ) (hb : 0<b)
    (hD : D.Canonical ∧ RatFitsBits b D.value) (hJ : J.Canonical ∧ RatFitsBits b J.value) (hG : ∀ i j, (G i j).fits b) :
    (binaryHNNPhysicalBondExpression w i D J G y x).literalsBounded b ∧
      (binaryHNNPhysicalBondExpression w i D J G y x).sizeBounded 193 := by
  let E := binaryHNNPhysicalBondExpression w i D J G y x
  obtain ⟨hPL,hPS⟩ := binaryHNNPropagationExpression_resources w i G y x b hb hG
  have hL : E.literalsBounded b := add_literals
    (mul_literals (real_literals _ b hb hD) (projector_literals _ b hb)) (mul_literals (real_literals _ b hb hJ) hPL)
  have hS : E.sizeBounded 193 :=
    add_size (mul_size (show (real (.word D)).sizeBounded 1 from ⟨le_rfl,le_rfl⟩) (projector_size _))
      (mul_size (show (real (.word J)).sizeBounded 1 from ⟨le_rfl,le_rfl⟩) hPS)
  exact ⟨hL,hS⟩

end QMA1D

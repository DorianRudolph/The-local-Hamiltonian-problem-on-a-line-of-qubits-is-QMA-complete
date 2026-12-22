import QMA1D.BinaryGaussianRatEntries

/-! Fixed arithmetic expressions with Gaussian-rational coefficients. -/

namespace QMA1D

open BinaryRationalExpression

structure BinaryGaussianExpression where
  re : BinaryRationalExpression
  im : BinaryRationalExpression

namespace BinaryGaussianExpression

def value (e : BinaryGaussianExpression) : GaussianRat := ⟨e.re.value,e.im.value⟩

def word (z : BinaryGaussianRat) : BinaryGaussianExpression := ⟨.word z.re,.word z.im⟩

def constant (z : GaussianRat) : BinaryGaussianExpression := ⟨inputConstant z.re,inputConstant z.im⟩

def mul (a b : BinaryGaussianExpression) : BinaryGaussianExpression :=
  ⟨(a.re.mul b.re).sub (a.im.mul b.im),(a.re.mul b.im).add (a.im.mul b.re)⟩

def star (a : BinaryGaussianExpression) : BinaryGaussianExpression := ⟨a.re,a.im.negate⟩

def neg (a : BinaryGaussianExpression) : BinaryGaussianExpression := ⟨a.re.negate,a.im.negate⟩

def sumFin {n : ℕ} (a : Fin n → BinaryGaussianExpression) : BinaryGaussianExpression :=
  ⟨BinaryRationalExpression.sumFin (fun i => (a i).re),BinaryRationalExpression.sumFin (fun i => (a i).im)⟩

def sizeBounded (a : BinaryGaussianExpression) (s : ℕ) : Prop := a.re.size≤s ∧ a.im.size≤s

def literalsBounded (a : BinaryGaussianExpression) (w : ℕ) : Prop := a.re.literalsBounded w ∧ a.im.literalsBounded w

@[simp] theorem word_value (z : BinaryGaussianRat) : (word z).value=z.value := rfl

@[simp] theorem constant_value (z : GaussianRat) : (constant z).value=z :=
  QuadraticAlgebra.ext (inputConstant_value _) (inputConstant_value _)

@[simp] theorem mul_value (a b : BinaryGaussianExpression) : (a.mul b).value=a.value*b.value := by
  apply QuadraticAlgebra.ext <;> simp [mul,value,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,sub_eq_add_neg]

@[simp] theorem star_value (a : BinaryGaussianExpression) : a.star.value=Star.star a.value := by
  apply QuadraticAlgebra.ext <;> simp [star,value,BinaryRationalExpression.value]

@[simp] theorem neg_value (a : BinaryGaussianExpression) : a.neg.value=-a.value := by
  apply QuadraticAlgebra.ext <;> rfl

theorem sumFin_value {n : ℕ} (a : Fin n → BinaryGaussianExpression) : (sumFin a).value=∑ i, (a i).value := by
  have hr (s : Finset (Fin n)) : (∑ i∈s, (a i).value).re=∑ i∈s, (a i).re.value := by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert i s hi ih => simp only [Finset.sum_insert hi,QuadraticAlgebra.re_add,ih]; rfl
  have hi (s : Finset (Fin n)) : (∑ i∈s, (a i).value).im=∑ i∈s, (a i).im.value := by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert i s hi ih => simp only [Finset.sum_insert hi,QuadraticAlgebra.im_add,ih]; rfl
  apply QuadraticAlgebra.ext
  · change (BinaryRationalExpression.sumFin (fun i => (a i).re)).value=(∑ i, (a i).value).re
    rw [BinaryRationalExpression.sumFin_value,hr]
  · change (BinaryRationalExpression.sumFin (fun i => (a i).im)).value=(∑ i, (a i).value).im
    rw [BinaryRationalExpression.sumFin_value,hi]

theorem word_literals {z : BinaryGaussianRat} {w : ℕ} (h : z.fits w) : (word z).literalsBounded w := h

theorem constant_literals {z : GaussianRat} {w : ℕ} (h : GaussianRatFitsBits w z) : (constant z).literalsBounded w :=
  ⟨inputConstant_bound _ _ h.1,inputConstant_bound _ _ h.2⟩

theorem mul_literals {a b : BinaryGaussianExpression} {w : ℕ} (ha : a.literalsBounded w) (hb : b.literalsBounded w) :
    (a.mul b).literalsBounded w := ⟨⟨⟨ha.1,hb.1⟩,ha.2,hb.2⟩,⟨⟨ha.1,hb.2⟩,ha.2,hb.1⟩⟩

theorem star_literals {a : BinaryGaussianExpression} {w : ℕ} (ha : a.literalsBounded w) : a.star.literalsBounded w := ha

theorem neg_literals {a : BinaryGaussianExpression} {w : ℕ} (ha : a.literalsBounded w) : a.neg.literalsBounded w := ha

theorem sumFin_literals {n w : ℕ} (a : Fin n → BinaryGaussianExpression) (hw : 0<w) (ha : ∀ i, (a i).literalsBounded w) :
    (sumFin a).literalsBounded w :=
  ⟨BinaryRationalExpression.sumFin_bounded _ w hw (fun i => (ha i).1),BinaryRationalExpression.sumFin_bounded _ w hw (fun i => (ha i).2)⟩

theorem mul_size {a b : BinaryGaussianExpression} {s t : ℕ} (ha : a.sizeBounded s) (hb : b.sizeBounded t) :
    (a.mul b).sizeBounded (2*s+2*t+4) := by
  obtain ⟨ha₁,ha₂⟩ := ha
  obtain ⟨hb₁,hb₂⟩ := hb
  change a.re.size+b.re.size+1+(a.im.size+b.im.size+1+1)+1≤_ ∧ a.re.size+b.im.size+1+(a.im.size+b.re.size+1)+1≤_
  omega

theorem star_size {a : BinaryGaussianExpression} {s : ℕ} (ha : a.sizeBounded s) : a.star.sizeBounded (s+1) :=
  ⟨ha.1.trans (Nat.le_succ _),Nat.succ_le_succ ha.2⟩

theorem neg_size {a : BinaryGaussianExpression} {s : ℕ} (ha : a.sizeBounded s) : a.neg.sizeBounded (s+1) :=
  ⟨Nat.succ_le_succ ha.1,Nat.succ_le_succ ha.2⟩

theorem sumFin_size {n s : ℕ} (a : Fin n → BinaryGaussianExpression) (ha : ∀ i, (a i).sizeBounded s) :
    (sumFin a).sizeBounded (1+n*(s+1)) :=
  ⟨BinaryRationalExpression.sumFin_size_le _ _ (fun i => (ha i).1),BinaryRationalExpression.sumFin_size_le _ _ (fun i => (ha i).2)⟩

def run (e : BinaryGaussianExpression) : BinaryGaussianRat × ℕ :=
  let r := e.re.run
  let i := e.im.run
  (⟨r.1,i.1⟩,r.2+i.2+2)

theorem run_spec (e : BinaryGaussianExpression) (w s : ℕ) (hL : e.literalsBounded w) (hS : e.sizeBounded s) :
    e.run.1.value=e.value ∧ e.run.1.fits (s*(w+1)) ∧ e.run.2≤2*s*stepBudget (s*(w+1))+2 := by
  obtain ⟨hr,he,hB,hC⟩ := e.re.run_spec w s hL.1 hS.1
  obtain ⟨hi,hie,hBi,hCi⟩ := e.im.run_spec w s hL.2 hS.2
  refine ⟨QuadraticAlgebra.ext he hie,⟨⟨hr,hB⟩,⟨hi,hBi⟩⟩,?_⟩
  change e.re.run.2+e.im.run.2+2≤_
  rw [two_mul,Nat.add_mul]
  omega

end BinaryGaussianExpression

end QMA1D

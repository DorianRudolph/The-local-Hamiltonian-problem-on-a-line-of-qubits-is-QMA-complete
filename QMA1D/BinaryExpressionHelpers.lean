import QMA1D.BinaryRationalExpression
import QMA1D.BinaryPrecisionScales
import QMA1D.BinaryRationalEncoding

/-! Basic arithmetic-expression constructors and binary ceilings. -/

namespace QMA1D

namespace BinaryRationalExpression

def inputConstant (q : ℚ) : BinaryRationalExpression := .word (binaryEncodeRational q)
def add (a b : BinaryRationalExpression) : BinaryRationalExpression := .combine .sum a b
def mul (a b : BinaryRationalExpression) : BinaryRationalExpression := .combine .product a b
def sub (a b : BinaryRationalExpression) : BinaryRationalExpression := a.add b.negate
def div (a b : BinaryRationalExpression) : BinaryRationalExpression := a.mul b.reciprocal

def max (a b : BinaryRationalExpression) : BinaryRationalExpression := .selectNegative (a.sub b) b a

def min (a b : BinaryRationalExpression) : BinaryRationalExpression := .selectNegative (a.sub b) a b

def abs (a : BinaryRationalExpression) : BinaryRationalExpression := .selectNegative a a.negate a

@[simp] theorem inputConstant_value (q : ℚ) : (inputConstant q).value=q := binaryEncodeRational_exact q
@[simp] theorem word_value (q : BinaryRational) : (word q).value=q.value := rfl
@[simp] theorem add_value (a b : BinaryRationalExpression) : (a.add b).value=a.value+b.value := rfl
@[simp] theorem mul_value (a b : BinaryRationalExpression) : (a.mul b).value=a.value*b.value := rfl
@[simp] theorem sub_value (a b : BinaryRationalExpression) : (a.sub b).value=a.value-b.value := by
  rw [sub_eq_add_neg]
  rfl
@[simp] theorem div_value (a b : BinaryRationalExpression) : (a.div b).value=a.value/b.value := rfl

@[simp] theorem max_value (a b : BinaryRationalExpression) : (a.max b).value=Max.max a.value b.value := by
  change (if (a.sub b).value<0 then b.value else a.value)=_
  simp only [sub_value,sub_neg]
  by_cases h : a.value<b.value
  · simp [h,max_eq_right h.le]
  · simp [h,max_eq_left (le_of_not_gt h)]

theorem max_size (a b : BinaryRationalExpression) : (a.max b).size=2*a.size+2*b.size+3 := by
  change a.size+(b.size+1)+1+b.size+a.size+1=_
  omega

theorem max_bounded (a b : BinaryRationalExpression) {w : ℕ} (ha : a.literalsBounded w) (hb : b.literalsBounded w) :
    (a.max b).literalsBounded w := ⟨⟨ha,hb⟩,hb,ha⟩

@[simp] theorem min_value (a b : BinaryRationalExpression) : (a.min b).value=Min.min a.value b.value := by
  change (if (a.sub b).value<0 then a.value else b.value)=_
  simp only [sub_value,sub_neg]
  by_cases h : a.value<b.value
  · simp [h,min_eq_left h.le]
  · simp [h,min_eq_right (le_of_not_gt h)]

@[simp] theorem abs_value (a : BinaryRationalExpression) : a.abs.value=|a.value| := by
  change (if a.value<0 then -a.value else a.value)=_
  by_cases h : a.value<0
  · simp [h,abs_of_neg h]
  · simp [h,abs_of_nonneg (le_of_not_gt h)]

theorem min_size (a b : BinaryRationalExpression) : (a.min b).size=2*a.size+2*b.size+3 := by
  change a.size+(b.size+1)+1+a.size+b.size+1=_
  omega

theorem abs_size (a : BinaryRationalExpression) : a.abs.size=3*a.size+2 := by
  change a.size+(a.size+1)+a.size+1=_
  omega

theorem min_bounded (a b : BinaryRationalExpression) {w : ℕ} (ha : a.literalsBounded w) (hb : b.literalsBounded w) :
    (a.min b).literalsBounded w := ⟨⟨ha,hb⟩,ha,hb⟩

theorem abs_bounded (a : BinaryRationalExpression) {w : ℕ} (ha : a.literalsBounded w) : a.abs.literalsBounded w := ⟨ha,ha,ha⟩

@[simp] theorem word_size (q : BinaryRational) : (word q).size=1 := rfl
@[simp] theorem inputConstant_size (q : ℚ) : (inputConstant q).size=1 := rfl
@[simp] theorem add_size (a b : BinaryRationalExpression) : (a.add b).size=a.size+b.size+1 := rfl
@[simp] theorem mul_size (a b : BinaryRationalExpression) : (a.mul b).size=a.size+b.size+1 := rfl
@[simp] theorem div_size (a b : BinaryRationalExpression) : (a.div b).size=a.size+b.size+2 := rfl

theorem inputConstant_bound (q : ℚ) (w : ℕ) (h : RatFitsBits w q) : (inputConstant q).literalsBounded w :=
  ⟨binaryEncodeRational_canonical q,by rwa [binaryEncodeRational_exact]⟩

theorem literalsBounded_mono {E : BinaryRationalExpression} {p q : ℕ} (h : E.literalsBounded p) (hW : p≤q) : E.literalsBounded q := by
  induction E with
  | word x => exact ⟨h.1,ratFitsBits_mono hW h.2⟩
  | combine _ a b ha hb => exact ⟨ha h.1,hb h.2⟩
  | negate a ha | reciprocal a ha | floor a ha => exact ha h
  | selectNegative t a b ht ha hb => exact ⟨ht h.1,ha h.2.1,hb h.2.2⟩

theorem run_spec (E : BinaryRationalExpression) (w s : ℕ) (h : E.literalsBounded w) (hs : E.size≤s) :
    E.run.1.Canonical ∧ E.run.1.value=E.value ∧ RatFitsBits (s*(w+1)) E.run.1.value ∧ E.run.2≤s*stepBudget (s*(w+1)) := by
  obtain ⟨hc,he⟩ := E.run_exact w h
  have hW := Nat.mul_le_mul_right (w+1) hs
  exact ⟨hc,he,he.symm ▸ ratFitsBits_mono hW (E.value_bits w h),
    (E.run_cost w (s*(w+1)) h hW).trans (Nat.mul_le_mul_right _ hs)⟩

def runCeil (E : BinaryRationalExpression) : BinaryRational × ℕ :=
  let r := E.run
  let c := binaryNatCeilRational r.1
  (c.1,r.2+c.2)

theorem runCeil_exact (E : BinaryRationalExpression) (w : ℕ) (h : E.literalsBounded w) :
    E.runCeil.1.Canonical ∧ E.runCeil.1.value=(⌈E.value⌉₊ : ℚ) := by
  obtain ⟨hc,he⟩ := E.run_exact w h
  simpa only [runCeil,he] using binaryNatCeilRational_exact E.run.1 hc

theorem runCeil_cost (E : BinaryRationalExpression) (w W : ℕ) (h : E.literalsBounded w) (hW : E.size*(w+1)≤W) :
    E.runCeil.2≤E.size*stepBudget W+rationalInstructionBudget 0 W+5 := by
  obtain ⟨hc,he⟩ := E.run_exact w h
  have hFit : RatFitsBits W E.run.1.value := by rw [he]; exact ratFitsBits_mono hW (E.value_bits w h)
  have hRun := E.run_cost w W h hW
  have hC := binaryNatCeil_cost E.run.1 W hc hFit
  dsimp only [runCeil,binaryNatCeilRational]
  omega

def runFloorDyadic (E : BinaryRationalExpression) : BinaryRational × ℕ :=
  let r := E.run
  let z := binaryFloorDyadicScale r.1
  (z.1,r.2+z.2+1)

theorem runFloorDyadic_spec (E : BinaryRationalExpression) (w s : ℕ) (h : E.literalsBounded w) (hs : E.size≤s) :
    let R := E.runFloorDyadic
    let W := s*(w+1)
    R.1.Canonical ∧ R.1.value=floorDyadicScale E.value ∧ RatFitsBits (W+1) R.1.value ∧
      R.2≤s*stepBudget W+rationalInstructionBudget 0 W+18*W+31 := by
  intro R W
  obtain ⟨hc,he,hB,hC⟩ := E.run_spec w s h hs
  obtain ⟨hz,hze⟩ := binaryFloorDyadicScale_exact E.run.1 hc
  have hZC := binaryFloorDyadicScale_cost E.run.1 W hc hB
  refine ⟨hz,hze.trans (congrArg floorDyadicScale he),binaryFloorDyadicScale_bits E.run.1 W hc hB,?_⟩
  change E.run.2≤s*stepBudget W at hC
  change E.run.2+(binaryFloorDyadicScale E.run.1).2+1≤_
  change _≤s*stepBudget W+rationalInstructionBudget 0 W+18*W+31
  omega

def runSufficientBits (E : BinaryRationalExpression) : ℕ × ℕ :=
  let r := E.run
  (binarySufficientDyadicBits 0 r.1,r.2+r.1.denominator.length+1)

theorem runSufficientBits_spec (E : BinaryRationalExpression) (w s : ℕ) (h : E.literalsBounded w) (hs : E.size≤s) :
    let R := E.runSufficientBits
    let W := s*(w+1)
    R.1=sufficientDyadicBits 0 E.value ∧ R.1≤W ∧ R.2≤s*stepBudget W+W+1 := by
  intro R W
  obtain ⟨hc,he,hB,hC⟩ := E.run_spec w s h hs
  have hD := (BinaryRational.fits_of_canonical hc hB).2
  refine ⟨?_,?_,?_⟩
  · rw [show R.1=binarySufficientDyadicBits 0 E.run.1 from rfl,binarySufficientDyadicBits_exact 0 E.run.1 hc,he]
  · simpa only [R,runSufficientBits,binarySufficientDyadicBits,zero_add] using hD
  · exact Nat.add_le_add_right (Nat.add_le_add hC hD) 1

end BinaryRationalExpression

end QMA1D

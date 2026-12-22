import QMA1D.RationalRegisterProgram
import QMA1D.RationalTotalBits

/-! Charged reductions of materialized rational tables by addition or multiplication. -/

namespace QMA1D

inductive BinaryRationalFoldOp
  | sum
  | product

def BinaryRationalFoldOp.apply (op : BinaryRationalFoldOp) (a b : ℚ) : ℚ :=
  match op with
  | .sum => a+b
  | .product => a*b

def BinaryRationalFoldOp.base (op : BinaryRationalFoldOp) : ℚ :=
  match op with
  | .sum => 0
  | .product => 1

def BinaryRationalFoldOp.baseBinary (op : BinaryRationalFoldOp) : BinaryRational :=
  match op with
  | .sum => ⟨⟨false,[]⟩,[true]⟩
  | .product => ⟨⟨false,[true]⟩,[true]⟩

def BinaryRationalFoldOp.applyBinary (op : BinaryRationalFoldOp) (a b : BinaryRational) : BinaryRational × ℕ :=
  match op with
  | .sum => a.add b
  | .product => a.multiply b

theorem BinaryRationalFoldOp.baseBinary_spec (op : BinaryRationalFoldOp) :
    op.baseBinary.Canonical ∧ op.baseBinary.value=op.base ∧ RatFitsBits 1 op.base := by
  cases op <;> constructor
  all_goals first
    | (unfold baseBinary BinaryRational.Canonical; decide)
    | (refine ⟨?_,?_⟩
       · norm_num [baseBinary,base,BinaryRational.value,BinaryInteger.value,binaryValueLE]
       · unfold base RatFitsBits; decide)

theorem BinaryRationalFoldOp.applyBinary_spec (op : BinaryRationalFoldOp) {a b : BinaryRational}
    (ha : a.Canonical) (hb : b.Canonical) :
    (op.applyBinary a b).1.Canonical ∧ (op.applyBinary a b).1.value=op.apply a.value b.value := by
  cases op with
  | sum => exact ⟨BinaryRational.add_canonical ha hb,a.add_exact b ha.2.2.1 hb.2.2.1⟩
  | product => exact ⟨BinaryRational.multiply_canonical ha hb,a.multiply_exact b ha.2.2.1 hb.2.2.1⟩

private theorem BinaryRationalFoldOp.apply_bits (op : BinaryRationalFoldOp) {a b : ℚ} {v w : ℕ}
    (ha : RatFitsBits v a) (hb : RatFitsBits w b) : RatFitsBits (v+w+1) (op.apply a b) := by
  cases op with
  | sum => exact ratFitsBits_add ha hb
  | product => exact ratFitsBits_mono (Nat.le_succ _) (ratFitsBits_mul ha hb)

theorem BinaryRationalFoldOp.applyBinary_cost (op : BinaryRationalFoldOp) {a b : BinaryRational}
    (w : ℕ) (ha : a.numerator.magnitude.length≤w ∧ a.denominator.length≤w)
    (hb : b.numerator.magnitude.length≤w ∧ b.denominator.length≤w) :
    (op.applyBinary a b).2≤rationalInstructionBudget 0 w := by
  cases op with
  | sum =>
    have h := a.add_cost b w ha hb
    unfold rationalInstructionBudget
    simpa only [applyBinary] using h.trans (by omega : _≤_)
  | product =>
    have h := a.multiply_cost b w ha hb
    have hN : binaryRationalNormalizeBudget (3*w)≤binaryRationalNormalizeBudget (3*w+1) := by
      unfold binaryRationalNormalizeBudget
      gcongr <;> omega
    unfold rationalInstructionBudget
    simpa only [applyBinary] using h.trans (by omega : _≤_)

def binaryRationalFold (op : BinaryRationalFoldOp) : List BinaryRational → BinaryRational × ℕ
  | [] => (op.baseBinary,1)
  | a::as =>
    let tail := binaryRationalFold op as
    let next := op.applyBinary a tail.1
    (next.1,tail.2+next.2+2)

theorem binaryRationalFold_exact (op : BinaryRationalFoldOp) (as : List BinaryRational)
    (h : ∀ a∈as, a.Canonical) :
    (binaryRationalFold op as).1.Canonical ∧
      (binaryRationalFold op as).1.value=(as.map BinaryRational.value).foldr op.apply op.base := by
  induction as with
  | nil => exact ⟨op.baseBinary_spec.1,op.baseBinary_spec.2.1⟩
  | cons a as ih =>
    obtain ⟨hc,he⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨hC,hE⟩ := op.applyBinary_spec (h a (List.mem_cons_self ..)) hc
    exact ⟨hC,hE.trans (congrArg (op.apply a.value) he)⟩

theorem binaryRationalFold_bits (op : BinaryRationalFoldOp) (as : List BinaryRational) (w : ℕ)
    (h : ∀ a∈as, a.Canonical ∧ RatFitsBits w a.value) :
    RatFitsBits (1+as.length*(w+1)) (binaryRationalFold op as).1.value := by
  induction as with
  | nil => simpa only [binaryRationalFold,List.length_nil,zero_mul,add_zero,op.baseBinary_spec.2.1] using op.baseBinary_spec.2.2
  | cons a as ih =>
    have ht (x : BinaryRational) (hx : x∈as) := h x (List.mem_cons_of_mem _ hx)
    have hA := h a (List.mem_cons_self ..)
    have hC := (binaryRationalFold_exact op as (fun x hx => (ht x hx).1)).1
    obtain ⟨_,he⟩ := op.applyBinary_spec hA.1 hC
    simp only [binaryRationalFold,List.length_cons,he]
    exact ratFitsBits_mono (by rw [Nat.add_mul,one_mul]; omega) (op.apply_bits hA.2 (ih ht))

theorem binaryRationalFold_cost (op : BinaryRationalFoldOp) (as : List BinaryRational) (w W : ℕ)
    (h : ∀ a∈as, a.Canonical ∧ RatFitsBits w a.value) (hW : 1+as.length*(w+1)≤W) :
    (binaryRationalFold op as).2≤1+as.length*(rationalInstructionBudget 0 W+2) := by
  induction as with
  | nil => simp [binaryRationalFold]
  | cons a as ih =>
    have ht (x : BinaryRational) (hx : x∈as) := h x (List.mem_cons_of_mem _ hx)
    obtain ⟨hA,hAw⟩ := h a (List.mem_cons_self ..)
    have hAs : 1+as.length*(w+1)≤W := by
      simp only [List.length_cons,Nat.add_mul,one_mul] at hW
      omega
    have hw : w≤W := by
      simp only [List.length_cons,Nat.add_mul,one_mul] at hW
      omega
    have hC := (binaryRationalFold_exact op as (fun x hx => (ht x hx).1)).1
    have hB := ratFitsBits_mono hAs (binaryRationalFold_bits op as w ht)
    have hCost := op.applyBinary_cost W (BinaryRational.fits_of_canonical hA (ratFitsBits_mono hw hAw))
      (BinaryRational.fits_of_canonical hC hB)
    have hTail := ih ht hAs
    simp only [List.length_cons,Nat.add_mul,one_mul,binaryRationalFold]
    omega

end QMA1D

import QMA1D.BinaryRationalFold

/-! Charged evaluation of finite rational arithmetic expressions. -/

namespace QMA1D

inductive BinaryRationalExpression where
  | word (x : BinaryRational)
  | combine (op : BinaryRationalFoldOp) (a b : BinaryRationalExpression)
  | negate (a : BinaryRationalExpression)
  | reciprocal (a : BinaryRationalExpression)
  | floor (a : BinaryRationalExpression)
  | selectNegative (test a b : BinaryRationalExpression)

namespace BinaryRationalExpression

def size : BinaryRationalExpression → ℕ
  | .word _ => 1
  | .combine _ a b => a.size+b.size+1
  | .negate a | .reciprocal a | .floor a => a.size+1
  | .selectNegative t a b => t.size+a.size+b.size+1

def literalsBounded (w : ℕ) : BinaryRationalExpression → Prop
  | .word x => x.Canonical ∧ RatFitsBits w x.value
  | .combine _ a b => a.literalsBounded w ∧ b.literalsBounded w
  | .negate a | .reciprocal a | .floor a => a.literalsBounded w
  | .selectNegative t a b => t.literalsBounded w ∧ a.literalsBounded w ∧ b.literalsBounded w

def value : BinaryRationalExpression → ℚ
  | .word x => x.value
  | .combine op a b => op.apply a.value b.value
  | .negate a => -a.value
  | .reciprocal a => a.value⁻¹
  | .floor a => (⌊a.value⌋ : ℚ)
  | .selectNegative t a b => if t.value<0 then a.value else b.value

def run : BinaryRationalExpression → BinaryRational × ℕ
  | .word x => (x,x.numerator.magnitude.length+x.denominator.length+2)
  | .combine op a b =>
    let A := a.run
    let B := b.run
    let R := op.applyBinary A.1 B.1
    (R.1,A.2+B.2+R.2+1)
  | .negate a => let A := a.run; (A.1.negate,A.2+1)
  | .reciprocal a => let A := a.run; let R := A.1.reciprocal; (R.1,A.2+R.2+1)
  | .floor a => let A := a.run; let R := A.1.floorRational; (R.1,A.2+R.2+1)
  | .selectNegative t a b =>
    let T := t.run
    let R := if T.1.isNegative then a.run else b.run
    (R.1,T.2+R.2+T.1.numerator.magnitude.length+3)

private theorem binaryFloor_canonical (x : BinaryRational) : x.floorRational.1.Canonical := by
  refine ⟨x.floorRational_canonical,?_,?_,?_⟩
  · change binaryCanonicalWord [true]=[true]; decide
  · change 0<binaryValueLE [true]; decide
  · change Nat.Coprime _ 1; simp

theorem run_exact (E : BinaryRationalExpression) (w : ℕ) (h : E.literalsBounded w) :
    E.run.1.Canonical ∧ E.run.1.value=E.value := by
  induction E with
  | word x => exact ⟨h.1,rfl⟩
  | combine op a b iba ibb =>
    obtain ⟨ha,he⟩ := iba h.1
    obtain ⟨hb,hf⟩ := ibb h.2
    obtain ⟨hR,hv⟩ := op.applyBinary_spec ha hb
    exact ⟨hR,hv.trans (by rw [he,hf]; rfl)⟩
  | negate a ih =>
    obtain ⟨ha,he⟩ := ih h
    exact ⟨BinaryRational.negate_canonical ha,(a.run.1.negate_exact).trans (congrArg Neg.neg he)⟩
  | reciprocal a ih =>
    obtain ⟨ha,he⟩ := ih h
    exact ⟨BinaryRational.reciprocal_canonical ha,(a.run.1.reciprocal_exact ha.2.2.1).1.trans (congrArg Inv.inv he)⟩
  | floor a ih =>
    obtain ⟨ha,he⟩ := ih h
    exact ⟨binaryFloor_canonical a.run.1,(a.run.1.floorRational_exact ha.2.2.1).trans (congrArg (fun q : ℚ => (⌊q⌋ : ℚ)) he)⟩
  | selectNegative t a b it ia ib =>
    obtain ⟨hc,he⟩ := it h.1
    have hTest := t.run.1.isNegative_exact hc.2.2.1
    rw [he] at hTest
    by_cases hN : t.run.1.isNegative=true
    · simpa only [run,value,if_pos hN,if_pos (hTest.mp hN)] using ia h.2.1
    · simpa only [run,value,if_neg hN,if_neg (mt hTest.mpr hN)] using ib h.2.2

theorem value_bits (E : BinaryRationalExpression) (w : ℕ) (h : E.literalsBounded w) :
    RatFitsBits (E.size*(w+1)) E.value := by
  induction E with
  | word x => exact ratFitsBits_mono (by simp [size]) h.2
  | combine op a b ia ib =>
    have ha := ia h.1
    have hb := ib h.2
    cases op
    · exact ratFitsBits_mono (by simp only [size,Nat.add_mul,one_mul]; omega) (ratFitsBits_add ha hb)
    · exact ratFitsBits_mono (by simp only [size,Nat.add_mul,one_mul]; omega) (ratFitsBits_mul ha hb)
  | negate a ih => exact ratFitsBits_mono (by simp [size,Nat.add_mul]) (ratFitsBits_neg (ih h))
  | reciprocal a ih => exact ratFitsBits_mono (by simp [size,Nat.add_mul]) (ratFitsBits_inv_total (ih h))
  | floor a ih => exact ratFitsBits_mono (by simp [size,Nat.add_mul]) (ratFitsBits_floor (ih h))
  | selectNegative t a b it ia ib =>
    simp only [value]
    split_ifs
    · exact ratFitsBits_mono (Nat.mul_le_mul_right _ (by simp [size]; omega)) (ia h.2.1)
    · exact ratFitsBits_mono (Nat.mul_le_mul_right _ (by simp [size]; omega)) (ib h.2.2)

def stepBudget (W : ℕ) : ℕ := rationalInstructionBudget 0 W+2*W+5

theorem run_cost (E : BinaryRationalExpression) (w W : ℕ) (h : E.literalsBounded w) (hW : E.size*(w+1)≤W) :
    E.run.2≤E.size*stepBudget W := by
  have fits (A : BinaryRationalExpression) (hA : A.literalsBounded w) (hN : A.size*(w+1)≤W) :
      A.run.1.numerator.magnitude.length≤W ∧ A.run.1.denominator.length≤W := by
    obtain ⟨hC,hE⟩ := A.run_exact w hA
    exact BinaryRational.fits_of_canonical hC (hE ▸ ratFitsBits_mono hN (A.value_bits w hA))
  induction E with
  | word x =>
    have hw : w≤W := by simp only [size,one_mul] at hW; omega
    obtain ⟨hn,hd⟩ := BinaryRational.fits_of_canonical h.1 (ratFitsBits_mono hw h.2)
    simp only [run,size,one_mul,stepBudget]
    omega
  | combine op a b ia ib =>
    simp only [size,Nat.add_mul,one_mul] at hW
    have hA : a.size*(w+1)≤W := by omega
    have hB : b.size*(w+1)≤W := by omega
    have h1 := ia h.1 hA
    have h2 := ib h.2 hB
    have h3 := op.applyBinary_cost W (fits a h.1 hA) (fits b h.2 hB)
    simp only [run,size,Nat.add_mul,one_mul,stepBudget] at ⊢ h1 h2
    omega
  | negate a ih =>
    have hA : a.size*(w+1)≤W := by simp only [size,Nat.add_mul,one_mul] at hW; omega
    have h1 := ih h hA
    simp only [run,size,Nat.add_mul,one_mul,stepBudget] at ⊢ h1
    omega
  | reciprocal a ih =>
    have hA : a.size*(w+1)≤W := by simp only [size,Nat.add_mul,one_mul] at hW; omega
    have h1 := ih h hA
    have h2 := (fits a h hA).1
    simp only [run,size,Nat.add_mul,one_mul,stepBudget,BinaryRational.reciprocal] at ⊢ h1
    omega
  | floor a ih =>
    have hA : a.size*(w+1)≤W := by simp only [size,Nat.add_mul,one_mul] at hW; omega
    have h1 := ih h hA
    obtain ⟨hn,hd⟩ := fits a h hA
    have h2 := a.run.1.floor_cost W hn hd
    have h3 : a.run.1.floor.2+2≤stepBudget W := by unfold stepBudget rationalInstructionBudget; omega
    simp only [run,size,Nat.add_mul,one_mul,BinaryRational.floorRational]
    omega
  | selectNegative t a b it ia ib =>
    simp only [size,Nat.add_mul,one_mul] at hW
    have hT : t.size*(w+1)≤W := by omega
    have hA : a.size*(w+1)≤W := by omega
    have hB : b.size*(w+1)≤W := by omega
    have h1 := it h.1 hT
    have h2 := ia h.2.1 hA
    have h3 := ib h.2.2 hB
    have h4 := (fits t h.1 hT).1
    simp only [run,size,Nat.add_mul,one_mul,stepBudget] at ⊢ h1 h2 h3
    split_ifs <;> omega

end BinaryRationalExpression
end QMA1D

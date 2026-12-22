import QMA1D.DyadicSamplerBits

/-! Linear-size Boolean tests for the sampler's dyadic weight intervals. -/

namespace QMA1D

inductive BooleanFormula where
  | input (i : ℕ)
  | constant (x : Bool)
  | neg (a : BooleanFormula)
  | and (a b : BooleanFormula)
  | or (a b : BooleanFormula)

def BooleanFormula.eval (x : ℕ → Bool) : BooleanFormula → Bool
  | .input i => x i
  | .constant b => b
  | .neg a => !(a.eval x)
  | .and a b => a.eval x && b.eval x
  | .or a b => a.eval x || b.eval x

def BooleanFormula.size : BooleanFormula → ℕ
  | .input _ | .constant _ => 1
  | .neg a => a.size+1
  | .and a b | .or a b => a.size+b.size+1

def indexedBoolWord (x : ℕ → Bool) : ℕ → ℕ → List Bool
  | 0, _ => []
  | w+1, i => x i :: indexedBoolWord x w (i+1)

private theorem indexedBoolWord_length (x : ℕ → Bool) (w i : ℕ) : (indexedBoolWord x w i).length=w := by
  induction w generalizing i <;> simp [indexedBoolWord, *]

def constantBorrowTest (borrow : BooleanFormula) : List Bool → ℕ → BooleanFormula
  | [], _ => borrow
  | w::ws, i =>
    let x := BooleanFormula.neg (.input i)
    let b := if w then BooleanFormula.or x borrow else BooleanFormula.and x borrow
    constantBorrowTest b ws (i+1)

private theorem constantBorrowTest_size (borrow : BooleanFormula) (ws : List Bool) (i : ℕ) :
    (constantBorrowTest borrow ws i).size=borrow.size+3*ws.length := by
  induction ws generalizing borrow i with
  | nil => simp [constantBorrowTest]
  | cons w ws ih =>
    rw [constantBorrowTest,ih]
    cases w <;> simp only [Bool.false_eq_true,ite_true,ite_false,
      BooleanFormula.size,List.length_cons] <;> omega

private theorem constantBorrowTest_exact (x : ℕ → Bool) (borrow : BooleanFormula) (ws : List Bool) (i : ℕ) :
    (constantBorrowTest borrow ws i).eval x =
      (binarySubtractColumns (borrow.eval x) (binaryPadColumns (indexedBoolWord x ws.length i) ws)).2 := by
  induction ws generalizing borrow i with
  | nil => rfl
  | cons w ws ih =>
    rw [constantBorrowTest,ih]
    simp only [List.length_cons,indexedBoolWord,binaryPadColumns,binarySubtractColumns]
    have he : (if w then (BooleanFormula.input i).neg.or borrow else (BooleanFormula.input i).neg.and borrow).eval x =
        decide ((x i).toNat<w.toNat+(borrow.eval x).toNat) := by
      cases w <;> cases hx : x i <;> cases hb : borrow.eval x <;>
        simp [BooleanFormula.eval,hx,hb]
    rw [he]
    rfl

def binaryLessThanConstantFormula (ws : List Bool) : BooleanFormula := constantBorrowTest (.constant false) ws 0

theorem binaryLessThanConstantFormula_size (ws : List Bool) :
    (binaryLessThanConstantFormula ws).size=1+3*ws.length := constantBorrowTest_size ..

theorem binaryLessThanConstantFormula_exact (ws : List Bool) (x : ℕ → Bool) :
    (binaryLessThanConstantFormula ws).eval x=true ↔
      binaryValueLE (indexedBoolWord x ws.length 0)<binaryValueLE ws := by
  rw [binaryLessThanConstantFormula,constantBorrowTest_exact]
  exact binarySubtractColumns_underflow ..

def weightedIntervalFormula (weights : List ℕ) (p i : ℕ) : BooleanFormula :=
  let a := binaryLessThanConstantFormula (binaryWordLE p (weights.take i).sum)
  let b := binaryLessThanConstantFormula (binaryWordLE p (weights.take (i+1)).sum)
  a.neg.and b

theorem weightedIntervalFormula_size (weights : List ℕ) (p i : ℕ) :
    (weightedIntervalFormula weights p i).size=4+6*p := by
  simp only [weightedIntervalFormula,BooleanFormula.size,binaryLessThanConstantFormula_size,binaryWordLE_length]
  omega

private theorem sampleIntegerWeights_interval (weights : List ℕ) (x i : ℕ) :
    sampleIntegerWeights weights x=some i ↔ (weights.take i).sum≤x ∧ x<(weights.take (i+1)).sum := by
  induction weights generalizing x i with
  | nil => simp [sampleIntegerWeights]
  | cons w ws ih =>
    cases i with
    | zero =>
      cases h : sampleIntegerWeights ws (x-w) <;> by_cases he : x<w <;> simp [sampleIntegerWeights,he,h]
    | succ i =>
      by_cases he : x<w
      · simp only [sampleIntegerWeights,if_pos he,Option.some.injEq,List.take_succ_cons,List.sum_cons]
        omega
      · simp only [sampleIntegerWeights,if_neg he,List.take_succ_cons,List.sum_cons]
        have hMap (y : Option ℕ) : y.map Nat.succ=some (i+1) ↔ y=some i := by cases y <;> simp
        rw [hMap,ih]
        omega

theorem weightedIntervalFormula_exact (weights : List ℕ) (p i : ℕ) (x : ℕ → Bool)
    (hp : weights.sum<2^p) :
    (weightedIntervalFormula weights p i).eval x=true ↔
      sampleIntegerWeights weights (binaryValueLE (indexedBoolWord x p 0))=some i := by
  have hsum (i : ℕ) : (weights.take i).sum<2^p := by
    have h : (weights.take i).sum≤weights.sum := by
      rw [← List.take_append_drop i weights,List.sum_append]
      have he : (List.take i (List.take i weights ++ List.drop i weights))=weights.take i := by
        rw [List.take_append_drop]
      rw [he]
      omega
    exact h.trans_lt hp
  rw [weightedIntervalFormula]
  simp only [BooleanFormula.eval,Bool.and_eq_true]
  have he (j : ℕ) := binaryLessThanConstantFormula_exact (binaryWordLE p (weights.take j).sum) x
  simp only [binaryWordLE_length,binaryWordLE_value (hsum _)] at he
  simp only [show ∀ b : Bool, (!b)=true ↔ b≠true by intro b; cases b <;> decide,ne_eq,he,
    sampleIntegerWeights_interval]
  omega

/- The address bound follows the same left-to-right scan as the borrow accumulator. -/
def BooleanFormula.maximumInput : BooleanFormula → ℕ
  | .input i => i+1
  | .constant _ => 0
  | .neg a => a.maximumInput
  | .and a b | .or a b => max a.maximumInput b.maximumInput

private theorem constantBorrowTest_maximumInput (borrow : BooleanFormula) (ws : List Bool) (start w : ℕ)
    (hb : borrow.maximumInput≤w) (hAddr : start+ws.length≤w) :
    (constantBorrowTest borrow ws start).maximumInput≤w := by
  induction ws generalizing borrow start with
  | nil => exact hb
  | cons b ws ih =>
    rw [constantBorrowTest]
    apply ih
    · have h : start+1≤w := by simp only [List.length_cons] at hAddr; omega
      cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false,BooleanFormula.maximumInput,max_le_iff] <;> exact ⟨h,hb⟩
    · simp only [List.length_cons] at hAddr
      omega

theorem weightedIntervalFormula_maximumInput (weights : List ℕ) (p i : ℕ) :
    (weightedIntervalFormula weights p i).maximumInput≤p := by
  have h (xs : List Bool) : (binaryLessThanConstantFormula xs).maximumInput≤xs.length :=
    constantBorrowTest_maximumInput (.constant false) xs 0 _ (by simp [BooleanFormula.maximumInput]) (by omega)
  simp only [weightedIntervalFormula,BooleanFormula.maximumInput,max_le_iff]
  exact ⟨by simpa only [binaryWordLE_length] using h (binaryWordLE p (weights.take i).sum),
    by simpa only [binaryWordLE_length] using h (binaryWordLE p (weights.take (i+1)).sum)⟩

end QMA1D

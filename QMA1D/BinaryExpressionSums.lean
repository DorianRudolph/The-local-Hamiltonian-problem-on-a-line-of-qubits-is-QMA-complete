import QMA1D.BinaryExpressionHelpers

/-! Fixed-dimensional sums of charged arithmetic expressions. -/

namespace QMA1D.BinaryRationalExpression

def sumList (es : List BinaryRationalExpression) : BinaryRationalExpression := es.foldr add (inputConstant 0)

def sumFin {n : ℕ} (e : Fin n → BinaryRationalExpression) : BinaryRationalExpression := sumList (List.ofFn e)

theorem sumList_value (es : List BinaryRationalExpression) : (sumList es).value=(es.map value).sum := by
  induction es with
  | nil => exact binaryEncodeRational_exact 0
  | cons a as ih =>
    change a.value+(sumList as).value=a.value+(as.map value).sum
    rw [ih]

@[simp] theorem sumFin_value {n : ℕ} (e : Fin n → BinaryRationalExpression) : (sumFin e).value=∑ i, (e i).value := by
  simp only [sumFin,sumList_value,List.map_ofFn,List.sum_ofFn,Function.comp_def]

theorem sumList_size_le (es : List BinaryRationalExpression) (b : ℕ) (h : ∀ a∈es, a.size≤b) :
    (sumList es).size≤1+es.length*(b+1) := by
  induction es with
  | nil => simp [sumList,inputConstant,size]
  | cons a as ih =>
    have h₀ := h a (List.mem_cons_self ..)
    have h₁ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    change a.size+(sumList as).size+1≤1+(as.length+1)*(b+1)
    rw [Nat.add_mul,one_mul]
    omega

theorem sumFin_size_le {n : ℕ} (e : Fin n → BinaryRationalExpression) (b : ℕ) (h : ∀ i, (e i).size≤b) :
    (sumFin e).size≤1+n*(b+1) := by
  simpa only [sumFin,List.length_ofFn] using sumList_size_le (List.ofFn e) b (fun a ha => by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact h i)

theorem sumList_bounded (es : List BinaryRationalExpression) (w : ℕ) (hw : 0<w)
    (h : ∀ a∈es, a.literalsBounded w) : (sumList es).literalsBounded w := by
  induction es with
  | nil => exact inputConstant_bound 0 w (ratFitsBits_mono hw (by unfold RatFitsBits; decide : RatFitsBits 1 (0:ℚ)))
  | cons a as ih => exact ⟨h a (List.mem_cons_self ..),ih (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

theorem sumFin_bounded {n : ℕ} (e : Fin n → BinaryRationalExpression) (w : ℕ) (hw : 0<w)
    (h : ∀ i, (e i).literalsBounded w) : (sumFin e).literalsBounded w :=
  sumList_bounded (List.ofFn e) w hw (fun a ha => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha; exact h i)

def pow (a : BinaryRationalExpression) : ℕ → BinaryRationalExpression
  | 0 => inputConstant 1
  | k+1 => (pow a k).mul a

@[simp] theorem pow_value (a : BinaryRationalExpression) (k : ℕ) : (a.pow k).value=a.value^k := by
  induction k with
  | zero => simp [pow]
  | succ k ih => simp only [pow,mul_value,ih,pow_succ]

theorem pow_size (a : BinaryRationalExpression) (k : ℕ) : (a.pow k).size=1+k*(a.size+1) := by
  induction k with
  | zero => simp [pow,inputConstant,size]
  | succ k ih =>
    change (a.pow k).size+a.size+1=1+(k+1)*(a.size+1)
    rw [ih,Nat.add_mul,one_mul]
    omega

theorem pow_bounded (a : BinaryRationalExpression) (k w : ℕ) (hw : 0<w) (h : a.literalsBounded w) :
    (a.pow k).literalsBounded w := by
  induction k with
  | zero => exact inputConstant_bound 1 w (ratFitsBits_mono hw (by unfold RatFitsBits; decide : RatFitsBits 1 (1:ℚ)))
  | succ k ih => exact ⟨ih,h⟩

end QMA1D.BinaryRationalExpression

import QMA1D.SelectorAddressSchedule

/-! Address arithmetic for the gates of each dyadic comparison. -/

namespace QMA1D

def selectorNegation (i base : ℕ) : List ReversibleBitGate :=
  [.copy i base,.copy base (base+1),.flip (base+1)]

def selectorCombine (b : Bool) (lo hi out : ℕ) : List ReversibleBitGate :=
  (if b then [.copy lo out,.copy hi out] else [])++[.andInto lo hi out]

private theorem selectorCompileStep (b : Bool) (i w : ℕ) (f : BooleanFormula) :
    let F := f.compileReversible (w+2)
    let G := (if b then (BooleanFormula.input i).neg.or f else (BooleanFormula.input i).neg.and f)
    G.compileReversible w =
      ⟨selectorNegation i w++F.gates++selectorCombine b (w+1) F.result F.next,F.next,F.next+1⟩ := by
  dsimp only
  rw [BooleanFormula.compileReversible_binary]
  simp only [selectorNegation,selectorCombine,BooleanFormula.compileReversible,List.cons_append,
    List.nil_append,List.append_assoc]

def selectorNegations (start base : ℕ) : ℕ → List ReversibleBitGate
  | 0 => []
  | n+1 => selectorNegations (start+1) base n++selectorNegation start (base+2*n)

def selectorCombines (lo prev : ℕ) : List Bool → List ReversibleBitGate
  | [] => []
  | b::bs =>
    selectorCombine b lo prev (prev+1)++selectorCombines (lo-2) (prev+1) bs

private theorem selectorCombine_append (i : ℕ) (b : Bool) (bs : List Bool)
    (w : ℕ) (f : BooleanFormula) :
    let F := f.compileReversible (w+2*(bs.length+1))
    let θ := constantBorrowTest f (b::bs) i
    θ.compileReversible w =
      ⟨selectorNegations i w (bs.length+1)++F.gates++
        selectorCombines (w+2*bs.length+1) F.result (b::bs),
        F.result+(bs.length+1),F.next+(bs.length+1)⟩ := by
  induction bs generalizing i w f b with
  | nil =>
    simp only [List.length_nil,Nat.zero_add,constantBorrowTest,selectorNegations,List.nil_append,
      Nat.mul_zero,Nat.add_zero,selectorCombines,List.append_nil,selectorCompileStep]
    have h := f.compileReversible_last (w+2)
    rw [h]
  | cons c bs ih =>
    let G := if b then (BooleanFormula.input i).neg.or f else (BooleanFormula.input i).neg.and f
    let base := w+2*(bs.length+1)
    let F := f.compileReversible (w+2*((c::bs).length+1))
    have hBase : base+2=w+2*((c::bs).length+1) := by
      simp only [base,List.length_cons,Nat.mul_succ,Nat.add_assoc]
    have hFirst : G.compileReversible base=
        ⟨selectorNegation i base++F.gates++selectorCombine b (base+1) F.result F.next,F.next,F.next+1⟩ := by
      simpa only [G,F,hBase] using selectorCompileStep b i base f
    have hF : F.result+1=F.next := f.compileReversible_last _
    have he : base+1-2=w+2*bs.length+1 := by
      simp only [base,Nat.mul_succ]
      omega
    let pre := selectorNegations (i+1) w (bs.length+1)
    let lo := w+2*bs.length+1
    change (constantBorrowTest G (c::bs) (i+1)).compileReversible w=_
    rw [ih (i+1) c w G]
    change ReversibleFormulaProgram.mk
      (pre++(G.compileReversible base).gates++
        selectorCombines lo (G.compileReversible base).result (c::bs))
      ((G.compileReversible base).result+(bs.length+1))
      ((G.compileReversible base).next+(bs.length+1)) =
      ReversibleFormulaProgram.mk
        ((pre++selectorNegation i base)++F.gates++
          (selectorCombine b (base+1) F.result (F.result+1)++
            selectorCombines (base+1-2) (F.result+1) (c::bs)))
        (F.result+((c::bs).length+1)) (F.next+((c::bs).length+1))
    rw [hFirst,hF,he]
    simp only [List.length_cons,List.append_assoc,lo]
    congr 1 <;> omega

theorem compileSelectorComparison_schedule (bits : List Bool) (w : ℕ) :
    (binaryLessThanConstantFormula bits).compileReversible w=
      ⟨selectorNegations 0 w bits.length++
        selectorCombines (w+2*(bits.length-1)+1) (w+2*bits.length) bits,
        w+3*bits.length,w+3*bits.length+1⟩ := by
  cases bits with
  | nil => rfl
  | cons b bs =>
    have h := selectorCombine_append 0 b bs w (.constant false)
    change (constantBorrowTest (.constant false) (b::bs) 0).compileReversible w=_
    rw [h]
    simp only [BooleanFormula.compileReversible,Bool.false_eq_true,ite_false,List.append_nil,
      List.length_cons,Nat.add_sub_cancel]
    congr 1 <;> omega

def selectorIntervalGates (low high : List Bool) (w : ℕ) : List ReversibleBitGate :=
  let k := low.length
  let a := (binaryLessThanConstantFormula low).compileReversible w
  let h := (binaryLessThanConstantFormula high).compileReversible (w+3*k+2)
  a.gates++[.copy (w+3*k) (w+3*k+1),.flip (w+3*k+1)]++
    h.gates++[.andInto (w+3*k+1) (w+3*k+2+3*high.length) (w+3*k+2+3*high.length+1)]

theorem compileSelectorInterval_schedule (low high : List Bool) (w : ℕ) :
    ((binaryLessThanConstantFormula low).neg.and (binaryLessThanConstantFormula high)).compileReversible w =
      ⟨selectorIntervalGates low high w,w+3*low.length+2+3*high.length+1,
        w+3*low.length+2+3*high.length+1+1⟩ := by
  rw [show (binaryLessThanConstantFormula low).neg.and (binaryLessThanConstantFormula high)=
      (if false then (binaryLessThanConstantFormula low).neg.or (binaryLessThanConstantFormula high)
        else (binaryLessThanConstantFormula low).neg.and (binaryLessThanConstantFormula high)) from rfl,
    BooleanFormula.compileReversible_binary]
  have h (x : ℕ) : 1+(1+x)=2+x := by omega
  simp only [selectorIntervalGates,BooleanFormula.compileReversible,compileSelectorComparison_schedule,
    Bool.false_eq_true,ite_false,List.append_nil,Nat.add_assoc,h]

theorem selectorNegations_indexed (start base n : ℕ) :
    selectorNegations start base n =
      (List.range n).flatMap (fun j => selectorNegation (start+(n-1-j)) (base+2*j)) := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [selectorNegations,ih,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    have h (j : ℕ) (hj : j∈List.range n) : start+1+(n-1-j)=start+(n+1-1-j) := by
      have := List.mem_range.mp hj
      omega
    congr 1
    · exact List.flatMap_congr (fun j hj => by rw [h j hj])
    · simp only [Nat.succ_sub_one,Nat.sub_self,Nat.add_zero]

theorem selectorCombines_indexed (lo prev : ℕ) (bits : List Bool) :
    selectorCombines lo prev bits =
      bits.zipIdx.flatMap (fun r => selectorCombine r.1 (lo-2*r.2) (prev+r.2) (prev+r.2+1)) := by
  induction bits generalizing lo prev with
  | nil => rfl
  | cons bit bits ih =>
    rw [selectorCombines,ih,List.zipIdx_cons,List.flatMap_cons]
    simp only [Nat.mul_zero,Nat.sub_zero,Nat.add_zero]
    congr 1
    rw [List.zipIdx_succ,List.flatMap_map]
    apply List.flatMap_congr
    intro x _
    have h : lo-2-2*x.2=lo-2*(x.2+1) := by omega
    have h' : prev+1+x.2=prev+(x.2+1) := by omega
    simp only [Function.comp_def,h,h']

end QMA1D

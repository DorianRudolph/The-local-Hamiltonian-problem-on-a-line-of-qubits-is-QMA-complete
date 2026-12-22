import QMA1D.BinaryDivision

/-! Signed arithmetic on magnitude words with explicit bit-column charges. -/

namespace QMA1D

structure BinaryInteger where
  negative : Bool
  magnitude : List Bool

def BinaryInteger.value (x : BinaryInteger) : ℤ :=
  if x.negative then -(binaryValueLE x.magnitude : ℤ) else binaryValueLE x.magnitude

def BinaryInteger.multiply (x y : BinaryInteger) : BinaryInteger × ℕ :=
  let r := binaryMultiplyColumns x.magnitude y.magnitude
  (⟨x.negative ^^ y.negative,r.1⟩,r.2+1)

def BinaryInteger.add (x y : BinaryInteger) : BinaryInteger × ℕ :=
  let a := x.magnitude
  let b := y.magnitude
  let cols := binaryPadColumns a b
  let budget := 24*cols.length+8
  if x.negative=y.negative then (⟨x.negative,binaryAddLE false cols⟩,budget)
  else
    let d := binarySubtractColumns false cols
    if d.2 then (⟨y.negative,(binarySubtractColumns false (binaryPadColumns b a)).1⟩,budget)
    else (⟨x.negative,d.1⟩,budget)

theorem BinaryInteger.multiply_exact (x y : BinaryInteger) : (x.multiply y).1.value=x.value*y.value := by
  rcases x with ⟨b,a⟩
  rcases y with ⟨c,d⟩
  cases b <;> cases c <;> simp [multiply,value,binaryMultiplyColumns_value,Nat.cast_mul]

private theorem binarySubtract_noBorrow (a b : List Bool)
    (h : (binarySubtractColumns false (binaryPadColumns a b)).2=false) :
    binaryValueLE (binarySubtractColumns false (binaryPadColumns a b)).1+binaryValueLE b=binaryValueLE a := by
  have hr := binarySubtractColumns_value false (binaryPadColumns a b)
  rw [(binaryPadColumns_value a b).1,(binaryPadColumns_value a b).2,h] at hr
  simpa only [Bool.toNat_false,mul_zero,add_zero] using hr

theorem BinaryInteger.add_exact (x y : BinaryInteger) : (x.add y).1.value=x.value+y.value := by
  rcases x with ⟨b,a⟩
  rcases y with ⟨c,d⟩
  let cols := binaryPadColumns a d
  let z := binarySubtractColumns false cols
  let w := binarySubtractColumns false (binaryPadColumns d a)
  have hAdd : binaryValueLE (binaryAddLE false cols)=binaryValueLE a+binaryValueLE d := by
    rw [binaryAddLE_value,(binaryPadColumns_value a d).1,(binaryPadColumns_value a d).2]
    simp only [Bool.toNat_false,zero_add]
  have hZ (h : z.2=false) : (binaryValueLE z.1 : ℤ)+(binaryValueLE d : ℤ)=binaryValueLE a := by
    exact_mod_cast binarySubtract_noBorrow a d h
  have hW (h : z.2=true) : (binaryValueLE w.1 : ℤ)+(binaryValueLE a : ℤ)=binaryValueLE d := by
    have h' := (binarySubtractColumns_underflow a d).mp h
    have hw : w.2=false := by
      by_cases hw : w.2=true
      · exact False.elim ((not_lt_of_ge h'.le) ((binarySubtractColumns_underflow d a).mp hw))
      · exact Bool.eq_false_of_not_eq_true hw
    exact_mod_cast binarySubtract_noBorrow d a hw
  change (((if b=c then (⟨b,binaryAddLE false cols⟩,_) else
      if z.2 then (⟨c,w.1⟩,_) else (⟨b,z.1⟩,_)) : BinaryInteger × ℕ).1).value=
    (if b then -(binaryValueLE a : ℤ) else binaryValueLE a)+(if c then -(binaryValueLE d : ℤ) else binaryValueLE d)
  cases b <;> cases c <;> simp only [Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true,value,hAdd,Nat.cast_add] <;> try ring
  all_goals
    cases hz : z.2
    · simp [hz,value]
      have h := hZ hz
      omega
    · simp [hz,value]
      have h := hW hz
      omega

theorem BinaryInteger.add_size_cost (x y : BinaryInteger) (w : ℕ) (hx : x.magnitude.length≤w)
    (hy : y.magnitude.length≤w) :
    (x.add y).1.magnitude.length≤w+1 ∧ (x.add y).2≤24*w+8 := by
  have h : (binaryPadColumns x.magnitude y.magnitude).length≤w :=
    (binaryPadColumns_length ..).trans_le (max_le hx hy)
  have h' : (binaryPadColumns y.magnitude x.magnitude).length≤w :=
    (binaryPadColumns_length ..).trans_le (max_le hy hx)
  unfold add
  split
  · dsimp only
    rw [binaryAddLE_length]
    exact ⟨Nat.succ_le_succ h,by omega⟩
  · dsimp only
    split <;> simp only [binarySubtractColumns_length]
    · exact ⟨h'.trans (Nat.le_succ _),by omega⟩
    · exact ⟨h.trans (Nat.le_succ _),by omega⟩

theorem BinaryInteger.multiply_size_cost (x y : BinaryInteger) (w : ℕ) (hx : x.magnitude.length≤w)
    (hy : y.magnitude.length≤w) :
    (x.multiply y).1.magnitude.length≤3*w ∧ (x.multiply y).2≤2+w*(24*w+8) := by
  obtain ⟨hL,hC⟩ := binaryMultiplyColumns_size_cost x.magnitude y.magnitude
  refine ⟨hL.trans (by omega),?_⟩
  change (binaryMultiplyColumns x.magnitude y.magnitude).2+1≤_
  calc
    _ ≤ 1+y.magnitude.length*(8*x.magnitude.length+16*y.magnitude.length+8)+1 := Nat.succ_le_succ hC
    _ ≤ 1+w*(8*w+16*w+8)+1 := by gcongr
    _ = _ := by ring

end QMA1D

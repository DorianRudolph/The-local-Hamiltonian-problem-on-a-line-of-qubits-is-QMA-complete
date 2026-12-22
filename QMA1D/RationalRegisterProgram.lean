import QMA1D.BinaryRationalWidth
import QMA1D.BinaryRationalFloor

/-! A charged binary evaluator for straight-line rational register programs. -/

namespace QMA1D

inductive RationalInstruction (r : ℕ) where
  | add (out a b : Fin r)
  | mul (out a b : Fin r)
  | neg (out a : Fin r)
  | inv (out a : Fin r)
  | floor (out a : Fin r)
  | selectNegative (out test a b : Fin r)

def RationalInstruction.run {r : ℕ} (I : RationalInstruction r) (s : Fin r → ℚ) : Fin r → ℚ :=
  match I with
  | .add out a b => Function.update s out (s a+s b)
  | .mul out a b => Function.update s out (s a*s b)
  | .neg out a => Function.update s out (-s a)
  | .inv out a => Function.update s out (s a)⁻¹
  | .floor out a => Function.update s out (⌊s a⌋ : ℚ)
  | .selectNegative out test a b => Function.update s out (if s test<0 then s a else s b)

private def rationalRegisterAccessCost (r : ℕ) (s : Fin r → BinaryRational) : ℕ :=
  8*(r+∑ i, ((s i).numerator.magnitude.length+(s i).denominator.length))+8

def RationalInstruction.runBinary {r : ℕ} (I : RationalInstruction r) (s : Fin r → BinaryRational) :
    (Fin r → BinaryRational) × ℕ :=
  let cost := rationalRegisterAccessCost r s
  match I with
  | .add out a b => let z := (s a).add (s b); (Function.update s out z.1,z.2+cost)
  | .mul out a b => let z := (s a).multiply (s b); (Function.update s out z.1,z.2+cost)
  | .neg out a => (Function.update s out (s a).negate,1+cost)
  | .inv out a => let z := (s a).reciprocal; (Function.update s out z.1,z.2+cost)
  | .floor out a => let z := (s a).floorRational; (Function.update s out z.1,z.2+cost)
  | .selectNegative out test a b =>
    (Function.update s out (if (s test).isNegative then s a else s b),(s test).numerator.magnitude.length+2+cost)

def RationalRegisters.positiveDenominators {r : ℕ} (s : Fin r → BinaryRational) : Prop :=
  ∀ i, 0<binaryValueLE (s i).denominator

def RationalRegisters.fits {r : ℕ} (w : ℕ) (s : Fin r → BinaryRational) : Prop :=
  ∀ i, (s i).numerator.magnitude.length≤w ∧ (s i).denominator.length≤w

theorem RationalInstruction.runBinary_exact {r : ℕ} (I : RationalInstruction r) (s : Fin r → BinaryRational)
    (h : RationalRegisters.positiveDenominators s) :
    let b := (I.runBinary s).1
    RationalRegisters.positiveDenominators b ∧ (fun i => (b i).value)=I.run (fun i => (s i).value) := by
  have update (out : Fin r) (q : BinaryRational) (hq : 0<binaryValueLE q.denominator) :
      RationalRegisters.positiveDenominators (Function.update s out q) ∧
      (fun i => (Function.update s out q i).value)=Function.update (fun i => (s i).value) out q.value := by
    constructor
    · intro i
      by_cases he : i=out
      · subst i; rw [Function.update_self]; exact hq
      · rw [Function.update_of_ne he]; exact h i
    · funext i
      by_cases he : i=out
      · subst i; rw [Function.update_self,Function.update_self]
      · rw [Function.update_of_ne he,Function.update_of_ne he]
  cases I with
  | add out a b =>
    obtain ⟨hb,he⟩ := update out ((s a).add (s b)).1 ((s a).add_positive_denominator (s b) (h a) (h b))
    exact ⟨hb,he.trans (congrArg (Function.update _ out) ((s a).add_exact (s b) (h a) (h b)))⟩
  | mul out a b =>
    obtain ⟨hb,he⟩ := update out ((s a).multiply (s b)).1 ((s a).multiply_positive_denominator (s b) (h a) (h b))
    exact ⟨hb,he.trans (congrArg (Function.update _ out) ((s a).multiply_exact (s b) (h a) (h b)))⟩
  | neg out a =>
    obtain ⟨hb,he⟩ := update out (s a).negate (h a)
    exact ⟨hb,he.trans (congrArg (Function.update _ out) (s a).negate_exact)⟩
  | inv out a =>
    obtain ⟨hr,hd⟩ := (s a).reciprocal_exact (h a)
    obtain ⟨hb,he⟩ := update out (s a).reciprocal.1 hd
    exact ⟨hb,he.trans (congrArg (Function.update _ out) hr)⟩
  | floor out a =>
    have hd : 0<binaryValueLE (s a).floorRational.1.denominator := by
      change 0<binaryValueLE [true]
      decide
    obtain ⟨hb,he⟩ := update out (s a).floorRational.1 hd
    exact ⟨hb,he.trans (congrArg (Function.update _ out) ((s a).floorRational_exact (h a)))⟩
  | selectNegative out test a b =>
    have hTest := (s test).isNegative_exact (h test)
    by_cases hn : (s test).isNegative=true
    · simpa only [runBinary,run,if_pos hn,if_pos (hTest.mp hn)] using update out (s a) (h a)
    · simpa only [runBinary,run,if_neg hn,if_neg (mt hTest.mpr hn)] using update out (s b) (h b)

def rationalInstructionBudget (r w : ℕ) : ℕ :=
  binaryRationalNormalizeBudget (3*w+1)+3*(2+w*(24*w+8))+(72*w+8)+
    (1+w*(16*w+8)+36*w+17)+8*(r+r*(2*w))+8

theorem RationalInstruction.runBinary_cost {r : ℕ} (I : RationalInstruction r) (s : Fin r → BinaryRational)
    (w : ℕ) (h : RationalRegisters.fits w s) : (I.runBinary s).2≤rationalInstructionBudget r w := by
  have hSum : (∑ i, ((s i).numerator.magnitude.length+(s i).denominator.length))≤r*(2*w) := by
    refine (Finset.sum_le_sum (g := fun _ : Fin r => 2*w) (fun i _ => ?_)).trans_eq (by simp)
    obtain ⟨ha,hb⟩ := h i
    omega
  have hAccess : rationalRegisterAccessCost r s≤8*(r+r*(2*w))+8 := by
    unfold rationalRegisterAccessCost
    omega
  cases I with
  | add out a b =>
    have h := (s a).add_cost (s b) w (h a) (h b)
    dsimp only [runBinary,rationalInstructionBudget]
    omega
  | mul out a b =>
    have h := (s a).multiply_cost (s b) w (h a) (h b)
    have hNorm : binaryRationalNormalizeBudget (3*w)≤binaryRationalNormalizeBudget (3*w+1) := by
      unfold binaryRationalNormalizeBudget
      gcongr <;> omega
    dsimp only [runBinary,rationalInstructionBudget]
    omega
  | neg out a =>
    dsimp only [runBinary,rationalInstructionBudget]
    omega
  | inv out a =>
    have hA := (h a).1
    dsimp only [runBinary,BinaryRational.reciprocal,rationalInstructionBudget]
    omega
  | floor out a =>
    have h := (s a).floor_cost w (h a).1 (h a).2
    dsimp only [runBinary,BinaryRational.floorRational,rationalInstructionBudget]
    omega
  | selectNegative out test a b =>
    have hTest := (h test).1
    dsimp only [runBinary,rationalInstructionBudget]
    omega

def rationalProgramRun {r : ℕ} (L : List (RationalInstruction r)) (s : Fin r → ℚ) : Fin r → ℚ :=
  L.foldl (fun s i => i.run s) s

def rationalProgramRunBinary {r : ℕ} (L : List (RationalInstruction r)) (s : Fin r → BinaryRational) :
    (Fin r → BinaryRational) × ℕ :=
  L.foldl (fun s i => let z := i.runBinary s.1; (z.1,s.2+z.2)) (s,0)

theorem rationalProgramRunBinary_exact {r : ℕ} (L : List (RationalInstruction r)) (s : Fin r → BinaryRational)
    (h : RationalRegisters.positiveDenominators s) :
    let R := (rationalProgramRunBinary L s).1
    RationalRegisters.positiveDenominators R ∧ (fun i => (R i).value)=rationalProgramRun L (fun i => (s i).value) := by
  have aux (c : ℕ) :
      let R := (L.foldl (fun s i => let z := i.runBinary s.1; (z.1,s.2+z.2)) (s,c)).1
      RationalRegisters.positiveDenominators R ∧ (fun i => (R i).value)=rationalProgramRun L (fun i => (s i).value) := by
    induction L generalizing s c with
    | nil => exact ⟨h,rfl⟩
    | cons I L ih =>
      obtain ⟨hp,he⟩ := I.runBinary_exact s h
      obtain ⟨hP,hE⟩ := ih (I.runBinary s).1 hp (c+(I.runBinary s).2)
      exact ⟨hP,hE.trans (congrArg (rationalProgramRun L) he)⟩
  exact aux 0

def RationalRegisters.fitsThrough {r : ℕ} (w : ℕ) : List (RationalInstruction r) → (Fin r → BinaryRational) → Prop
  | [], s => RationalRegisters.fits w s
  | I::L, s => RationalRegisters.fits w s ∧ RationalRegisters.fitsThrough w L (I.runBinary s).1

theorem rationalProgramRunBinary_cost {r : ℕ} (L : List (RationalInstruction r)) (s : Fin r → BinaryRational)
    (w : ℕ) (h : RationalRegisters.fitsThrough w L s) :
    (rationalProgramRunBinary L s).2≤L.length*rationalInstructionBudget r w := by
  have aux (c : ℕ) :
      (L.foldl (fun s i => let z := i.runBinary s.1; (z.1,s.2+z.2)) (s,c)).2≤
        c+L.length*rationalInstructionBudget r w := by
    induction L generalizing s c with
    | nil => simp
    | cons I L ih =>
      let R := I.runBinary s
      have hR : R.2≤rationalInstructionBudget r w := I.runBinary_cost s w h.1
      have hr := ih R.1 h.2 (c+R.2)
      change (List.foldl _ (R.1,c+R.2) L).2≤c+(L.length+1)*rationalInstructionBudget r w
      exact hr.trans (by rw [Nat.add_mul,one_mul]; omega)
  simpa only [rationalProgramRunBinary,zero_add] using aux 0

def RationalRegisters.rationalFitsThrough {r : ℕ} (w : ℕ) : List (RationalInstruction r) → (Fin r → ℚ) → Prop
  | [], s => ∀ i, RatFitsBits w (s i)
  | I::L, s => (∀ i, RatFitsBits w (s i)) ∧ RationalRegisters.rationalFitsThrough w L (I.run s)

private theorem RationalInstruction.runBinary_canonical {r : ℕ} (I : RationalInstruction r)
    (s : Fin r → BinaryRational) (h : ∀ i, (s i).Canonical) : ∀ i, ((I.runBinary s).1 i).Canonical := by
  have update (out : Fin r) (q : BinaryRational) (hq : q.Canonical) (i : Fin r) :
      (Function.update s out q i).Canonical := by
    by_cases he : i=out
    · subst i; rw [Function.update_self]; exact hq
    · rw [Function.update_of_ne he]; exact h i
  cases I with
  | add out a b => exact update out _ (BinaryRational.add_canonical (h a) (h b))
  | mul out a b => exact update out _ (BinaryRational.multiply_canonical (h a) (h b))
  | neg out a => exact update out _ (BinaryRational.negate_canonical (h a))
  | inv out a => exact update out _ (BinaryRational.reciprocal_canonical (h a))
  | floor out a =>
    refine update out _ ⟨(s a).floorRational_canonical, ?_, ?_, ?_⟩
    · change binaryCanonicalWord [true]=[true]
      decide
    · change 0<binaryValueLE [true]
      decide
    · change (binaryValueLE (s a).floorRational.1.numerator.magnitude).Coprime 1
      simp
  | selectNegative out test a b =>
    by_cases hT : (s test).isNegative=true
    · simpa only [runBinary,if_pos hT] using update out (s a) (h a)
    · simpa only [runBinary,if_neg hT] using update out (s b) (h b)

theorem rationalProgramRunBinary_canonical {r : ℕ} (L : List (RationalInstruction r)) (s : Fin r → BinaryRational)
    (h : ∀ i, (s i).Canonical) : ∀ i, ((rationalProgramRunBinary L s).1 i).Canonical := by
  have aux (c : ℕ) : ∀ i, ((L.foldl (fun s i => let z := i.runBinary s.1; (z.1,s.2+z.2)) (s,c)).1 i).Canonical := by
    induction L generalizing s c with
    | nil => exact h
    | cons I L ih => exact ih _ (I.runBinary_canonical s h) _
  exact aux 0

theorem RationalRegisters.fitsThrough_of_rational {r : ℕ} (w : ℕ) (L : List (RationalInstruction r))
    (s : Fin r → BinaryRational) (hc : ∀ i, (s i).Canonical)
    (h : RationalRegisters.rationalFitsThrough w L (fun i => (s i).value)) :
    RationalRegisters.fitsThrough w L s := by
  induction L generalizing s with
  | nil => exact fun i => BinaryRational.fits_of_canonical (hc i) (h i)
  | cons I L ih =>
    obtain ⟨_,hRun⟩ := I.runBinary_exact s (fun i => (hc i).2.2.1)
    refine ⟨fun i => BinaryRational.fits_of_canonical (hc i) (h.1 i),?_⟩
    refine ih _ (I.runBinary_canonical s hc) ?_
    rw [hRun]
    exact h.2

theorem rationalProgramRunBinary_cost_of_rational {r : ℕ} (L : List (RationalInstruction r))
    (s : Fin r → BinaryRational) (w : ℕ) (hc : ∀ i, (s i).Canonical)
    (h : RationalRegisters.rationalFitsThrough w L (fun i => (s i).value)) :
    (rationalProgramRunBinary L s).2≤L.length*rationalInstructionBudget r w :=
  rationalProgramRunBinary_cost L s w (RationalRegisters.fitsThrough_of_rational w L s hc h)

end QMA1D

import QMA1D.BinaryExpressionSums
import QMA1D.CoreBisection

/-! Charged evaluation of the isolated core's dyadic ground-energy bracket. -/

namespace QMA1D

open BinaryRationalExpression

set_option maxHeartbeats 1500000

private def binaryCoreMidpoint (x : BinaryRational) : BinaryRationalExpression :=
  ((inputConstant 2).mul (word x)).add (inputConstant 1)

private def binaryCoreCubic (x d : BinaryRationalExpression) : BinaryRationalExpression :=
  (((x.pow 3).sub (((inputConstant 2).mul (x.pow 2)).mul d)).sub
    (((inputConstant 20).mul x).mul (d.pow 2))).add ((inputConstant 24).mul (d.pow 3))

def binaryCoreBisectionStepExpression (p : ℕ) (x : BinaryRational) : BinaryRationalExpression :=
  let t := binaryCoreMidpoint x
  let d := word (binaryTwoPower (p+1))
  .selectNegative (binaryCoreCubic t d).negate (t.sub (inputConstant 1)) t

private theorem binaryCoreCubic_value (x d : BinaryRationalExpression) :
    (binaryCoreCubic x d).value = x.value^3-2*x.value^2*d.value-20*x.value*d.value^2+24*d.value^3 := by
  simp [binaryCoreCubic]

private theorem binaryCoreBisectionStep_value (p : ℕ) (x : BinaryRational)
    (hx : x.value=(coreBisectionIndex p : ℚ)) :
    (binaryCoreBisectionStepExpression p x).value=(coreBisectionIndex (p+1) : ℚ) := by
  let t : ℤ := 2*coreBisectionIndex p+1
  let d : ℤ := 2^(p+1)
  have ht : (binaryCoreMidpoint x).value=(t : ℚ) := by simp [binaryCoreMidpoint,hx,t]
  have hd : (word (binaryTwoPower (p+1))).value=(d : ℚ) := by simp [d,binaryTwoPower_exact]
  have hs : (binaryCoreCubic (binaryCoreMidpoint x) (word (binaryTwoPower (p+1)))).value=(coreScaledCubic t d : ℚ) := by
    rw [binaryCoreCubic_value,ht,hd]
    push_cast [coreScaledCubic]
    rfl
  change (if -(binaryCoreCubic (binaryCoreMidpoint x) (word (binaryTwoPower (p+1)))).value<0 then
    ((binaryCoreMidpoint x).sub (inputConstant 1)).value else (binaryCoreMidpoint x).value)=_
  have hCond : (-(binaryCoreCubic (binaryCoreMidpoint x) (word (binaryTwoPower (p+1)))).value<0) ↔
      0<coreScaledCubic t d := by rw [hs,neg_lt_zero]; exact_mod_cast Iff.rfl
  simp only [hCond,sub_value,ht,inputConstant_value]
  change (if 0<coreScaledCubic t d then (t:ℚ)-1 else (t:ℚ))=((if coreScaledCubic t d≤0 then t else t-1 : ℤ) : ℚ)
  by_cases h : coreScaledCubic t d≤0
  · simp [h,not_lt.mpr h]
  · simp [h,lt_of_not_ge h]

def binaryCoreBisectionIndex : ℕ → BinaryRational × ℕ
  | 0 => (binaryEncodeRational (-5),5)
  | p+1 =>
    let b := binaryCoreBisectionIndex p
    let r := (binaryCoreBisectionStepExpression p b.1).run
    (r.1,b.2+r.2+p+4)

theorem coreBisectionIndex_bits (p : ℕ) : RatFitsBits (p+3) (coreBisectionIndex p : ℚ) :=
  ratFitsBits_intCast _ (coreBisectionIndex_magnitude p) (by omega)

private theorem binaryCoreBisectionStep_bounded (p : ℕ) (x : BinaryRational)
    (h : x.Canonical) (hx : x.value=(coreBisectionIndex p : ℚ)) :
    (binaryCoreBisectionStepExpression p x).literalsBounded (p+6) := by
  let W := p+6
  have hFit : RatFitsBits W x.value := by rw [hx]; exact ratFitsBits_mono (by dsimp only [W]; omega) (coreBisectionIndex_bits p)
  have hC (q : ℚ) (hq : RatFitsBits 5 q) : (inputConstant q).literalsBounded W :=
    inputConstant_bound q W (ratFitsBits_mono (by dsimp only [W]; omega) hq)
  have h1 := hC 1 (by unfold RatFitsBits; decide)
  have h2 := hC 2 (by unfold RatFitsBits; decide)
  have h20 := hC 20 (by unfold RatFitsBits; decide)
  have h24 := hC 24 (by unfold RatFitsBits; decide)
  have ht : (binaryCoreMidpoint x).literalsBounded W := ⟨⟨h2,h,hFit⟩,h1⟩
  have hd : (word (binaryTwoPower (p+1))).literalsBounded W := by
    refine ⟨binaryTwoPower_canonical _,?_⟩
    rw [binaryTwoPower_exact,show (2 : ℚ)^(p+1)=(((2 : ℕ)^(p+1) : ℕ) : ℚ) by norm_cast]
    exact ratFitsBits_natCast _ (Nat.pow_lt_pow_right (by decide) (by dsimp only [W]; omega)) (by dsimp only [W]; omega)
  have hw : 0<W := by dsimp only [W]; omega
  refine ⟨?_,⟨ht,h1⟩,ht⟩
  exact ⟨⟨⟨pow_bounded _ 3 W hw ht,⟨⟨h2,pow_bounded _ 2 W hw ht⟩,hd⟩⟩,
    ⟨⟨h20,ht⟩,pow_bounded _ 2 W hw hd⟩⟩,⟨h24,pow_bounded _ 3 W hw hd⟩⟩

def binaryCoreBisectionBudget (p : ℕ) : ℕ := 5+p*(100*stepBudget (100*(p+7))+p+4)

theorem binaryCoreBisectionIndex_spec (p : ℕ) :
    let R := binaryCoreBisectionIndex p
    R.1.Canonical ∧ R.1.value=(coreBisectionIndex p : ℚ) ∧ R.2≤binaryCoreBisectionBudget p := by
  have hUniform (q : ℕ) (hq : q≤p) :
      let R := binaryCoreBisectionIndex q
      R.1.Canonical ∧ R.1.value=(coreBisectionIndex q : ℚ) ∧ R.2≤5+q*(100*stepBudget (100*(p+7))+p+4) := by
    induction q with
    | zero =>
      refine ⟨binaryEncodeRational_canonical _,?_,?_⟩
      · simp [binaryCoreBisectionIndex,coreBisectionIndex]
      · simp [binaryCoreBisectionIndex]
    | succ q ih =>
      let b := binaryCoreBisectionIndex q
      let e := binaryCoreBisectionStepExpression q b.1
      obtain ⟨hb,hE,hC⟩ := ih (by omega)
      have hB := binaryCoreBisectionStep_bounded q b.1 hb hE
      have hSize : e.size≤100 := by change 78≤100; decide
      obtain ⟨hCan,hExact⟩ := e.run_exact (q+6) hB
      have hW : e.size*(q+6+1)≤100*(p+7) := Nat.mul_le_mul hSize (by omega)
      have hStep := (e.run_cost (q+6) (100*(p+7)) hB hW).trans (Nat.mul_le_mul_right _ hSize)
      refine ⟨hCan,hExact.trans (binaryCoreBisectionStep_value q b.1 hE),?_⟩
      change b.2≤_ at hC
      change b.2+e.run.2+q+4≤_
      rw [Nat.add_mul,one_mul]
      omega
  exact hUniform p le_rfl

end QMA1D

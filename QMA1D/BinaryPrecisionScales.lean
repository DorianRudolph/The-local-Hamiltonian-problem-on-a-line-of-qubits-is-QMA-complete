import QMA1D.BinaryDyadicRound
import QMA1D.RationalTotalBits

/-! Charged ceiling, precision selection, and construction of the resulting dyadic scales. -/

namespace QMA1D

def binaryNatCeil (q : BinaryRational) : List Bool × ℕ :=
  let r := q.negate.floor
  (if r.1.negative then r.1.magnitude else [],r.2+3)

theorem binaryNatCeil_exact (q : BinaryRational) (hq : q.Canonical) :
    binaryValueLE (binaryNatCeil q).1=⌈q.value⌉₊ := by
  let r := q.negate.floor
  have hr := q.negate.floor_exact hq.2.2.1
  rw [q.negate_exact,Int.floor_neg] at hr
  have hf (i : BinaryInteger) : binaryValueLE (if i.negative then i.magnitude else [])=(-i.value).toNat := by
    cases h : i.negative <;> simp [BinaryInteger.value,binaryValueLE,h]
  change binaryValueLE (if r.1.negative then r.1.magnitude else [])=_
  rw [hf,show r.1.value=-⌈q.value⌉ from hr,neg_neg,Int.ceil_toNat]

theorem binaryNatCeil_canonical (q : BinaryRational) :
    binaryCanonicalWord (binaryNatCeil q).1=(binaryNatCeil q).1 := by
  dsimp only [binaryNatCeil]
  split
  · exact q.negate.floorRational_canonical
  · rfl

theorem binaryNatCeil_cost (q : BinaryRational) (w : ℕ) (hq : q.Canonical) (h : RatFitsBits w q.value) :
    (binaryNatCeil q).2≤rationalInstructionBudget 0 w+3 := by
  have hw := BinaryRational.fits_of_canonical hq h
  have hC := q.negate.floor_cost w hw.1 hw.2
  change q.negate.floor.2+3≤_
  unfold rationalInstructionBudget
  omega

def binaryNatCeilRational (q : BinaryRational) : BinaryRational × ℕ :=
  let c := binaryNatCeil q
  (⟨⟨false,c.1⟩,[true]⟩,c.2+2)

theorem binaryNatCeilRational_exact (q : BinaryRational) (hq : q.Canonical) :
    (binaryNatCeilRational q).1.Canonical ∧ (binaryNatCeilRational q).1.value=(⌈q.value⌉₊ : ℚ) := by
  constructor
  · refine ⟨binaryNatCeil_canonical q,?_,?_,?_⟩
    · change binaryCanonicalWord [true]=[true]; decide
    · change 0<binaryValueLE [true]; decide
    · change Nat.Coprime _ 1; simp
  · change ((binaryValueLE (binaryNatCeil q).1 : ℕ) : ℚ)/binaryValueLE [true]=_
    rw [binaryNatCeil_exact q hq]
    norm_num [binaryValueLE]

theorem binaryNatCeil_bits (q : BinaryRational) (w : ℕ) (hq : q.Canonical) (h : RatFitsBits w q.value) :
    (binaryNatCeil q).1.length≤w := by
  have hC := ratFitsBits_natCeil h
  have hN : ⌈q.value⌉₊<2^w := by simpa [RatFitsBits] using hC.1
  have he := binaryNatCeil_exact q hq
  have hLen := binaryCanonicalWord_fits (he ▸ hN : binaryValueLE (binaryNatCeil q).1<2^w)
  simpa only [binaryNatCeil_canonical] using hLen

theorem binaryCanonicalWord_length_log2 (xs : List Bool) (h : 0<binaryValueLE xs) :
    (binaryCanonicalWord xs).length=(binaryValueLE xs).log2+1 := by
  let r := binaryCanonicalWord xs
  have hR : binaryValueLE r=binaryValueLE xs := binaryCanonicalWord_value xs
  have hL : (binaryValueLE xs).log2<r.length := by
    by_contra! hLen
    have hLower := (Nat.le_log2 h.ne').mp hLen
    have hUpper := binaryValueLE_lt_radix r
    rw [hR] at hUpper
    exact (not_le_of_gt hUpper) hLower
  have hU : r.length≤(binaryValueLE xs).log2+1 := binaryCanonicalWord_fits Nat.lt_log2_self
  change r.length≤_ at hU
  change r.length=_
  omega

def binaryCeilDyadicExponent (q : BinaryRational) : ℕ × ℕ :=
  let c := binaryNatCeil q
  let d := binarySubtractColumns false (binaryPadColumns c.1 [true])
  (if d.2 then 0 else (binaryCanonicalWord d.1).length,c.2+14*(c.1.length+1)+4)

theorem binaryCeilDyadicExponent_exact (q : BinaryRational) (hq : q.Canonical) :
    (binaryCeilDyadicExponent q).1=ceilDyadicExponent q.value := by
  let c := binaryNatCeil q
  let cs := binaryPadColumns c.1 [true]
  let d := binarySubtractColumns false cs
  have hc : binaryValueLE c.1=⌈q.value⌉₊ := binaryNatCeil_exact q hq
  have hu : d.2=true ↔ ⌈q.value⌉₊<1 := by
    have h := binarySubtractColumns_underflow c.1 [true]
    simpa only [d,cs,hc,show binaryValueLE [true]=1 from rfl] using h
  have hd := binarySubtractColumns_value false cs
  rw [(binaryPadColumns_value c.1 [true]).1,(binaryPadColumns_value c.1 [true]).2,hc] at hd
  change binaryValueLE d.1+1+0=⌈q.value⌉₊+2^cs.length*d.2.toNat at hd
  change (if d.2 then 0 else (binaryCanonicalWord d.1).length)=_
  unfold ceilDyadicExponent
  by_cases hh : q.value≤1
  · rw [if_pos hh]
    by_cases hD : d.2=true
    · exact if_pos hD
    · rw [if_neg hD]
      have hF : d.2=false := Bool.eq_false_of_not_eq_true hD
      have hz : ⌈q.value⌉₊≤1 := Nat.ceil_le.mpr (by simpa using hh)
      simp only [hF,Bool.toNat_false,mul_zero,add_zero] at hd
      have hZ : binaryValueLE d.1<2^0 := by norm_num; omega
      exact Nat.eq_zero_of_le_zero (binaryCanonicalWord_fits hZ)
  · rw [if_neg hh]
    have hn : 1<⌈q.value⌉₊ := lt_of_not_ge (fun z => hh (by simpa using (Nat.ceil_le.mp z)))
    have hN : ¬d.2=true := fun h => (not_lt_of_ge hn.le) (hu.mp h)
    rw [if_neg hN]
    have hF : d.2=false := Bool.eq_false_of_not_eq_true hN
    simp only [hF,Bool.toNat_false,mul_zero,add_zero] at hd
    rw [binaryCanonicalWord_length_log2 _ (by omega),show binaryValueLE d.1=⌈q.value⌉₊-1 by omega]

theorem binaryCeilDyadicExponent_cost (q : BinaryRational) (w : ℕ) (hq : q.Canonical) (h : RatFitsBits w q.value) :
    (binaryCeilDyadicExponent q).2≤rationalInstructionBudget 0 w+14*(w+1)+7 := by
  have hC := binaryNatCeil_cost q w hq h
  have hN := binaryNatCeil_bits q w hq h
  dsimp only [binaryCeilDyadicExponent]
  omega

def binarySufficientDyadicBits (base : ℕ) (q : BinaryRational) : ℕ := base+q.denominator.length

theorem binarySufficientDyadicBits_exact (base : ℕ) (q : BinaryRational) (hq : q.Canonical) :
    binarySufficientDyadicBits base q=sufficientDyadicBits base q.value := by
  have h := binaryCanonicalWord_length_log2 q.denominator hq.2.2.1
  rw [hq.2.1,← (BinaryRational.canonical_num_den hq).2] at h
  simp only [binarySufficientDyadicBits,sufficientDyadicBits,h,Nat.add_assoc]

def binaryFloorDyadicScale (q : BinaryRational) : BinaryRational × ℕ :=
  let r := q.reciprocal
  let e := binaryCeilDyadicExponent r.1
  let p := binaryTwoPower e.1
  let z := p.reciprocal
  (z.1,r.2+e.2+z.2+2*e.1+4)

theorem binaryFloorDyadicScale_exact (q : BinaryRational) (hq : q.Canonical) :
    (binaryFloorDyadicScale q).1.Canonical ∧ (binaryFloorDyadicScale q).1.value=floorDyadicScale q.value := by
  let r := q.reciprocal
  let e := binaryCeilDyadicExponent r.1
  let p := binaryTwoPower e.1
  have hr := BinaryRational.reciprocal_canonical hq
  have hp := binaryTwoPower_canonical e.1
  refine ⟨BinaryRational.reciprocal_canonical hp,?_⟩
  change p.reciprocal.1.value=_
  have he : e.1=ceilDyadicExponent (1/q.value) := by
    rw [show e.1=ceilDyadicExponent r.1.value from binaryCeilDyadicExponent_exact r.1 hr,
      (q.reciprocal_exact hq.2.2.1).1,one_div]
  rw [(p.reciprocal_exact hp.2.2.1).1,show p.value=(2 : ℚ)^e.1 from binaryTwoPower_exact e.1,
    he,floorDyadicScale]
  simp only [one_div,inv_pow]

theorem binaryFloorDyadicScale_bits (q : BinaryRational) (w : ℕ) (hq : q.Canonical) (h : RatFitsBits w q.value) :
    RatFitsBits (w+1) (binaryFloorDyadicScale q).1.value := by
  rw [(binaryFloorDyadicScale_exact q hq).2]
  let k := ceilDyadicExponent (1/q.value)
  have hk : k≤w := ceilDyadicExponent_le_of_fitsBits (by rw [one_div]; exact ratFitsBits_inv_total h)
  change RatFitsBits (w+1) ((1/2 : ℚ)^k)
  rw [one_div_pow,one_div]
  exact ratFitsBits_mono (Nat.succ_le_succ hk) (ratFitsBits_inv_total (ratFitsBits_two_pow k))

theorem binaryFloorDyadicScale_cost (q : BinaryRational) (w : ℕ) (hq : q.Canonical) (h : RatFitsBits w q.value) :
    (binaryFloorDyadicScale q).2≤rationalInstructionBudget 0 w+18*w+30 := by
  let r := q.reciprocal
  let e := binaryCeilDyadicExponent r.1
  let p := binaryTwoPower e.1
  have hr := BinaryRational.reciprocal_canonical hq
  have hw : RatFitsBits w r.1.value := by rw [show r.1.value=_ from (q.reciprocal_exact hq.2.2.1).1]; exact ratFitsBits_inv_total h
  have heC := binaryCeilDyadicExponent_cost r.1 w hr hw
  change e.2≤_ at heC
  have he : e.1≤w := (binaryCeilDyadicExponent_exact r.1 hr).trans_le (ceilDyadicExponent_le_of_fitsBits hw)
  have hqC : r.2≤w+2 := Nat.add_le_add_right (BinaryRational.fits_of_canonical hq h).1 _
  have hpC : p.reciprocal.2=e.1+3 := by
    change (List.replicate e.1 false++[true]).length+2=_
    simp
  change r.2+e.2+p.reciprocal.2+2*e.1+4≤_
  omega

end QMA1D

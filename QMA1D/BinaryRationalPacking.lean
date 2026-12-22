import QMA1D.BinaryPackedRationalOutput

/-! Clear rational denominators using only binary division and multiplication. -/

namespace QMA1D

theorem binaryDivisionQuotient_value (xs ys : List Bool) (hy : 0<binaryValueLE ys) :
    binaryValueLE (binaryDivideColumns ys xs).quotient=binaryValueLE xs/binaryValueLE ys := by
  obtain ⟨he,h⟩ := binaryDivideColumns_spec xs ys hy
  conv_rhs => rw [he,mul_comm (binaryValueLE (binaryDivideColumns ys xs).quotient),Nat.mul_add_div hy,Nat.div_eq_of_lt h,add_zero]

def binaryClearDenominator (d : List Bool) (q : BinaryRational) : BinaryInteger × ℕ :=
  let k := binaryDivideColumns q.denominator d
  let z := q.numerator.multiply ⟨false,k.quotient⟩
  (z.1,k.cost+z.2+2)

theorem binaryClearDenominator_exact (d : List Bool) (q : BinaryRational) (hq : q.Canonical) :
    (binaryClearDenominator d q).1.value=q.numerator.value*(binaryValueLE d/binaryValueLE q.denominator : ℕ) := by
  unfold binaryClearDenominator
  dsimp only
  rw [BinaryInteger.multiply_exact]
  change _*(binaryValueLE (binaryDivideColumns q.denominator d).quotient : ℤ)=_
  rw [binaryDivisionQuotient_value d q.denominator hq.2.2.1]

theorem binaryClearDenominator_cost (d : List Bool) (q : BinaryRational) (w : ℕ) (h : d.length≤w)
    (hq : q.Canonical) (hf : RatFitsBits w q.value) :
    (binaryClearDenominator d q).2≤1+w*(16*w+8)+2+w*(24*w+8)+4 := by
  let k := binaryDivideColumns q.denominator d
  let z := q.numerator.multiply ⟨false,k.quotient⟩
  obtain ⟨hQ,_,hD⟩ := binaryDivideColumns_cost d q.denominator
  obtain ⟨hn,hd⟩ := BinaryRational.fits_of_canonical hq hf
  have hK : k.quotient.length≤w := hQ.trans_le h
  have hKC : k.cost≤1+w*(16*w+8) := hD.trans (by
    have hTwice : q.denominator.length+d.length≤2*w := by omega
    exact Nat.add_le_add_left (Nat.mul_le_mul h (by omega)) _)
  have hZ := (q.numerator.multiply_size_cost ⟨false,k.quotient⟩ w hn hK).2
  change z.2≤_ at hZ
  change k.cost+z.2+2≤_
  omega

theorem binaryClearDenominator_bits (d : List Bool) (q : BinaryRational) (w : ℕ) (h : d.length≤w)
    (hq : q.Canonical) (hf : RatFitsBits w q.value) : (binaryClearDenominator d q).1.magnitude.length≤3*w := by
  have hQ := (binaryDivideColumns_cost d q.denominator).1.trans_le h
  exact (q.numerator.multiply_size_cost ⟨false,(binaryDivideColumns q.denominator d).quotient⟩ w
    (BinaryRational.fits_of_canonical hq hf).1 hQ).1

def binaryDenominatorProduct (xs : List BinaryRational) : BinaryRational × ℕ :=
  binaryRationalFold .product (xs.map (fun q => binaryIntegerRat ⟨false,q.denominator⟩))

theorem binaryDenominatorProduct_exact (xs : List BinaryRational) :
    (binaryDenominatorProduct xs).1.Canonical ∧ (binaryDenominatorProduct xs).1.value=
      ((xs.map (fun q => binaryValueLE q.denominator)).prod : ℚ) := by
  let L := xs.map (fun q => binaryIntegerRat ⟨false,q.denominator⟩)
  have hL (q : BinaryRational) (h : q∈L) : q.Canonical := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact binaryIntegerRat_canonical _
  obtain ⟨hc,he⟩ := binaryRationalFold_exact .product L hL
  refine ⟨hc,?_⟩
  change (binaryRationalFold .product L).1.value=_
  rw [he]
  change (L.map BinaryRational.value).prod=_
  simp only [L,List.map_map,Function.comp_def,binaryIntegerRat_value,BinaryInteger.value,Bool.false_eq_true,ite_false,
    Int.cast_natCast]
  simpa only [List.map_map,Function.comp_def] using (Nat.cast_list_prod (R := ℚ)
    (xs.map (fun q => binaryValueLE q.denominator))).symm

theorem binaryDenominatorProduct_cost (xs : List BinaryRational) (w : ℕ)
    (h : ∀ q∈xs, q.denominator.length≤w) :
    (binaryDenominatorProduct xs).2≤1+xs.length*(rationalInstructionBudget 0 (1+xs.length*(w+2))+2) := by
  let L := xs.map (fun q => binaryIntegerRat ⟨false,q.denominator⟩)
  have hL (q : BinaryRational) (hq : q∈L) : q.Canonical ∧ RatFitsBits (w+1) q.value := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    exact ⟨binaryIntegerRat_canonical _,binaryIntegerRat_bits _ w (h a ha)⟩
  have h := binaryRationalFold_cost .product L (w+1) (1+xs.length*(w+2)) hL (by simp [L,Nat.add_assoc])
  simpa only [binaryDenominatorProduct,L,List.length_map] using h

theorem binaryDenominatorProduct_bits (xs : List BinaryRational) (w : ℕ)
    (h : ∀ q∈xs, q.denominator.length≤w) :
    (binaryDenominatorProduct xs).1.numerator.magnitude.length≤1+xs.length*(w+2) := by
  let L := xs.map (fun q => binaryIntegerRat ⟨false,q.denominator⟩)
  have hL (q : BinaryRational) (hq : q∈L) : q.Canonical ∧ RatFitsBits (w+1) q.value := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    exact ⟨binaryIntegerRat_canonical _,binaryIntegerRat_bits _ w (h a ha)⟩
  have hBits := binaryRationalFold_bits .product L (w+1) hL
  have hc := (binaryDenominatorProduct_exact xs).1
  have hW : RatFitsBits (1+xs.length*(w+2)) (binaryDenominatorProduct xs).1.value := by
    simpa only [binaryDenominatorProduct,L,List.length_map,Nat.add_assoc] using hBits
  exact (BinaryRational.fits_of_canonical hc hW).1

end QMA1D

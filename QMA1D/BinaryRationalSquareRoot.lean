import QMA1D.BinarySquareRoot
import QMA1D.BinaryDyadicRound
import QMA1D.RationalTotalBits

/-! Dyadic rational square-root approximation implemented on binary columns. -/

namespace QMA1D

def binaryGroupPairs : List Bool → List (Bool × Bool)
  | [] => []
  | [b] => [(b,false)]
  | b::c::bs => (b,c)::binaryGroupPairs bs

theorem binaryGroupPairs_value (bs : List Bool) : binaryPairValue (binaryGroupPairs bs)=binaryValueLE bs := by
  match bs with
  | [] => rfl
  | [b] => simp [binaryGroupPairs,binaryPairValue,binaryValueLE]
  | b::c::bs =>
    simp only [binaryGroupPairs,binaryPairValue,binaryValueLE,binaryGroupPairs_value bs]
    omega

theorem binaryGroupPairs_length (bs : List Bool) : (binaryGroupPairs bs).length≤bs.length := by
  match bs with
  | [] => rfl
  | [b] => exact le_rfl
  | b::c::bs =>
    have h := binaryGroupPairs_length bs
    simp only [binaryGroupPairs,List.length_cons]
    omega

private theorem binaryShiftLE_value (bs : List Bool) (k : ℕ) :
    binaryValueLE (List.replicate k false++bs)=binaryValueLE bs*2^k := by
  induction k with
  | zero => simp
  | succ k ih => simp only [List.replicate_succ,List.cons_append,binaryValueLE,Bool.toNat_false,zero_add,ih,pow_succ]; ring

def binaryRationalSqrtDyadic (x : BinaryRational) (p : ℕ) : BinaryRational × ℕ :=
  let shifted := List.replicate (2*p) false++x.numerator.magnitude
  let D := binaryDivideColumns x.denominator shifted
  let R := binarySquareRoot (binaryGroupPairs D.quotient)
  let raw : BinaryRational := ⟨⟨false,R.root⟩,(binaryTwoPower p).numerator.magnitude⟩
  let S := raw.normalize
  (S.1,D.cost+R.cost+S.2+4*(shifted.length+p+1))

theorem binaryRationalSqrtDyadic_exact (x : BinaryRational) (p : ℕ) (hx : x.Canonical) :
    (binaryRationalSqrtDyadic x p).1.Canonical ∧ (binaryRationalSqrtDyadic x p).1.value=rationalSqrtDyadic x.value p := by
  let shifted := List.replicate (2*p) false++x.numerator.magnitude
  let D := binaryDivideColumns x.denominator shifted
  let R := binarySquareRoot (binaryGroupPairs D.quotient)
  let raw : BinaryRational := ⟨⟨false,R.root⟩,(binaryTwoPower p).numerator.magnitude⟩
  have hr : binaryValueLE raw.denominator=2^p := binaryTwoPower_word_value p
  have hr₀ : 0<binaryValueLE raw.denominator := by rw [hr]; positivity
  refine ⟨BinaryRational.normalize_canonical raw hr₀,?_⟩
  change raw.normalize.1.value=_
  rw [(raw.normalize_exact hr₀).1]
  obtain ⟨he,hL⟩ := binaryDivideColumns_spec shifted x.denominator hx.2.2.1
  have hD : binaryValueLE D.quotient=binaryValueLE shifted/binaryValueLE x.denominator := by
    conv_rhs => rw [he,mul_comm (binaryValueLE D.quotient),Nat.mul_add_div hx.2.2.1,Nat.div_eq_of_lt hL,add_zero]
  have hSq : binaryValueLE R.root=rationalSqrtIndex x.value p := by
    change binaryValueLE (binarySquareRoot (binaryGroupPairs D.quotient)).root=_
    obtain ⟨hn,hden⟩ := BinaryRational.canonical_num_den hx
    rw [binarySquareRoot_exact,binaryGroupPairs_value,hD,rationalSqrtIndex,hn,hden]
    dsimp only [shifted]
    rw [binaryShiftLE_value]
  change ((binaryValueLE R.root : ℕ) : ℚ)/binaryValueLE raw.denominator=_
  rw [hSq,hr,rationalSqrtDyadic,Nat.cast_pow,Nat.cast_ofNat]

def binaryRationalSqrtDyadicBudget (w p : ℕ) : ℕ :=
  let W := w+2*p
  (1+W*(8*(w+W)+8))+(1+W*(16*W+8))+binaryRationalNormalizeBudget (W+1)+4*(W+p+1)

theorem binaryRationalSqrtDyadic_cost (x : BinaryRational) (p w : ℕ) (hx : x.Canonical) (h : RatFitsBits w x.value) :
    (binaryRationalSqrtDyadic x p).2≤binaryRationalSqrtDyadicBudget w p := by
  let W := w+2*p
  let shifted := List.replicate (2*p) false++x.numerator.magnitude
  let D := binaryDivideColumns x.denominator shifted
  let R := binarySquareRoot (binaryGroupPairs D.quotient)
  let raw : BinaryRational := ⟨⟨false,R.root⟩,(binaryTwoPower p).numerator.magnitude⟩
  obtain ⟨hNum,hDen⟩ := BinaryRational.fits_of_canonical hx h
  have hShift : shifted.length≤W := by simp only [shifted,W,List.length_append,List.length_replicate]; omega
  obtain ⟨hQ,_,hD⟩ := binaryDivideColumns_cost shifted x.denominator
  change D.quotient.length=shifted.length at hQ
  change D.cost≤_ at hD
  have hS : D.cost≤1+W*(8*(w+W)+8) := hD.trans (by gcongr)
  have hP : (binaryGroupPairs D.quotient).length≤W := (binaryGroupPairs_length D.quotient).trans (hQ.trans_le hShift)
  obtain ⟨hRL,_,hRC⟩ := binarySquareRoot_cost (binaryGroupPairs D.quotient)
  change R.root.length=_ at hRL
  change R.cost≤_ at hRC
  have hR : R.cost≤1+W*(16*W+8) := hRC.trans (by gcongr)
  have hB : p+1≤W+1 := by dsimp only [W]; omega
  have hRaw : raw.denominator.length=p+1 := by
    change (List.replicate p false++[true]).length=_
    simp
  have hN := raw.normalize_cost (W+1) ((hRL.trans_le hP).trans (Nat.le_succ W)) (hRaw.trans_le hB)
  change D.cost+R.cost+raw.normalize.2+4*(shifted.length+p+1)≤_
  unfold binaryRationalSqrtDyadicBudget
  change _≤(1+W*(8*(w+W)+8))+(1+W*(16*W+8))+binaryRationalNormalizeBudget (W+1)+4*(W+p+1)
  omega

end QMA1D

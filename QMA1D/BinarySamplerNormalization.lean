import QMA1D.BinaryVerifierParameters
import QMA1D.DyadicSamplerBits
import QMA1D.BinaryPackedRationalOutput

/-! Charged calculation of the dyadic sampler's coin count and normalization. -/

namespace QMA1D

open BinaryRationalExpression

set_option maxHeartbeats 1500000

def binaryMagnitudeRational (x : BinaryInteger) : BinaryRational := binaryIntegerRat ⟨false,x.magnitude⟩

theorem binaryMagnitudeRational_exact (x : BinaryInteger) : (binaryMagnitudeRational x).value=(x.value.natAbs : ℚ) := by
  rw [binaryMagnitudeRational,binaryIntegerRat_value]
  change ((binaryValueLE x.magnitude : ℕ) : ℚ)=(x.value.natAbs : ℚ)
  have h : x.value.natAbs=binaryValueLE x.magnitude := by unfold BinaryInteger.value; split <;> simp
  rw [h]

def binarySamplerCount (zs : List BinaryInteger) : ℕ × ℕ :=
  let s := binaryRationalFold .sum (zs.map binaryMagnitudeRational)
  let k := binaryCeilDyadicExponent s.1
  (k.1,s.2+k.2+(zs.map (fun x => x.magnitude.length+1)).sum+1)

def binarySamplerCountBudget (n w : ℕ) : ℕ :=
  let W := 1+n*(w+2)
  1+n*(rationalInstructionBudget 0 W+2)+(rationalInstructionBudget 0 W+14*(W+1)+7)+n*(w+1)+1

private theorem binarySamplerWeightScanBound (zs : List BinaryInteger) (w : ℕ) (hz : ∀ x∈zs, x.magnitude.length≤w) :
    (zs.map (fun x => x.magnitude.length+1)).sum≤zs.length*(w+1) := by
  induction zs with
  | nil => simp
  | cons x zs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
    exact (Nat.add_le_add (Nat.add_le_add_right (hz x (List.mem_cons_self ..)) 1)
      (ih (fun y hy => hz y (List.mem_cons_of_mem _ hy)))).trans_eq (Nat.add_comm ..)

private theorem binaryMagnitudeRational_sum (zs : List BinaryInteger) :
    ((zs.map binaryMagnitudeRational).map BinaryRational.value).sum=(((zs.map BinaryInteger.value).map Int.natAbs).sum : ℚ) := by
  induction zs with
  | nil => rfl
  | cons x zs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,binaryMagnitudeRational_exact,ih]

theorem binarySamplerCount_spec (zs : List BinaryInteger) (w : ℕ) (hz : ∀ x∈zs, x.magnitude.length≤w) :
    let R := binarySamplerCount zs
    R.1=dyadicVerifierSamplingBits (zs.map BinaryInteger.value) ∧ R.1≤1+zs.length*(w+2) ∧ R.2≤binarySamplerCountBudget zs.length w := by
  intro R
  let as := zs.map binaryMagnitudeRational
  let s := binaryRationalFold .sum as
  let k := binaryCeilDyadicExponent s.1
  let W := 1+zs.length*(w+2)
  have hA (a : BinaryRational) (ha : a∈as) : a.Canonical ∧ RatFitsBits (w+1) a.value := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact ⟨binaryIntegerRat_canonical _,binaryIntegerRat_bits _ w (hz x hx)⟩
  have hLen : as.length=zs.length := List.length_map _
  obtain ⟨hs,hV⟩ := binaryRationalFold_exact .sum as (fun a ha => (hA a ha).1)
  have hB := binaryRationalFold_bits .sum as (w+1) hA
  rw [hLen] at hB
  have hC := binaryRationalFold_cost .sum as (w+1) W hA (by rw [hLen])
  rw [hLen] at hC
  have hK := binaryCeilDyadicExponent_exact s.1 hs
  have hKC := binaryCeilDyadicExponent_cost s.1 W hs hB
  have hSum := binarySamplerWeightScanBound zs w hz
  have hAbs := binaryMagnitudeRational_sum zs
  change (as.map BinaryRational.value).sum=_ at hAbs
  change s.1.value=(as.map BinaryRational.value).sum at hV
  refine ⟨?_,hK.trans_le (ceilDyadicExponent_le_of_fitsBits hB),?_⟩
  · change k.1=_
    rw [hK,hV,hAbs,ceilDyadicExponent,dyadicVerifierSamplingBits,Nat.ceil_natCast]
    norm_cast
  · change s.2≤_ at hC
    change k.2≤_ at hKC
    change s.2+k.2+(zs.map (fun x => x.magnitude.length+1)).sum+1≤_
    change _≤1+zs.length*(rationalInstructionBudget 0 W+2)+(rationalInstructionBudget 0 W+14*(W+1)+7)+zs.length*(w+1)+1
    omega

private theorem samplerPower_bound (k w : ℕ) (h : k<w) : RatFitsBits w (binaryTwoPower k).value := by
  rw [binaryTwoPower_exact,show (2 : ℚ)^k=(((2 : ℕ)^k : ℕ) : ℚ) by norm_cast]
  exact ratFitsBits_natCast _ (Nat.pow_lt_pow_right (by decide) h) (Nat.zero_lt_of_lt h)

def binarySamplerNormalization (k p : ℕ) : BinaryRational × ℕ :=
  let R := ((word (binaryTwoPower k)).div (word (binaryTwoPower p))).run
  (R.1,R.2+k+p+4)

theorem binarySamplerNormalization_spec (k p : ℕ) :
    let R := binarySamplerNormalization k p
    let W := k+p+1
    R.1.Canonical ∧ R.1.value=(2 : ℚ)^k/(2 : ℚ)^p ∧ RatFitsBits (4*(W+1)) R.1.value ∧
      R.2≤4*stepBudget (4*(W+1))+k+p+4 := by
  intro R W
  let e := (word (binaryTwoPower k)).div (word (binaryTwoPower p))
  have hL : e.literalsBounded W := ⟨⟨binaryTwoPower_canonical _,samplerPower_bound k W (by dsimp only [W]; omega)⟩,
    binaryTwoPower_canonical _,samplerPower_bound p W (by dsimp only [W]; omega)⟩
  obtain ⟨hc,he⟩ := e.run_exact W hL
  have hS : e.size=4 := rfl
  have hB := e.value_bits W hL
  rw [hS] at hB
  have hC := e.run_cost W (4*(W+1)) hL (by rw [hS])
  rw [hS] at hC
  change e.run.1.Canonical ∧ e.run.1.value=_ ∧ RatFitsBits (4*(W+1)) e.run.1.value ∧ e.run.2+k+p+4≤_
  refine ⟨hc,he.trans ?_,he.symm ▸ hB,?_⟩
  · simp [e,binaryTwoPower_exact]
  · omega

end QMA1D

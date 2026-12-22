import QMA1D.FixedExchangeSamplerComplexity
import QMA1D.BinaryWeightedSampling

/-! A bounded-length binary implementation of the classical weighted Pauli selector. -/

namespace QMA1D

def binaryWordLE : ℕ → ℕ → List Bool
  | 0, _ => []
  | w+1, n => (n%2 == 1)::binaryWordLE w (n/2)

theorem binaryWordLE_length (w n : ℕ) : (binaryWordLE w n).length=w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp only [binaryWordLE,List.length_cons,ih]

theorem binaryWordLE_value {w n : ℕ} (h : n<2^w) : binaryValueLE (binaryWordLE w n)=n := by
  induction w generalizing n with
  | zero =>
    have h₀ : n=0 := by simpa only [pow_zero,Nat.lt_one_iff] using h
    subst n
    rfl
  | succ w ih =>
    have h' : n/2<2^w := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr (by simpa only [pow_succ] using h)
    have hBit : ((n%2 == 1) : Bool).toNat=n%2 := by
      have hN := Nat.mod_lt n (by decide : 0<2)
      by_cases h : n%2=1
      · simp [h]
      · have h₀ : n%2=0 := by omega
        simp [h₀]
    rw [binaryWordLE,binaryValueLE,ih h',hBit,Nat.mod_add_div]

theorem dyadicVerifierSamplingBits_logBound (z : List ℤ) (p N : ℕ)
    (h : ((2 : ℚ)^dyadicVerifierSamplingBits z)/(2 : ℚ)^p≤N) :
    dyadicVerifierSamplingBits z≤p+N.log2+1 := by
  have hQ : (2 : ℚ)^dyadicVerifierSamplingBits z≤(N : ℚ)*2^p := (div_le_iff₀ (by positivity)).mp h
  have hN : (2 : ℕ)^dyadicVerifierSamplingBits z≤N*2^p := by exact_mod_cast hQ
  have hStrict : (2 : ℕ)^dyadicVerifierSamplingBits z<2^(p+N.log2+1) := by
    refine hN.trans_lt ?_
    have h := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n := N)) (Nat.pow_pos (by decide : 0<2) : 0<2^p)
    rwa [← pow_add,show N.log2+1+p=p+N.log2+1 by omega] at h
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<(2 : ℕ))).mp hStrict |>.le

theorem DyadicXYZChain.verifierSamplingBits_fixedExchange {n : ℕ} (H : DyadicXYZChain n)
    (hS : H.toXYZ.scalar=0) (hEx : ∀ e a, H.toXYZ.exchange e a=fixedPhysicalExchange e.val a)
    (hF : ∀ i, Real.sqrt (∑ a, (H.toXYZ.field i a)^2)<2) :
    dyadicVerifierSamplingBits H.coefficientList≤H.exponent+(24*n+5).log2+1 := by
  apply dyadicVerifierSamplingBits_logBound H.coefficientList H.exponent (24*n+5)
  have h:= H.verifierNormalization_fixedExchange hS hEx hF
  change (((2 : ℚ)^dyadicVerifierSamplingBits H.coefficientList/(2 : ℚ)^H.exponent : ℚ) : ℝ)≤24*(n : ℝ)+5 at h
  exact_mod_cast h

def dyadicVerifierSelectBinary (z : List ℤ) (x : List Bool) : Option (ℕ × Bool) × ℕ :=
  let bits := dyadicVerifierSamplingBits z+1
  let ws := z.map fun a => binaryWordLE bits a.natAbs
  let R := binarySampleWeights ws x
  (R.1.map (fun i => (i,decide (z[i]?.getD 0<0))),R.2)

theorem dyadicVerifierSelectBinary_exact (z : List ℤ) (x : Fin (2^dyadicVerifierSamplingBits z)) :
    let b := dyadicVerifierSamplingBits z
    let R := dyadicVerifierSelectBinary z (binaryWordLE b x.val)
    R.1=dyadicVerifierSelect z x ∧ R.2≤1+z.length*(8*(b+1)+8) := by
  intro b R
  let ws := z.map fun a => binaryWordLE (b+1) a.natAbs
  let current := binaryWordLE b x.val
  have hx : binaryValueLE current=x.val := binaryWordLE_value x.isLt
  have hb (a : ℤ) (ha : a∈z) : a.natAbs<2^(b+1) := by
    have h := List.single_le_sum (l := z.map Int.natAbs) (fun u _ => Nat.zero_le u)
      a.natAbs (List.mem_map_of_mem ha)
    have hSum : (z.map Int.natAbs).sum≤2^b := dyadicVerifierSamplingBits_spec z
    refine (h.trans hSum).trans_lt ?_
    rw [pow_succ]
    have h : 0<(2 : ℕ)^b := by positivity
    omega
  have hWs : ws.map binaryValueLE=z.map Int.natAbs := by
    rw [List.map_map]
    exact List.map_congr_left fun a ha => binaryWordLE_value (hb a ha)
  constructor
  · unfold dyadicVerifierSelect
    change (binarySampleWeights ws current).1.map _=_
    rw [binarySampleWeights_exact,hWs,hx]
  · change (binarySampleWeights ws current).2≤_
    have h := binarySampleWeights_cost ws current (b+1)
      (by rw [binaryWordLE_length]; omega) (by intro w hw; obtain ⟨a,_,rfl⟩ := List.mem_map.mp hw; rw [binaryWordLE_length])
    simpa only [ws,List.length_map] using h

end QMA1D

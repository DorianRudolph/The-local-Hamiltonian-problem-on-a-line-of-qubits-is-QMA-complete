import QMA1D.RationalPartIGrowth
import QMA1D.RationalPartIICompiler
import QMA1D.RationalProgramBits

/-! Bit budgets for the drives, input precision, and output meshes of the coefficient programs. -/

namespace QMA1D

def rationalInputBits (n : ℕ) (δ : ℚ) : ℕ := max n.log2 (max δ.num.natAbs.log2 δ.den.log2)

theorem rationalInputBits_gap (n : ℕ) (δ : ℚ) : RatFitsBits (rationalInputBits n δ+1) δ := by
  refine ⟨Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ ?_)),
    Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ ?_))⟩
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem rationalInputBits_nat {n k : ℕ} (h : k≤n) (δ : ℚ) :
    RatFitsBits (rationalInputBits n δ+1) (k : ℚ) := by
  refine ratFitsBits_natCast k (h.trans_lt (Nat.lt_log2_self.trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (le_max_left _ _))))) (by omega)

theorem partIRationalSiteBits_linear (c C : ℚ) (hc : 0<c) (hC : 0<C) :
    ∃ K : ℕ, ∀ (x : PartIRationalSize),
      let η := x.gap/64
      let s := (rationalPathSiteScales x.length c η).2
      let t := (rationalPathSiteScales x.length c η).1
      rationalPathSiteBits x.length η t s C≤K*(rationalInputBits x.length x.gap+1) := by
  let size (x : PartIRationalSize) := rationalInputBits x.length x.gap
  let n (x : PartIRationalSize) := (x.length : ℚ)
  let η (x : PartIRationalSize) := x.gap/64
  let d (x : PartIRationalSize) := c*η x/(n x)^2
  let s (x : PartIRationalSize) := floorDyadicScale (d x)
  let t (x : PartIRationalSize) := (s x)^253
  have hn : LinearRatBits size n := .of_fits fun x => rationalInputBits_nat le_rfl x.gap
  have hn₀ (x : PartIRationalSize) : 0<n x := Nat.cast_pos.mpr (by have := x.length_ge; omega)
  have hη : LinearRatBits size η :=
    (.of_fits (fun x => rationalInputBits_gap x.length x.gap) : LinearRatBits size PartIRationalSize.gap).div
      (.constant 64) (fun _ => by norm_num)
  have hd : LinearRatBits size d := ((LinearRatBits.constant c).mul hη).div (hn.pow 2)
    (fun x => pow_ne_zero _ (hn₀ x).ne')
  have hs : LinearRatBits size s := hd.floorDyadic (fun x => by
    have := hn₀ x
    have := x.gap_pos
    dsimp only [d,η]
    positivity)
  have ht : LinearRatBits size t := hs.pow 253
  have h := (hη.mul ((ht.pow 126).mul (hs.pow 126))).div ((LinearRatBits.constant C).mul hn)
    (fun x => mul_ne_zero hC.ne' (hn₀ x).ne')
  exact h.guardBits 0

theorem partIIComputationBits_linear (c₀ : ℚ) (C p₀ : ℕ) :
    ∃ K : ℕ, ∀ (m : ℕ) (δ : ℚ),
      partIIOutputGrid c₀ δ m≤K*(rationalInputBits m δ+1) ∧
      partIIComputationBits c₀ δ m C p₀≤K*(rationalInputBits m δ+1) := by
  let size (x : ℕ × ℚ) := rationalInputBits x.1 x.2
  let m (x : ℕ × ℚ) := (x.1 : ℚ)
  let n (x : ℕ × ℚ) := (x.1+1 : ℚ)
  let g (x : ℕ × ℚ) := x.2
  let L (x : ℕ × ℚ) := (referenceChainLength x.1 : ℚ)
  let ε (x : ℕ × ℚ) := partIIProgramScale c₀ x.2 x.1
  let α := partIIEnergyScale c₀
  have hm : LinearRatBits size m := .of_fits fun x => rationalInputBits_nat le_rfl x.2
  have hn : LinearRatBits size n := hm.add (.constant 1)
  have hg : LinearRatBits size g := .of_fits fun x => rationalInputBits_gap x.1 x.2
  have hL : LinearRatBits size L := by
    simpa only [L,referenceChainLength,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,m] using
      ((LinearRatBits.constant 13).mul hm).add (.constant 3)
  have hn₀ (x : ℕ × ℚ) : n x≠0 := by dsimp only [n]; positivity
  have hL₀ (x : ℕ × ℚ) : L x≠0 := by unfold L referenceChainLength; positivity
  have he : LinearRatBits size ε :=
    (((LinearRatBits.constant c₀).mul (.constant (1/2^90))).mul hg).div (hn.pow 3)
      (fun x => pow_ne_zero _ (hn₀ x))
  have hGridTolerance : LinearRatBits size (fun x => partIIGridTolerance c₀ x.2 x.1) :=
    (((LinearRatBits.constant α).mul (hg.pow 3)).div
      (((LinearRatBits.constant 48).mul (hn.pow 6)).mul hL)
      (fun x => mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (hn₀ x))) (hL₀ x))).minimum
      (.constant (1/64))
  obtain ⟨a,ha⟩ := hGridTolerance.guardBits 0
  have hPow : LinearRatBits size (fun x => (2 : ℚ)^partIIOutputGrid c₀ x.2 x.1) := .twoPow ⟨a,ha⟩
  have hNum : LinearRatBits size (fun x => 1+|ε x|+(ε x)^2) :=
    ((LinearRatBits.constant 1).add he.abs).add (he.pow 2)
  have hC : LinearRatBits size (fun _ => (C+1 : ℚ)) := .constant _
  have hD (x : ℕ × ℚ) : (2 : ℚ)*2^partIIOutputGrid c₀ x.2 x.1*(1+|ε x|+(ε x)^2)*n x*(C+1)≠0 := by
    dsimp only [n]
    positivity
  have hComp : LinearRatBits size (fun x => partIIComputationTolerance c₀ x.2 x.1 C) :=
    (LinearRatBits.constant 1).div (((((LinearRatBits.constant 2).mul hPow).mul hNum).mul hn).mul hC) hD
  obtain ⟨b,hb⟩ := hComp.guardBits p₀
  refine ⟨max a b,fun m δ => ⟨?_,?_⟩⟩
  · exact (ha (m,δ)).trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  · exact (hb (m,δ)).trans (Nat.mul_le_mul_right _ (le_max_right _ _))

private theorem partIRationalNormalizer_isPowerTwo (p : PartIRationalParameters) (n : ℕ) (δ : ℚ) :
    ∃ k : ℕ, partIRationalNormalizer p n δ=(2 : ℚ)^k := by
  unfold partIRationalNormalizer rationalPathSiteScales
  exact ⟨_,rfl⟩

theorem partIRationalNormalizer_bits (p : PartIRationalParameters) (hp : p.positiveScales) :
    ∃ K : ℕ, ∀ x : PartIRationalSize, ∃ d : ℕ,
      partIRationalNormalizer p x.length x.gap=(2 : ℚ)^d ∧ d≤K*(rationalInputBits x.length x.gap+1) := by
  obtain ⟨hG,hs,hS,hM,hR,hB,hγ,hN⟩ := hp
  obtain ⟨A,_,k,h⟩ := partIRationalNormalizer_growth p hG hs hS hM hR hB hγ hN
  let size (x : PartIRationalSize) := rationalInputBits x.length x.gap
  have hL : LinearRatBits size (fun x => (x.length : ℚ)) := .of_fits fun x => rationalInputBits_nat le_rfl x.gap
  have hG' : LinearRatBits size PartIRationalSize.gap := .of_fits fun x => rationalInputBits_gap _ _
  have hV : LinearRatBits size (fun x => A*((x.length : ℚ)/x.gap)^k) :=
    (LinearRatBits.constant A).mul ((hL.div hG' (fun x => x.gap_pos.ne')).pow k)
  obtain ⟨K,hK⟩ := hV
  refine ⟨K,fun x => ?_⟩
  obtain ⟨d,hd⟩ := partIRationalNormalizer_isPowerTwo p x.length x.gap
  refine ⟨d,hd,?_⟩
  have hBits := hK x
  let V := A*((x.length : ℚ)/x.gap)^k
  have hPow : (2 : ℚ)^d≤(2 : ℚ)^ceilDyadicExponent V := by
    refine (hd ▸ h x).trans ?_
    apply (ceilDyadicExponent_spec ?_).1
    exact (one_le_pow₀ (by norm_num : (1 : ℚ)≤2)).trans (hd ▸ h x)
  exact ((pow_right_strictMono₀ (by norm_num : (1 : ℚ)<2)).le_iff_le.mp hPow).trans
    (ceilDyadicExponent_le_of_fitsBits hBits)

theorem partIRationalOutputBits_linear :
    ∃ K : ℕ, ∀ x : PartIRationalSize,
      sufficientDyadicBits 0 (x.gap/64/(xyzCoefficientCount (nPath x.length) : ℚ))≤
        K*(rationalInputBits x.length x.gap+1) := by
  let size (x : PartIRationalSize) := rationalInputBits x.length x.gap
  let n (x : PartIRationalSize) := (x.length : ℚ)
  let e (x : PartIRationalSize) := ((x.length-1 : ℕ) : ℚ)
  let N (x : PartIRationalSize) := (nPath x.length : ℚ)
  let L (x : PartIRationalSize) := (xyzCoefficientCount (nPath x.length) : ℚ)
  have hn : LinearRatBits size n := .of_fits fun x => rationalInputBits_nat le_rfl x.gap
  have he : LinearRatBits size e := .of_fits fun x => rationalInputBits_nat (Nat.sub_le _ _) x.gap
  have hN : LinearRatBits size N := by
    have h := (((LinearRatBits.constant 7).mul hn).add (((LinearRatBits.constant 2).mul (.constant 63)).mul he)).add
      ((LinearRatBits.constant 4096).mul he)
    simpa only [N,nPath,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,n,e] using h
  have hN₀ (x : PartIRationalSize) : 1≤nPath x.length := by unfold nPath; have := x.length_ge; omega
  have hN' : LinearRatBits size (fun x => ((nPath x.length-1 : ℕ) : ℚ)) := by
    have h := hN.add (LinearRatBits.constant (-1))
    convert h using 2
    rw [Nat.cast_sub (hN₀ _),Nat.cast_one,sub_eq_add_neg]
  have hL : LinearRatBits size L := by
    have h := ((LinearRatBits.constant 1).add ((LinearRatBits.constant 3).mul hN')).add
      ((LinearRatBits.constant 3).mul hN)
    simpa only [L,xyzCoefficientCount,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,N] using h
  have hG : LinearRatBits size PartIRationalSize.gap := .of_fits fun x => rationalInputBits_gap _ _
  have hη := hG.div (.constant 64) (fun _ => by norm_num)
  have hL₀ (x : PartIRationalSize) : L x≠0 := by unfold L xyzCoefficientCount; positivity
  exact (hη.div hL hL₀).guardBits 0

end QMA1D

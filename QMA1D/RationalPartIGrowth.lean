import QMA1D.RationalPartICompiler
import QMA1D.RationalScaleGrowth

/-! The effective Part I normalizer grows polynomially in the inverse input promise gap and length. -/

namespace QMA1D

structure PartIRationalSize where
  length : ℕ
  length_ge : 2≤length
  gap : ℚ
  gap_pos : 0<gap
  gap_le : gap≤1

private def PartIRationalSize.scale (s : PartIRationalSize) : ℚ := (s.length : ℚ)/s.gap

private theorem PartIRationalSize.scale_ge (s : PartIRationalSize) : 1≤s.scale := by
  have hn : (1 : ℚ)≤s.length := by exact_mod_cast (show 1≤s.length from (by decide : 1≤2).trans s.length_ge)
  apply (le_div_iff₀ s.gap_pos).mpr
  simpa only [one_mul] using s.gap_le.trans hn

private theorem PartIRationalSize.length_le_scale (s : PartIRationalSize) : (s.length : ℚ)≤s.scale := by
  exact (le_div_iff₀ s.gap_pos).mpr (mul_le_of_le_one_right (Nat.cast_nonneg _) s.gap_le)

private theorem PartIRationalSize.length_growth : PositiveScaleGrowth PartIRationalSize.scale
    (fun s => (s.length : ℚ)) := by
  refine ⟨1,1,zero_lt_one,fun s => ?_⟩
  have hn : (1 : ℚ)≤s.length := by exact_mod_cast (show 1≤s.length from (by decide : 1≤2).trans s.length_ge)
  simp only [pow_one,one_mul]
  exact ⟨zero_lt_one.trans_le hn,s.length_le_scale,
    (div_le_one_of_le₀ hn (Nat.cast_nonneg _)).trans s.scale_ge⟩

private theorem PartIRationalSize.edges_growth : PositiveScaleGrowth PartIRationalSize.scale
    (fun s => ((s.length-1 : ℕ) : ℚ)) := by
  refine ⟨1,1,zero_lt_one,fun s => ?_⟩
  have hn : (1 : ℚ)≤(s.length-1 : ℕ) := by exact_mod_cast (show 1≤s.length-1 by have := s.length_ge; omega)
  simp only [pow_one,one_mul]
  exact ⟨zero_lt_one.trans_le hn,(Nat.cast_le.mpr (Nat.sub_le _ _)).trans s.length_le_scale,
    (div_le_one_of_le₀ hn (Nat.cast_nonneg _)).trans s.scale_ge⟩

private theorem PartIRationalSize.gap_growth : PositiveScaleGrowth PartIRationalSize.scale
    PartIRationalSize.gap := by
  refine ⟨1,1,zero_lt_one,fun s => ?_⟩
  simp only [pow_one,one_mul]
  refine ⟨s.gap_pos,s.gap_le.trans s.scale_ge,?_⟩
  have hn : (1 : ℚ)≤s.length := by exact_mod_cast (show 1≤s.length from (by decide : 1≤2).trans s.length_ge)
  exact div_le_div_of_nonneg_right hn s.gap_pos.le

def partIRationalNormalizer (p : PartIRationalParameters) (n : ℕ) (δ : ℚ) : ℚ :=
  let η := δ/64
  let t := (rationalPathSiteScales n p.siteDrive η).1
  let s := (rationalPathSiteScales n p.siteDrive η).2
  let τ := rationalPathMediatorDrive n p.mediatorDrive η t s p.tableBound p.siteNorm
  let M := rationalPathPerturbationBudget n t s τ p.tableBound p.siteNorm p.mediatorReadNorm p.mediatorSquareNorm
  let Δ := rationalParentPenalty p.parentGap M η
  (2 : ℚ)^ceilDyadicExponent (1+max 0 ((Δ : ℚ)*(n : ℚ)*p.parentNorm+M))

theorem partIRationalCompute_normalizer {p : PartIRationalParameters} {n : ℕ} (hn : 2≤n) (δ : ℚ)
    (H : Fin (n-1) → Matrix (Fin 64) (Fin 64) GaussianRat) :
    (partIRationalCompute p hn δ H).2=partIRationalNormalizer p n δ := rfl

theorem partIRationalNormalizer_growth (p : PartIRationalParameters)
    (hG : 0<p.tableBound) (hcS : 0<p.siteDrive) (hCp : 0<p.siteNorm) (hcM : 0<p.mediatorDrive)
    (hCr : 0<p.mediatorReadNorm) (hB : 0<p.mediatorSquareNorm) (hγ : 0<p.parentGap) (hCN : 0<p.parentNorm) :
    ∃ C : ℚ, 0<C ∧ ∃ k : ℕ, ∀ (s : PartIRationalSize),
      partIRationalNormalizer p s.length s.gap≤C*((s.length : ℚ)/s.gap)^k := by
  let X := PartIRationalSize.scale
  have hx : ∀ s, 1≤X s := PartIRationalSize.scale_ge
  have const' {c : ℚ} (h : 0<c) : PositiveScaleGrowth X (fun _ => c) := PositiveScaleGrowth.constant h
  let n (s : PartIRationalSize) := (s.length : ℚ)
  let N (s : PartIRationalSize) := ((s.length-1 : ℕ) : ℚ)
  let η (s : PartIRationalSize) := s.gap/64
  let s (x : PartIRationalSize) := (rationalPathSiteScales x.length p.siteDrive (η x)).2
  let t (x : PartIRationalSize) := (rationalPathSiteScales x.length p.siteDrive (η x)).1
  let R (x : PartIRationalSize) := n x*(p.siteNorm/(t x)^127)
  let G (x : PartIRationalSize) := p.tableBound/((t x)^126*(s x)^126)
  let r (x : PartIRationalSize) := 1+R x+n x*max 1 (G x)
  let τ (x : PartIRationalSize) := rationalPathMediatorDrive x.length p.mediatorDrive (η x) (t x) (s x)
    p.tableBound p.siteNorm
  let M (x : PartIRationalSize) := rationalPathPerturbationBudget x.length (t x) (s x) (τ x)
    p.tableBound p.siteNorm p.mediatorReadNorm p.mediatorSquareNorm
  let Δ (x : PartIRationalSize) := (rationalParentPenalty p.parentGap (M x) (η x) : ℚ)
  let V (x : PartIRationalSize) := Δ x*n x*p.parentNorm+M x
  have hn : PositiveScaleGrowth X n := PartIRationalSize.length_growth
  have hN : PositiveScaleGrowth X N := PartIRationalSize.edges_growth
  have hη : PositiveScaleGrowth X η := PartIRationalSize.gap_growth.div (const' (by norm_num : (0 : ℚ)<64))
  have hs : PositiveScaleGrowth X s :=
    (((const' hcS).mul hη).div (hn.pow 2)).floorDyadic hx
  have ht : PositiveScaleGrowth X t := hs.pow 253
  have hR : PositiveScaleGrowth X R := hn.mul ((const' hCp).div (ht.pow 127))
  have hG' : PositiveScaleGrowth X G := (const' hG).div ((ht.pow 126).mul (hs.pow 126))
  have hOne := const' (c := 1) zero_lt_one
  have hr : PositiveScaleGrowth X r := (hOne.add hx hR).add hx (hn.mul (hOne.maximum hx hG'))
  have hτ : PositiveScaleGrowth X τ :=
    (((const' hcM).mul hη).div (hr.pow 2)).floorDyadic hx
  have hM : PositiveScaleGrowth X M :=
    ((hN.mul ((const' hB).div (hτ.pow 8191))).add hx hR).add hx
      (hN.mul (((const' hCr).mul hG').div (hτ.pow mStar)))
  have hΔ : PositiveScaleGrowth X Δ :=
    (((((const' (by norm_num : (0 : ℚ)<2)).mul hM).add hx ((hM.pow 2).div hη)).add hx hOne).div
      (const' hγ)).ceilNat hx
  have hV : PositiveScaleGrowth X V := ((hΔ.mul hn).mul (const' hCN)).add hx hM
  have hV₀ (x : PartIRationalSize) : 0<V x := by obtain ⟨_,_,_,h⟩ := hV; exact (h x).1
  obtain ⟨C,k,hC,h⟩ := ((hOne.add hx hV).ceilPowerTwo hx)
  refine ⟨C,hC,k,fun x => ?_⟩
  have HE : partIRationalNormalizer p x.length x.gap=(2 : ℚ)^ceilDyadicExponent (1+V x) := by
    change (2 : ℚ)^ceilDyadicExponent (1+max 0 (V x))=_
    rw [max_eq_right (hV₀ x).le]
  rw [HE]
  exact (h x).2.1

end QMA1D

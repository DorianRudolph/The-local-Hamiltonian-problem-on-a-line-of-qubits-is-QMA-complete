import QMA1D.RationalCompilerPrecisionBits

/-! Uniform binary widths for the exact Part I drive and penalty calculations. -/

namespace QMA1D

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem partIRationalScales_bits (p : PartIRationalParameters) (hp : p.positiveScales) :
    ∃ C : ℕ, ∀ x : PartIRationalSize,
      let b := C*(rationalInputBits x.length x.gap+1)
      let η := x.gap/64
      let S := rationalPathSiteScales x.length p.siteDrive η
      let τ := rationalPathMediatorDrive x.length p.mediatorDrive η S.1 S.2 p.tableBound p.siteNorm
      let M := rationalPathPerturbationBudget x.length S.1 S.2 τ p.tableBound p.siteNorm p.mediatorReadNorm p.mediatorSquareNorm
      RatFitsBits b S.1 ∧ RatFitsBits b S.2 ∧ RatFitsBits b τ ∧ RatFitsBits b M ∧
        RatFitsBits b (rationalParentPenalty p.parentGap M η : ℚ) := by
  obtain ⟨hG,hS,hN,hM,hR,hB,hγ,hP⟩ := hp
  let size (x : PartIRationalSize) := rationalInputBits x.length x.gap
  let n (x : PartIRationalSize) := (x.length : ℚ)
  let e (x : PartIRationalSize) := ((x.length-1 : ℕ) : ℚ)
  let η (x : PartIRationalSize) := x.gap/64
  let s (x : PartIRationalSize) := (rationalPathSiteScales x.length p.siteDrive (η x)).2
  let t (x : PartIRationalSize) := (rationalPathSiteScales x.length p.siteDrive (η x)).1
  let τ (x : PartIRationalSize) := rationalPathMediatorDrive x.length p.mediatorDrive (η x) (t x) (s x) p.tableBound p.siteNorm
  let M (x : PartIRationalSize) := rationalPathPerturbationBudget x.length (t x) (s x) (τ x) p.tableBound
    p.siteNorm p.mediatorReadNorm p.mediatorSquareNorm
  have hn : LinearRatBits size n := .of_fits fun x => rationalInputBits_nat le_rfl x.gap
  have he : LinearRatBits size e := .of_fits fun x => rationalInputBits_nat (Nat.sub_le _ _) x.gap
  have hη : LinearRatBits size η := (.of_fits (fun x => rationalInputBits_gap x.length x.gap) : LinearRatBits size PartIRationalSize.gap).div
    (.constant 64) (fun _ => by norm_num)
  have hn₀ (x : PartIRationalSize) : 0<n x := Nat.cast_pos.mpr (by have := x.length_ge; omega)
  have hη₀ (x : PartIRationalSize) : 0<η x := div_pos x.gap_pos (by norm_num)
  have hs₀ (x : PartIRationalSize) : 0<s x := by unfold s rationalPathSiteScales floorDyadicScale; positivity
  have ht₀ (x : PartIRationalSize) : 0<t x := pow_pos (hs₀ x) _
  have hτ₀ (x : PartIRationalSize) : 0<τ x := by unfold τ rationalPathMediatorDrive floorDyadicScale; positivity
  have hs : LinearRatBits size s := (((LinearRatBits.constant p.siteDrive).mul hη).div (hn.pow 2)
    (fun x => pow_ne_zero _ (hn₀ x).ne')).floorDyadic (fun x => div_pos (mul_pos hS (hη₀ x)) (pow_pos (hn₀ x) _))
  have ht : LinearRatBits size t := hs.pow 253
  let R (x : PartIRationalSize) := n x*(p.siteNorm/(t x)^127)
  let G (x : PartIRationalSize) := p.tableBound/((t x)^126*(s x)^126)
  have hR : LinearRatBits size R := hn.mul ((LinearRatBits.constant p.siteNorm).div (ht.pow 127)
    (fun x => pow_ne_zero _ (ht₀ x).ne'))
  have hG' : LinearRatBits size G := (LinearRatBits.constant p.tableBound).div ((ht.pow 126).mul (hs.pow 126))
    (fun x => mul_ne_zero (pow_ne_zero _ (ht₀ x).ne') (pow_ne_zero _ (hs₀ x).ne'))
  let B (x : PartIRationalSize) := 1+R x+n x*max 1 (G x)
  have hB' : LinearRatBits size B := ((LinearRatBits.constant 1).add hR).add (hn.mul ((LinearRatBits.constant 1).maximum hG'))
  have hB₀ (x : PartIRationalSize) : 0<B x := by
    have H := hn₀ x
    have T := ht₀ x
    have hu : 0≤max (1 : ℚ) (G x) := zero_le_one.trans (le_max_left _ _)
    dsimp only [B,R]
    positivity
  have hτ : LinearRatBits size τ := (((LinearRatBits.constant p.mediatorDrive).mul hη).div (hB'.pow 2)
    (fun x => pow_ne_zero _ (hB₀ x).ne')).floorDyadic (fun x => div_pos (mul_pos hM (hη₀ x)) (pow_pos (hB₀ x) _))
  have hBudget : LinearRatBits size M :=
    (((he.mul ((LinearRatBits.constant p.mediatorSquareNorm).div (hτ.pow 8191) (fun x => pow_ne_zero _ (hτ₀ x).ne'))).add hR).add
      (he.mul (((LinearRatBits.constant p.mediatorReadNorm).mul hG').div (hτ.pow mStar)
        (fun x => pow_ne_zero _ (hτ₀ x).ne'))))
  have hPenalty : LinearRatBits size (fun x => (rationalParentPenalty p.parentGap (M x) (η x) : ℚ)) :=
    ((((LinearRatBits.constant 2).mul hBudget).add ((hBudget.pow 2).div hη (fun x => (hη₀ x).ne'))).add (.constant 1)).div
      (.constant p.parentGap) (fun _ => hγ.ne') |>.natCeil
  obtain ⟨c₁,h₁⟩ := ht
  obtain ⟨c₂,h₂⟩ := hs
  obtain ⟨c₃,h₃⟩ := hτ
  obtain ⟨c₄,h₄⟩ := hBudget
  obtain ⟨c₅,h₅⟩ := hPenalty
  refine ⟨c₁+c₂+c₃+c₄+c₅,?_⟩
  intro x b ηx S τx Mx
  exact ⟨ratFitsBits_mono (Nat.mul_le_mul_right _ (by omega)) (h₁ x),
    ratFitsBits_mono (Nat.mul_le_mul_right _ (by omega)) (h₂ x),
    ratFitsBits_mono (Nat.mul_le_mul_right _ (by omega)) (h₃ x),
    ratFitsBits_mono (Nat.mul_le_mul_right _ (by omega)) (h₄ x),
    ratFitsBits_mono (Nat.mul_le_mul_right _ (by omega)) (h₅ x)⟩

end QMA1D

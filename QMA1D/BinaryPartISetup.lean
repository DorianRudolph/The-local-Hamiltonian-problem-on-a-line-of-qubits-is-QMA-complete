import QMA1D.BinaryPartIScales

/-! Assemble the exact binary parameters used by the Part I coefficient compiler. -/

namespace QMA1D

open BinaryRationalExpression

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure BinaryPartISetup where
  oddDrive : BinaryRational
  evenDrive : BinaryRational
  mediatorDrive : BinaryRational
  parentPenalty : BinaryRational
  sitePrecision : ℕ
  outputPrecision : ℕ
  normalizer : BinaryRational

def binaryPartISetup (p : PartIRationalParameters) (n : ℕ) (g : BinaryRational) : BinaryPartISetup × ℕ :=
  let N := binaryEncodeRational (n : ℚ)
  let E := binaryEncodeRational ((n-1 : ℕ) : ℚ)
  let L := binaryEncodeRational (xyzCoefficientCount (nPath n) : ℚ)
  let η := ((word g).div (inputConstant 64)).run
  let S := binaryPathSiteScales N (binaryEncodeRational p.siteDrive) η.1
  let k := binaryPathSitePrecision N η.1 S.1.1 S.1.2 (binaryEncodeRational p.sitePrecision)
  let τ := binaryPathMediatorDrive N (binaryEncodeRational p.mediatorDrive) η.1 S.1.1 S.1.2
    (binaryEncodeRational p.tableBound) (binaryEncodeRational p.siteNorm)
  let M := (binaryPathPerturbationExpression N E S.1.1 S.1.2 τ.1 (binaryEncodeRational p.tableBound)
    (binaryEncodeRational p.siteNorm) (binaryEncodeRational p.mediatorReadNorm) (binaryEncodeRational p.mediatorSquareNorm)).run
  let Δ := (binaryPathParentPenaltyExpression (binaryEncodeRational p.parentGap) M.1 η.1).runCeil
  let r := ((word η.1).div (word L)).runSufficientBits
  let B := binaryPathNormalizer N Δ.1 (binaryEncodeRational p.parentNorm) M.1
  (⟨S.1.1,S.1.2,τ.1,Δ.1,k.1,r.1,B.1⟩,η.2+S.2+k.2+τ.2+M.2+Δ.2+r.2+B.2+30000*(n+1))

def binaryPartISetupBudget (n w : ℕ) : ℕ :=
  let W := w+1
  let P := binaryPathPerturbationSize*W
  4*stepBudget (4*W)+binaryPathSiteScaleBudget w+(514*stepBudget (514*W)+514*W+1)+
    (2600*stepBudget (2600*W)+rationalInstructionBudget 0 (2600*W)+18*(2600*W)+31)+
    binaryPathPerturbationSize*stepBudget P+(17*stepBudget (17*W)+rationalInstructionBudget 0 (17*W)+5)+
    (4*stepBudget (4*W)+4*W+1)+(23*stepBudget (23*W)+rationalInstructionBudget 0 (23*W)+15*(23*W)+24)+30000*(n+1)

private theorem binaryPartI_count_bits (x : PartIRationalSize) :
    RatFitsBits (rationalInputBits x.length x.gap+1+15) (xyzCoefficientCount (nPath x.length) : ℚ) := by
  let w := rationalInputBits x.length x.gap+1
  have hn : x.length<2^w := Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide)
    (Nat.succ_le_succ (le_max_left _ _)))
  have hL : xyzCoefficientCount (nPath x.length)≤25375*x.length := by
    unfold xyzCoefficientCount nPath
    have := x.length_ge
    omega
  apply ratFitsBits_natCast _ _ (by omega)
  calc
    _ ≤ 25375*x.length := hL
    _ < 2^15*2^w := Nat.mul_lt_mul_of_le_of_lt (by decide : 25375≤2^15) hn (by decide)
    _ = _ := by rw [← pow_add]; congr 1; omega

attribute [local irreducible] binaryPathSiteScales binaryPathSitePrecision binaryPathMediatorDrive binaryPathNormalizer

theorem binaryPartISetup_spec (p : PartIRationalParameters) (hp : p.positiveScales) : ∃ K : ℕ,
    ∀ (x : PartIRationalSize) (g : BinaryRational), g.Canonical → g.value=x.gap →
    let b := K*(rationalInputBits x.length x.gap+1)
    let η := x.gap/64
    let S := rationalPathSiteScales x.length p.siteDrive η
    let τ := rationalPathMediatorDrive x.length p.mediatorDrive η S.1 S.2 p.tableBound p.siteNorm
    let M := rationalPathPerturbationBudget x.length S.1 S.2 τ p.tableBound p.siteNorm p.mediatorReadNorm p.mediatorSquareNorm
    let Δ := rationalParentPenalty p.parentGap M η
    let R := binaryPartISetup p x.length g
    (R.1.oddDrive.Canonical ∧ RatFitsBits b R.1.oddDrive.value ∧ R.1.oddDrive.value=S.1) ∧
    (R.1.evenDrive.Canonical ∧ RatFitsBits b R.1.evenDrive.value ∧ R.1.evenDrive.value=S.2) ∧
    (R.1.mediatorDrive.Canonical ∧ RatFitsBits b R.1.mediatorDrive.value ∧ R.1.mediatorDrive.value=τ) ∧
    (R.1.parentPenalty.Canonical ∧ RatFitsBits b R.1.parentPenalty.value ∧ R.1.parentPenalty.value=(Δ : ℚ)) ∧
    (R.1.normalizer.Canonical ∧ RatFitsBits (23*(b+1)+1) R.1.normalizer.value ∧ R.1.normalizer.value=partIRationalNormalizer p x.length x.gap) ∧
    R.1.sitePrecision=rationalPathSiteBits x.length η S.1 S.2 p.sitePrecision ∧ R.1.sitePrecision≤514*(b+1) ∧
    R.1.outputPrecision=sufficientDyadicBits 0 (η/(xyzCoefficientCount (nPath x.length) : ℚ)) ∧ R.1.outputPrecision≤4*(b+1) ∧
    R.2≤binaryPartISetupBudget x.length b := by
  obtain ⟨C,hWidths⟩ := partIRationalScales_bits p hp
  let params : Fin 9 → ℚ := ![p.siteDrive,p.sitePrecision,p.mediatorDrive,p.tableBound,p.siteNorm,
    p.mediatorReadNorm,p.mediatorSquareNorm,p.parentGap,p.parentNorm]
  obtain ⟨D,hFixed⟩ := finiteRatEntryBits params
  let K := C+D+24
  refine ⟨K,?_⟩
  intro x g hg hge b η S τ M Δ Out
  let n := x.length
  let v := rationalInputBits n x.gap+1
  let N := binaryEncodeRational (n : ℚ)
  let E := binaryEncodeRational ((n-1 : ℕ) : ℚ)
  let L := binaryEncodeRational (xyzCoefficientCount (nPath n) : ℚ)
  let u := ((word g).div (inputConstant 64)).run
  let V := binaryPathSiteScales N (binaryEncodeRational p.siteDrive) u.1
  let k := binaryPathSitePrecision N u.1 V.1.1 V.1.2 (binaryEncodeRational p.sitePrecision)
  let q := binaryPathMediatorDrive N (binaryEncodeRational p.mediatorDrive) u.1 V.1.1 V.1.2
    (binaryEncodeRational p.tableBound) (binaryEncodeRational p.siteNorm)
  let m := (binaryPathPerturbationExpression N E V.1.1 V.1.2 q.1 (binaryEncodeRational p.tableBound)
    (binaryEncodeRational p.siteNorm) (binaryEncodeRational p.mediatorReadNorm) (binaryEncodeRational p.mediatorSquareNorm)).run
  let d := (binaryPathParentPenaltyExpression (binaryEncodeRational p.parentGap) m.1 u.1).runCeil
  let r := ((word u.1).div (word L)).runSufficientBits
  let B := binaryPathNormalizer N d.1 (binaryEncodeRational p.parentNorm) m.1
  have hv : 0<v := by dsimp only [v]; omega
  have hC : C*v≤b := Nat.mul_le_mul_right _ (by dsimp only [K]; omega)
  have hK : 24*v≤b := Nat.mul_le_mul_right _ (by dsimp only [K]; omega)
  have hD : D≤b := (Nat.le_mul_of_pos_right _ hv).trans (Nat.mul_le_mul_right _ (by dsimp only [K]; omega))
  have hW : v+15≤b := by
    rw [show 24*v=(v+23*v) by ring] at hK
    have := Nat.le_mul_of_pos_right 23 hv
    omega
  have hb : 2≤b := by omega
  have hEnc {q : ℚ} (hq : RatFitsBits b q) : (binaryEncodeRational q).Canonical ∧ RatFitsBits b (binaryEncodeRational q).value :=
    ⟨binaryEncodeRational_canonical _,by rwa [binaryEncodeRational_exact]⟩
  have hPar (i : Fin 9) := hEnc (ratFitsBits_mono hD (hFixed i))
  have hN := hEnc (ratFitsBits_mono (by omega : v≤b) (rationalInputBits_nat (k := n) le_rfl x.gap))
  have hE := hEnc (ratFitsBits_mono (by omega : v≤b) (rationalInputBits_nat (Nat.sub_le n 1) x.gap))
  have hL := hEnc (ratFitsBits_mono hW (binaryPartI_count_bits x))
  have hGap : RatFitsBits v g.value := hge.symm ▸ rationalInputBits_gap n x.gap
  have hU : ((word g).div (inputConstant 64)).literalsBounded b :=
    ⟨⟨hg,ratFitsBits_mono (by omega) hGap⟩,inputConstant_bound _ _ (ratFitsBits_mono (by omega) (by norm_num [RatFitsBits] : RatFitsBits 7 (64:ℚ)))⟩
  have hUsize : ((word g).div (inputConstant 64)).size≤4 := le_rfl
  obtain ⟨hUc,hUe,_,hUCost⟩ := ((word g).div (inputConstant 64)).run_spec b 4 hU hUsize
  have hu : u.1.value=η := by exact hUe.trans (by simp [η,hge])
  have hUb : u.1.Canonical ∧ RatFitsBits b u.1.value := by
    refine ⟨hUc,?_⟩
    rw [hu]
    exact ratFitsBits_mono (by omega) (ratFitsBits_div_total (rationalInputBits_gap n x.gap) (by norm_num [RatFitsBits] : RatFitsBits 7 (64:ℚ)))
  obtain ⟨hT,hS,hVe,hVC⟩ := binaryPathSiteScales_spec n b N (binaryEncodeRational p.siteDrive) u.1 hN
    (binaryEncodeRational_exact _) (hPar 0) hUb
  have hVe' : (V.1.1.value,V.1.2.value)=S := by simpa only [V,binaryEncodeRational_exact,hu,S] using hVe
  have ht := congrArg Prod.fst hVe'
  have hs := congrArg Prod.snd hVe'
  change V.1.1.value=S.1 at ht
  change V.1.2.value=S.2 at hs
  obtain ⟨hTW,hSW,hτW,hMW,hΔW⟩ := hWidths x
  have hTv : V.1.1.Canonical ∧ RatFitsBits b V.1.1.value := ⟨hT.1,ht.symm ▸ ratFitsBits_mono hC hTW⟩
  have hSv : V.1.2.Canonical ∧ RatFitsBits b V.1.2.value := ⟨hS.1,hs.symm ▸ ratFitsBits_mono hC hSW⟩
  obtain ⟨hKe,hKw,hKC⟩ := binaryPathSitePrecision_spec n b N u.1 V.1.1 V.1.2 (binaryEncodeRational p.sitePrecision)
    hN (binaryEncodeRational_exact _) hUb hTv hSv (hPar 1)
  obtain ⟨hQc,hQe,_,hQC⟩ := binaryPathMediatorDrive_spec n b N (binaryEncodeRational p.mediatorDrive) u.1 V.1.1 V.1.2
    (binaryEncodeRational p.tableBound) (binaryEncodeRational p.siteNorm) hN (binaryEncodeRational_exact _) (hPar 2) hUb hTv hSv (hPar 3) (hPar 4)
  have hq : q.1.value=τ := by simpa only [q,τ,binaryEncodeRational_exact,ht,hs,hu] using hQe
  have hQv : q.1.Canonical ∧ RatFitsBits b q.1.value := ⟨hQc,hq.symm ▸ ratFitsBits_mono hC hτW⟩
  obtain ⟨hMc,hMe,_,hMC⟩ := binaryPathPerturbationExpression_spec n b N E V.1.1 V.1.2 q.1 (binaryEncodeRational p.tableBound)
    (binaryEncodeRational p.siteNorm) (binaryEncodeRational p.mediatorReadNorm) (binaryEncodeRational p.mediatorSquareNorm)
    hN (binaryEncodeRational_exact _) hE (binaryEncodeRational_exact _) hTv hSv hQv (hPar 3) (hPar 4) (hPar 5) (hPar 6)
  have hm : m.1.value=M := by simpa only [m,M,binaryEncodeRational_exact,ht,hs,hq] using hMe
  have hMv : m.1.Canonical ∧ RatFitsBits b m.1.value := ⟨hMc,hm.symm ▸ ratFitsBits_mono hC hMW⟩
  obtain ⟨hDc,hDe,hDC⟩ := binaryPathParentPenaltyExpression_spec b (binaryEncodeRational p.parentGap) m.1 u.1 hb (hPar 7) hMv hUb
  have hde : d.1.value=(Δ : ℚ) := by simpa only [d,Δ,binaryEncodeRational_exact,hu,hm] using hDe
  have hDv : d.1.Canonical ∧ RatFitsBits b d.1.value := ⟨hDc,hde.symm ▸ ratFitsBits_mono hC hΔW⟩
  have hRsize : ((word u.1).div (word L)).size≤4 := le_rfl
  obtain ⟨hRe,hRw,hRC⟩ := ((word u.1).div (word L)).runSufficientBits_spec b 4 ⟨hUb,hL⟩ hRsize
  obtain ⟨hBc,hBe,hBw,hBC⟩ := binaryPathNormalizer_spec b N d.1 (binaryEncodeRational p.parentNorm) m.1 (by omega) hN hDv (hPar 8) hMv
  refine ⟨⟨hTv.1,hTv.2,ht⟩,⟨hSv.1,hSv.2,hs⟩,⟨hQv.1,hQv.2,hq⟩,⟨hDv.1,hDv.2,hde⟩,⟨hBc,hBw,?_⟩,?_,hKw,?_,hRw,?_⟩
  · change B.1.value=(2 : ℚ)^ceilDyadicExponent (1+Max.max 0 ((Δ:ℚ)*(n:ℚ)*p.parentNorm+M))
    simpa only [B,N,binaryEncodeRational_exact,hde,hm] using hBe
  · change k.1=rationalPathSiteBits n η S.1 S.2 p.sitePrecision
    simpa only [k,binaryEncodeRational_exact,hu,ht,hs] using hKe
  · change r.1=sufficientDyadicBits 0 (η/(xyzCoefficientCount (nPath n) : ℚ))
    simpa only [r,L,div_value,word_value,binaryEncodeRational_exact,hu] using hRe
  · change u.2≤4*stepBudget (4*(b+1)) at hUCost
    change V.2≤_ at hVC
    change k.2≤_ at hKC
    change q.2≤_ at hQC
    change m.2≤_ at hMC
    change d.2≤_ at hDC
    change r.2≤_ at hRC
    change B.2≤_ at hBC
    change u.2+V.2+k.2+q.2+m.2+d.2+r.2+B.2+30000*(n+1)≤_
    dsimp only [binaryPartISetupBudget]
    omega

end QMA1D

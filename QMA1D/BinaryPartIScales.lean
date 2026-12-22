import QMA1D.BinaryExpressionSums
import QMA1D.RationalPartIIntermediateBits

/-! Charged drive, precision, and penalty arithmetic for the Part I compiler. -/

namespace QMA1D

open BinaryRationalExpression

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local irreducible] BinaryRationalExpression.pow BinaryRationalExpression.run

def binaryPathSmallDriveExpression (n c η : BinaryRational) : BinaryRationalExpression :=
  ((word c).mul (word η)).div ((word n).pow 2)

def binaryPathSiteScales (n c η : BinaryRational) : (BinaryRational × BinaryRational) × ℕ :=
  let s := (binaryPathSmallDriveExpression n c η).runFloorDyadic
  let t := ((word s.1).pow 253).run
  ((t.1,s.1),s.2+t.2+1)

def binaryPathSiteScaleBudget (w : ℕ) : ℕ :=
  let W := 10*(w+1)
  10*stepBudget W+rationalInstructionBudget 0 W+18*W+31+507*stepBudget (507*(W+2))+1

theorem binaryPathSiteScales_spec (n₀ w : ℕ) (n c η : BinaryRational)
    (hn : n.Canonical ∧ RatFitsBits w n.value) (hne : n.value=(n₀ : ℚ))
    (hc : c.Canonical ∧ RatFitsBits w c.value) (hη : η.Canonical ∧ RatFitsBits w η.value) :
    let R := binaryPathSiteScales n c η
    let W := 10*(w+1)
    (R.1.1.Canonical ∧ RatFitsBits (507*(W+2)) R.1.1.value) ∧ (R.1.2.Canonical ∧ RatFitsBits (W+1) R.1.2.value) ∧
      (R.1.1.value,R.1.2.value)=rationalPathSiteScales n₀ c.value η.value ∧ R.2≤binaryPathSiteScaleBudget w := by
  intro R W
  let e := binaryPathSmallDriveExpression n c η
  let s := e.runFloorDyadic
  let t := (word s.1).pow 253
  have hw : 0<w := ratFitsBits_pos hn.2
  have hL : e.literalsBounded w := ⟨⟨hc,hη⟩,pow_bounded _ 2 w hw hn⟩
  have hS : e.size≤10 := by simp [e,binaryPathSmallDriveExpression,pow_size]
  obtain ⟨hsc,hse,hSfit,hSC⟩ := e.runFloorDyadic_spec w 10 hL hS
  have hT : t.literalsBounded (W+1) := pow_bounded _ 253 (W+1) (Nat.succ_pos _) ⟨hsc,hSfit⟩
  have hTS : t.size≤507 := by simp [t,pow_size]
  obtain ⟨htc,hte,hTfit,hTC⟩ := t.run_spec (W+1) 507 hT hTS
  simp only [R,binaryPathSiteScales]
  refine ⟨⟨htc,hTfit⟩,⟨hsc,hSfit⟩,?_,?_⟩
  · change (t.run.1.value,s.1.value)=_
    rw [hte,show t.value=s.1.value^253 from pow_value _ _,show s.1.value=_ from hse,rationalPathSiteScales]
    simp [e,binaryPathSmallDriveExpression,hne]
  · change s.2≤_ at hSC
    change t.run.2≤_ at hTC
    change s.2+t.run.2+1≤_
    exact Nat.add_le_add_right (Nat.add_le_add hSC hTC) _

def binaryPathSitePrecisionExpression (n η t s C : BinaryRational) : BinaryRationalExpression :=
  ((word η).mul (((word t).pow 126).mul ((word s).pow 126))).div ((word C).mul (word n))

def binaryPathSitePrecision (n η t s C : BinaryRational) : ℕ × ℕ :=
  (binaryPathSitePrecisionExpression n η t s C).runSufficientBits

theorem binaryPathSitePrecision_spec (n₀ w : ℕ) (n η t s C : BinaryRational)
    (hn : n.Canonical ∧ RatFitsBits w n.value) (hne : n.value=(n₀ : ℚ)) (hη : η.Canonical ∧ RatFitsBits w η.value)
    (ht : t.Canonical ∧ RatFitsBits w t.value) (hs : s.Canonical ∧ RatFitsBits w s.value) (hC : C.Canonical ∧ RatFitsBits w C.value) :
    let R := binaryPathSitePrecision n η t s C
    let W := 514*(w+1)
    R.1=rationalPathSiteBits n₀ η.value t.value s.value C.value ∧ R.1≤W ∧ R.2≤514*stepBudget W+W+1 := by
  intro R W
  let e := binaryPathSitePrecisionExpression n η t s C
  have hw : 0<w := ratFitsBits_pos hn.2
  have hL : e.literalsBounded w := ⟨⟨hη,⟨pow_bounded _ 126 w hw ht,pow_bounded _ 126 w hw hs⟩⟩,hC,hn⟩
  have hS : e.size≤514 := by simp [e,binaryPathSitePrecisionExpression,pow_size]
  obtain ⟨he,hB,hCost⟩ := e.runSufficientBits_spec w 514 hL hS
  refine ⟨?_,hB,hCost⟩
  change e.runSufficientBits.1=_
  rw [he]
  simp [rationalPathSiteBits,e,binaryPathSitePrecisionExpression,hne]

def binaryPathMediatorDriveExpression (n c η t s G C : BinaryRational) : BinaryRationalExpression :=
  let g := (word G).div (((word t).pow 126).mul ((word s).pow 126))
  let R := (word n).mul ((word C).div ((word t).pow 127))
  let r := ((inputConstant 1).add R).add ((word n).mul ((inputConstant 1).max g))
  ((word c).mul (word η)).div (r.pow 2)

def binaryPathMediatorDrive (n c η t s G C : BinaryRational) : BinaryRational × ℕ :=
  (binaryPathMediatorDriveExpression n c η t s G C).runFloorDyadic

theorem binaryPathMediatorDrive_spec (n₀ w : ℕ) (n c η t s G C : BinaryRational)
    (hn : n.Canonical ∧ RatFitsBits w n.value) (hne : n.value=(n₀ : ℚ))
    (hc : c.Canonical ∧ RatFitsBits w c.value) (hη : η.Canonical ∧ RatFitsBits w η.value)
    (ht : t.Canonical ∧ RatFitsBits w t.value) (hs : s.Canonical ∧ RatFitsBits w s.value)
    (hG : G.Canonical ∧ RatFitsBits w G.value) (hC : C.Canonical ∧ RatFitsBits w C.value) :
    let R := binaryPathMediatorDrive n c η t s G C
    let W := 2600*(w+1)
    R.1.Canonical ∧ R.1.value=rationalPathMediatorDrive n₀ c.value η.value t.value s.value G.value C.value ∧
      RatFitsBits (W+1) R.1.value ∧ R.2≤2600*stepBudget W+rationalInstructionBudget 0 W+18*W+31 := by
  intro Out W
  let e := binaryPathMediatorDriveExpression n c η t s G C
  let g := (word G).div (((word t).pow 126).mul ((word s).pow 126))
  let R := (word n).mul ((word C).div ((word t).pow 127))
  let r := ((inputConstant 1).add R).add ((word n).mul ((inputConstant 1).max g))
  have hw : 0<w := ratFitsBits_pos hn.2
  have h₁ := inputConstant_bound 1 w (ratFitsBits_mono hw (by unfold RatFitsBits; decide : RatFitsBits 1 (1:ℚ)))
  have hg : g.literalsBounded w := ⟨hG,pow_bounded _ 126 w hw ht,pow_bounded _ 126 w hw hs⟩
  have hR : R.literalsBounded w := ⟨hn,hC,pow_bounded _ 127 w hw ht⟩
  have hr : r.literalsBounded w := ⟨⟨h₁,hR⟩,hn,max_bounded _ _ h₁ hg⟩
  have hL : e.literalsBounded w := ⟨⟨hc,hη⟩,pow_bounded _ 2 w hw hr⟩
  have hgs : g.size=510 := by simp [g,pow_size]
  have hRs : R.size=260 := by simp [R,pow_size]
  have hrs : r.size=1290 := by
    change (1+R.size+1)+(1+((inputConstant 1).max g).size+1)+1=1290
    rw [hRs,max_size,hgs]
    rfl
  have hSize : e.size≤2600 := by
    change 3+(r.pow 2).size+2≤2600
    rw [pow_size,hrs]
    decide
  obtain ⟨hCan,hExact,hFit,hCost⟩ := e.runFloorDyadic_spec w 2600 hL hSize
  refine ⟨hCan,hExact.trans ?_,hFit,hCost⟩
  simp [e,binaryPathMediatorDriveExpression,rationalPathMediatorDrive,hne]

def binaryPathPerturbationExpression (n N t s τ G C R B : BinaryRational) : BinaryRationalExpression :=
  let g := (word G).div (((word t).pow 126).mul ((word s).pow 126))
  let a := (word N).mul ((word B).div ((word τ).pow 8191))
  let b := (word n).mul ((word C).div ((word t).pow 127))
  let c := (word N).mul (((word R).mul g).div ((word τ).pow mStar))
  (a.add b).add c

def binaryPathPerturbationSize : ℕ := 17200+2*mStar

theorem binaryPathPerturbationExpression_spec (n₀ w : ℕ) (n N t s τ G C R B : BinaryRational)
    (hn : n.Canonical ∧ RatFitsBits w n.value) (hne : n.value=(n₀ : ℚ))
    (hN : N.Canonical ∧ RatFitsBits w N.value) (hNe : N.value=((n₀-1 : ℕ) : ℚ))
    (ht : t.Canonical ∧ RatFitsBits w t.value) (hs : s.Canonical ∧ RatFitsBits w s.value)
    (hτ : τ.Canonical ∧ RatFitsBits w τ.value) (hG : G.Canonical ∧ RatFitsBits w G.value)
    (hC : C.Canonical ∧ RatFitsBits w C.value) (hR : R.Canonical ∧ RatFitsBits w R.value)
    (hB : B.Canonical ∧ RatFitsBits w B.value) :
    let E := binaryPathPerturbationExpression n N t s τ G C R B
    let W := binaryPathPerturbationSize*(w+1)
    E.run.1.Canonical ∧ E.run.1.value=rationalPathPerturbationBudget n₀ t.value s.value τ.value G.value C.value R.value B.value ∧
      RatFitsBits W E.run.1.value ∧ E.run.2≤binaryPathPerturbationSize*stepBudget W := by
  intro E W
  let g := (word G).div (((word t).pow 126).mul ((word s).pow 126))
  let a := (word N).mul ((word B).div ((word τ).pow 8191))
  let b := (word n).mul ((word C).div ((word t).pow 127))
  let c := (word N).mul (((word R).mul g).div ((word τ).pow mStar))
  have hw : 0<w := ratFitsBits_pos hn.2
  have hg : g.literalsBounded w := ⟨hG,pow_bounded _ 126 w hw ht,pow_bounded _ 126 w hw hs⟩
  have ha : a.literalsBounded w := ⟨hN,hB,pow_bounded _ 8191 w hw hτ⟩
  have hb : b.literalsBounded w := ⟨hn,hC,pow_bounded _ 127 w hw ht⟩
  have hc : c.literalsBounded w := ⟨hN,⟨hR,hg⟩,pow_bounded _ mStar w hw hτ⟩
  have hL : E.literalsBounded w := ⟨⟨ha,hb⟩,hc⟩
  have hgSize : g.size=510 := by simp [g,pow_size]
  have haSize : a.size=16388 := by simp [a,pow_size]
  have hbSize : b.size=260 := by simp [b,pow_size]
  have hcSize : c.size=517+2*mStar := by
    simp only [c,mul_size,div_size,pow_size,word_size,hgSize]
    omega
  have hS : E.size≤binaryPathPerturbationSize := by
    change a.size+b.size+1+c.size+1≤_
    rw [haSize,hbSize,hcSize,binaryPathPerturbationSize]
    omega
  obtain ⟨hCan,hExact,hFit,hCost⟩ := E.run_spec w binaryPathPerturbationSize hL hS
  refine ⟨hCan,hExact.trans ?_,hFit,hCost⟩
  simp [E,binaryPathPerturbationExpression,rationalPathPerturbationBudget,hne,hNe]

def binaryPathParentPenaltyExpression (γ M η : BinaryRational) : BinaryRationalExpression :=
  ((((inputConstant 2).mul (word M)).add (((word M).pow 2).div (word η))).add (inputConstant 1)).div (word γ)

theorem binaryPathParentPenaltyExpression_spec (w : ℕ) (γ M η : BinaryRational) (hw : 2≤w)
    (hγ : γ.Canonical ∧ RatFitsBits w γ.value) (hM : M.Canonical ∧ RatFitsBits w M.value)
    (hη : η.Canonical ∧ RatFitsBits w η.value) :
    let E := binaryPathParentPenaltyExpression γ M η
    E.runCeil.1.Canonical ∧ E.runCeil.1.value=(rationalParentPenalty γ.value M.value η.value : ℚ) ∧
      E.runCeil.2≤17*stepBudget (17*(w+1))+rationalInstructionBudget 0 (17*(w+1))+5 := by
  intro E
  have h₁ := inputConstant_bound 1 w (ratFitsBits_mono (by omega) (by unfold RatFitsBits; decide : RatFitsBits 1 (1:ℚ)))
  have h₂ := inputConstant_bound 2 w (ratFitsBits_mono hw (by unfold RatFitsBits; decide : RatFitsBits 2 (2:ℚ)))
  have hL : E.literalsBounded w := ⟨⟨⟨⟨h₂,hM⟩,⟨pow_bounded _ 2 w (by omega) hM,hη⟩⟩,h₁⟩,hγ⟩
  have hSize : E.size=17 := by simp [E,binaryPathParentPenaltyExpression,pow_size]
  obtain ⟨hCan,hExact⟩ := E.runCeil_exact w hL
  have hCost := E.runCeil_cost w (17*(w+1)) hL (by rw [hSize])
  rw [hSize] at hCost
  refine ⟨hCan,hExact.trans ?_,hCost⟩
  simp [E,binaryPathParentPenaltyExpression,rationalParentPenalty]

def binaryPathNormalizerExpression (n Δ p M : BinaryRational) : BinaryRationalExpression :=
  (inputConstant 1).add ((inputConstant 0).max ((((word Δ).mul (word n)).mul (word p)).add (word M)))

def binaryPathNormalizer (n Δ p M : BinaryRational) : BinaryRational × ℕ :=
  let r := (binaryPathNormalizerExpression n Δ p M).run
  let k := binaryCeilDyadicExponent r.1
  (binaryTwoPower k.1,r.2+k.2+k.1+3)

theorem binaryPathNormalizer_spec (w : ℕ) (n Δ p M : BinaryRational) (hw : 0<w)
    (hn : n.Canonical ∧ RatFitsBits w n.value) (hΔ : Δ.Canonical ∧ RatFitsBits w Δ.value)
    (hp : p.Canonical ∧ RatFitsBits w p.value) (hM : M.Canonical ∧ RatFitsBits w M.value) :
    let R := binaryPathNormalizer n Δ p M
    let W := 23*(w+1)
    R.1.Canonical ∧ R.1.value=(2 : ℚ)^ceilDyadicExponent (1+Max.max 0 (Δ.value*n.value*p.value+M.value)) ∧
      RatFitsBits (W+1) R.1.value ∧ R.2≤23*stepBudget W+rationalInstructionBudget 0 W+15*W+24 := by
  intro R W
  let E := binaryPathNormalizerExpression n Δ p M
  let r := E.run
  let k := binaryCeilDyadicExponent r.1
  have h₀ := inputConstant_bound 0 w (ratFitsBits_mono hw (by unfold RatFitsBits; decide : RatFitsBits 1 (0:ℚ)))
  have h₁ := inputConstant_bound 1 w (ratFitsBits_mono hw (by unfold RatFitsBits; decide : RatFitsBits 1 (1:ℚ)))
  have hL : E.literalsBounded w := ⟨h₁,max_bounded _ _ h₀ ⟨⟨⟨hΔ,hn⟩,hp⟩,hM⟩⟩
  have hS : E.size≤23 := by simp [E,binaryPathNormalizerExpression,max_size]
  obtain ⟨hCan,hExact,hFit,hCost⟩ := E.run_spec w 23 hL hS
  have hE := binaryCeilDyadicExponent_exact r.1 hCan
  have hK := hE.trans_le (ceilDyadicExponent_le_of_fitsBits hFit)
  have hKC := binaryCeilDyadicExponent_cost r.1 W hCan hFit
  refine ⟨binaryTwoPower_canonical _,?_,?_,?_⟩
  · change (binaryTwoPower k.1).value=_
    rw [binaryTwoPower_exact,show k.1=_ from hE,show r.1.value=_ from hExact]
    simp [E,binaryPathNormalizerExpression]
  · change RatFitsBits (W+1) (binaryTwoPower k.1).value
    rw [binaryTwoPower_exact]
    exact ratFitsBits_mono (Nat.succ_le_succ hK) (ratFitsBits_two_pow _)
  · change r.2≤23*stepBudget W at hCost
    change k.2≤_ at hKC
    change k.1≤W at hK
    change r.2+k.2+k.1+3≤_
    change _≤23*stepBudget W+rationalInstructionBudget 0 W+15*W+24
    omega

end QMA1D

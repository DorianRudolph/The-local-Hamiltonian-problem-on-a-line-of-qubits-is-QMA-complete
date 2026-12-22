import QMA1D.BinaryHNNParameters
import QMA1D.PolynomialResourceBounds

/-! Shared charged setup for the HNN local matrices and promise thresholds. -/

namespace QMA1D

open BinaryRationalExpression

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure BinaryHNNSetup where
  propagation : BinaryRational
  legality : BinaryRational
  scale : BinaryRational
  precision : ℕ
  lower : BinaryRational
  upper : BinaryRational
  gap : BinaryRational

def binaryHNNWidth (w : ℕ) : ℕ :=
  let v := w+48*(w+1)
  let u := v+48*(v+1)
  u+16*(u+1)+2

def binaryHNNSetup (length duration : ℕ) : BinaryHNNSetup × ℕ :=
  let L := binaryEncodeRational (length : ℚ)
  let N := binaryEncodeRational (duration : ℚ)
  let j := (binaryHNNJExpression L).run
  let d := (binaryHNNDExpression L N j.1).run
  let t := (binaryHNNBExpression d.1 j.1).run
  let p := binaryCeilDyadicExponent t.1
  let B := binaryTwoPower (p.1+1)
  let b := B.reciprocal
  let k := (binaryHNNPExpression L N j.1).runSufficientBits
  let a := (binaryHNNThresholdExpression N B false).run
  let z := (binaryHNNThresholdExpression N B true).run
  let g := ((word z.1).sub (word a.1)).run
  (⟨j.1,d.1,b.1,k.1,a.1,z.1,g.1⟩,j.2+d.2+t.2+p.2+b.2+k.2+a.2+z.2+g.2+p.1+length+duration+5)

def binaryHNNSetupBudget (length duration w : ℕ) : ℕ :=
  let v := w+48*(w+1)
  let u := v+48*(v+1)
  let U := 16*(u+1)
  let W := binaryHNNWidth w
  let q := 20*(W+1)
  48*stepBudget (48*(w+1))+48*stepBudget (48*(v+1))+16*stepBudget U+
    (rationalInstructionBudget 0 U+14*(U+1)+7)+(W+2)+(16*stepBudget (16*(v+1))+16*(v+1)+1)+
    2*(20*stepBudget q)+4*stepBudget (4*(q+1))+U+length+duration+5

attribute [local irreducible] binaryHNNJExpression binaryHNNDExpression binaryHNNBExpression binaryHNNPExpression
  binaryHNNThresholdExpression binaryCeilDyadicExponent

theorem binaryHNNSetup_spec (length duration : ℕ) :
    let w := length+duration+18
    let W := binaryHNNWidth w
    let T := hnnCompileRationalThresholds length duration
    let R := binaryHNNSetup length duration
    (R.1.propagation.Canonical ∧ R.1.propagation.value=hnnCompilePropagationWeight length ∧
      RatFitsBits W R.1.propagation.value) ∧
    (R.1.legality.Canonical ∧ R.1.legality.value=hnnCompileParentWeight length duration ∧
      RatFitsBits W R.1.legality.value) ∧
    (R.1.scale.Canonical ∧ R.1.scale.value=(2*hnnCompileNormalizer length duration)⁻¹ ∧
      RatFitsBits W R.1.scale.value) ∧
    (R.1.precision=hnnCompileGatePrecision length duration ∧ R.1.precision≤16*(w+48*(w+1)+1)) ∧
    (R.1.lower.Canonical ∧ R.1.lower.value=T.1 ∧ RatFitsBits (20*(W+1)) R.1.lower.value) ∧
    (R.1.upper.Canonical ∧ R.1.upper.value=T.2 ∧ RatFitsBits (20*(W+1)) R.1.upper.value) ∧
    (R.1.gap.Canonical ∧ R.1.gap.value=T.2-T.1 ∧ RatFitsBits (4*(20*(W+1)+1)) R.1.gap.value) ∧
    R.2≤binaryHNNSetupBudget length duration w := by
  intro w W T Out
  let L := binaryEncodeRational (length : ℚ)
  let N := binaryEncodeRational (duration : ℚ)
  let j := (binaryHNNJExpression L).run
  let d := (binaryHNNDExpression L N j.1).run
  let t := (binaryHNNBExpression d.1 j.1).run
  let p := binaryCeilDyadicExponent t.1
  let B := binaryTwoPower (p.1+1)
  let b := B.reciprocal
  let k := (binaryHNNPExpression L N j.1).runSufficientBits
  let a := (binaryHNNThresholdExpression N B false).run
  let z := (binaryHNNThresholdExpression N B true).run
  let G := (word z.1).sub (word a.1)
  let g := G.run
  let v := w+48*(w+1)
  let u := v+48*(v+1)
  let U := 16*(u+1)
  let q := 20*(W+1)
  have hw : 18≤w := by dsimp only [w]; omega
  have hCast (n : ℕ) (hn : n≤w) : RatFitsBits w (n : ℚ) :=
    ratFitsBits_natCast _ (hn.trans_lt Nat.lt_two_pow_self) (by omega)
  have hLf : L.Canonical ∧ RatFitsBits w L.value :=
    ⟨binaryEncodeRational_canonical _,(binaryEncodeRational_exact _).symm ▸ hCast length (by dsimp only [w]; omega)⟩
  have hNf : N.Canonical ∧ RatFitsBits w N.value :=
    ⟨binaryEncodeRational_canonical _,(binaryEncodeRational_exact _).symm ▸ hCast duration (by dsimp only [w]; omega)⟩
  have hLe : L.value=length := binaryEncodeRational_exact _
  have hNe : N.value=duration := binaryEncodeRational_exact _
  have hLift {x : BinaryRational} {r s : ℕ} (h : x.Canonical ∧ RatFitsBits r x.value) (hrs : r≤s) :
      x.Canonical ∧ RatFitsBits s x.value := ⟨h.1,ratFitsBits_mono hrs h.2⟩
  obtain ⟨hJc,hJe,hJf,hJC⟩ := binaryHNNJExpression_spec L length w hw hLf hLe
  have hJv : j.1.Canonical ∧ RatFitsBits v j.1.value := hLift ⟨hJc,hJf⟩ (Nat.le_add_left ..)
  have hwv : w≤v := Nat.le_add_right ..
  have hv : 18≤v := hw.trans hwv
  obtain ⟨hDc,hDe,hDf,hDC⟩ := binaryHNNDExpression_spec L N j.1 length duration v hv
    (hLift hLf hwv) (hLift hNf hwv) hJv hLe hNe hJe
  have hvu : v≤u := Nat.le_add_right ..
  have hDu : d.1.Canonical ∧ RatFitsBits u d.1.value := hLift ⟨hDc,hDf⟩ (Nat.le_add_left ..)
  obtain ⟨hTc,hTe,hTf,hTC⟩ := binaryHNNBExpression_spec d.1 j.1 length duration u (hv.trans hvu)
    hDu (hLift hJv hvu) hDe hJe
  have hp : p.1=ceilDyadicExponent (hnnCompileBondBudget length duration) :=
    (binaryCeilDyadicExponent_exact t.1 hTc).trans (congrArg ceilDyadicExponent hTe)
  have hpB : p.1≤U := (binaryCeilDyadicExponent_exact t.1 hTc).trans_le (ceilDyadicExponent_le_of_fitsBits hTf)
  have hpC : p.2≤rationalInstructionBudget 0 U+14*(U+1)+7 := binaryCeilDyadicExponent_cost t.1 U hTc hTf
  have hBW : B.Canonical ∧ RatFitsBits W B.value := ⟨binaryTwoPower_canonical _,by
    rw [show B.value=(2:ℚ)^(p.1+1) from binaryTwoPower_exact _]
    exact ratFitsBits_mono (by dsimp only [W,binaryHNNWidth,U,u,v]; dsimp only [U,u,v] at hpB; omega)
      (ratFitsBits_two_pow _)⟩
  have hBe : B.value=2*hnnCompileNormalizer length duration := by
    simp only [B,binaryTwoPower_exact,hp,hnnCompileNormalizer,pow_succ']
  have hbc : b.1.Canonical := BinaryRational.reciprocal_canonical hBW.1
  have hbe : b.1.value=(2*hnnCompileNormalizer length duration)⁻¹ :=
    (B.reciprocal_exact hBW.1.2.2.1).1.trans (congrArg Inv.inv hBe)
  have hbW : RatFitsBits W b.1.value := by
    rw [show b.1.value=B.value⁻¹ from (B.reciprocal_exact hBW.1.2.2.1).1]
    exact ratFitsBits_inv_total hBW.2
  have hbC : b.2≤W+2 := Nat.add_le_add_right (BinaryRational.fits_of_canonical hBW.1 hBW.2).1 2
  obtain ⟨hke,hkB,hkC⟩ := binaryHNNPExpression_spec L N j.1 length duration v hv
    (hLift hLf hwv) (hLift hNf hwv) hJv hLe hNe hJe
  have huW : u≤W := by dsimp only [W,binaryHNNWidth,u,v]; omega
  have hThr (upper) := binaryHNNThresholdExpression_spec N B upper length duration W (hw.trans (hwv.trans (hvu.trans huW)))
    (hLift hNf (hwv.trans (hvu.trans huW))) hBW hNe hBe
  obtain ⟨hac,hae,haF,haC⟩ := hThr false
  obtain ⟨hzc,hze,hzF,hzC⟩ := hThr true
  obtain ⟨hgc,hge,hgF,hgC⟩ := G.run_spec q 4 ⟨⟨hzc,hzF⟩,⟨hac,haF⟩⟩ le_rfl
  refine ⟨⟨hJc,hJe,(hLift hJv (hvu.trans huW)).2⟩,⟨hDc,hDe,(hLift hDu huW).2⟩,⟨hbc,hbe,hbW⟩,⟨hke,hkB⟩,
    ⟨hac,hae,haF⟩,⟨hzc,hze,hzF⟩,⟨hgc,?_,hgF⟩,?_⟩
  · exact hge.trans (by
      simp only [G,sub_value,word_value]
      exact congrArg₂ Sub.sub hze hae)
  · have hj : j.2≤48*stepBudget (48*(w+1)) := hJC
    have hd : d.2≤48*stepBudget (48*(v+1)) := hDC
    have ht : t.2≤16*stepBudget U := hTC
    have hk : k.2≤16*stepBudget (16*(v+1))+16*(v+1)+1 := hkC
    have ha : a.2≤20*stepBudget q := haC
    have hz : z.2≤20*stepBudget q := hzC
    have hG : g.2≤4*stepBudget (4*(q+1)) := hgC
    change j.2+d.2+t.2+p.2+b.2+k.2+a.2+z.2+g.2+p.1+length+duration+5≤_
    change _≤48*stepBudget (48*(w+1))+48*stepBudget (48*(v+1))+16*stepBudget U+
      (rationalInstructionBudget 0 U+14*(U+1)+7)+(W+2)+(16*stepBudget (16*(v+1))+16*(v+1)+1)+
      2*(20*stepBudget q)+4*stepBudget (4*(q+1))+U+length+duration+5
    omega

end QMA1D

import QMA1D.BinaryPartIResultWidths
import QMA1D.BinaryPartIHandoff
import QMA1D.BinaryPartIIXYZ

/-! Normalize the Part I instance and compute the exact rational handoff thresholds. -/

namespace QMA1D

open Matrix BinaryRationalExpression

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure BinaryPartINormalized (n : ℕ) where
  chain : BinaryXYZChain n
  lower : BinaryRational
  upper : BinaryRational
  gap : BinaryRational

def binaryPartINormalized {n : ℕ} (p : PartIRationalParameters) (hn : 2≤n) (g a b : BinaryRational)
    (H : Fin (n-1) → Matrix (Fin 64) (Fin 64) BinaryGaussianRat) : BinaryPartINormalized (nPath n) × ℕ :=
  let R := binaryPartICompute p hn g H
  let Q := binaryNormalizePathChain R.1.1 R.1.2
  let y := (binaryPartIThresholdExpression R.1.2 a b R.1.1.scalar false).run
  let z := (binaryPartIThresholdExpression R.1.2 a b R.1.1.scalar true).run
  let d := ((word z.1).sub (word y.1)).run
  (⟨Q.1,y.1,z.1,d.1⟩,R.2+Q.2+y.2+z.2+d.2+1)

def binaryPartINormalizedWidth (w : ℕ) : ℕ := 4*(17*(w+1)+1)+2*w

def binaryPartINormalizedExtraBudget (n w : ℕ) : ℕ :=
  binaryNormalizePathChainBudget (nPath n) w+2*(17*stepBudget (17*(w+1)))+
    4*stepBudget (4*(17*(w+1)+1))+1

attribute [local irreducible] binaryPartICompute binaryNormalizePathChain binaryPartIThresholdExpression

theorem binaryPartINormalized_spec (p : PartIRationalParameters) (hp : p.positiveScales) :
    ∃ c d : ℕ, ∀ (x : PartIRationalSize) (w u : ℕ) (g a b : BinaryRational)
      (H : Fin (x.length-1) → Matrix (Fin 64) (Fin 64) BinaryGaussianRat),
    g.Canonical → g.value=x.gap → (a.Canonical ∧ RatFitsBits u a.value) → (b.Canonical ∧ RatFitsBits u b.value) →
    (∀ e i j, (H e i j).fits w) →
    let R := binaryPartINormalized p x.length_ge g a b H
    let P := partIRationalCompute p x.length_ge x.gap (fun e => (H e).map BinaryGaussianRat.value)
    let T := partIRationalThresholds P.1 P.2 a.value b.value
    let W := c*(partIBinaryInputMeasure x w+1)^d+u+3
    let V := binaryPartINormalizedWidth W
    R.1.chain.value=partIRationalNormalize P.1 P.2 ∧ R.1.chain.coefficientsFit V ∧
    (R.1.lower.Canonical ∧ R.1.lower.value=T.1 ∧ RatFitsBits V R.1.lower.value) ∧
    (R.1.upper.Canonical ∧ R.1.upper.value=T.2 ∧ RatFitsBits V R.1.upper.value) ∧
    (R.1.gap.Canonical ∧ R.1.gap.value=T.2-T.1 ∧ RatFitsBits V R.1.gap.value) ∧
    R.2≤(binaryPartICompute p x.length_ge g H).2+binaryPartINormalizedExtraBudget x.length W := by
  obtain ⟨c,d,hWidth⟩ := partIRationalCompute_polynomial_width p hp
  obtain ⟨K,C,F,J,a₁,a₂,c₁,c₂,c₃,A,D,M,h⟩ := binaryPartICompute_spec p hp
  refine ⟨c,d,?_⟩
  intro x w u g a b H hg hge ha hb hH Out P T W V
  let R := binaryPartICompute p x.length_ge g H
  let Q := binaryNormalizePathChain R.1.1 R.1.2
  let y := (binaryPartIThresholdExpression R.1.2 a b R.1.1.scalar false).run
  let z := (binaryPartIThresholdExpression R.1.2 a b R.1.1.scalar true).run
  let ex := (word z.1).sub (word y.1)
  let G := ex.run
  let S := c*(partIBinaryInputMeasure x w+1)^d
  obtain ⟨hExact,hBc,hRc,_,_,_⟩ := h x w g H hg hge hH
  obtain ⟨hF,hB⟩ := hWidth x w (fun e => (H e).map BinaryGaussianRat.value) (fun e i j => ⟨(hH e i j).1.2,(hH e i j).2.2⟩)
  have hP₁ : R.1.1.value=P.1 := congrArg Prod.fst hExact
  have hP₂ : R.1.2.value=P.2 := congrArg Prod.snd hExact
  have hSW : S≤W := by dsimp only [W,S]; omega
  have huW : u≤W := by dsimp only [W]; omega
  have h₃ : 3≤W := by dsimp only [W]; omega
  have hBv : R.1.2.Canonical ∧ RatFitsBits W R.1.2.value := ⟨hBc,hP₂.symm ▸ ratFitsBits_mono hSW hB⟩
  have hRF : R.1.1.value.fitsBits W := hP₁.symm ▸ RationalXYZChain.fitsBits_mono hF hSW
  have hLift {z : BinaryRational} (hz : z.Canonical ∧ RatFitsBits u z.value) :
      z.Canonical ∧ RatFitsBits W z.value := ⟨hz.1,ratFitsBits_mono huW hz.2⟩
  obtain ⟨hQe,hQJ,hQF,hQC⟩ := binaryNormalizePathChain_spec R.1.1 R.1.2 W hBv
    (fun e a => ⟨hRc.2.1 e a,hRF.2.1 e a⟩) (fun i a => ⟨hRc.2.2 i a,hRF.2.2 i a⟩)
  have hT (upper) := binaryPartIThresholdExpression_spec R.1.1 R.1.2 a b upper W h₃ hBv
    (hLift ha) (hLift hb) ⟨hRc.1,hRF.1⟩
  obtain ⟨hyc,hye,hyF,hyC⟩ := hT false
  obtain ⟨hzc,hze,hzF,hzC⟩ := hT true
  have hy : y.1.value=T.1 := by simpa only [y,T,hP₁,hP₂,Bool.false_eq_true,ite_false] using hye
  have hz : z.1.value=T.2 := by simpa only [z,T,hP₁,hP₂,ite_true] using hze
  let U := 17*(W+1)
  obtain ⟨hGc,hGe,hGF,hGC⟩ := ex.run_spec U 4 ⟨⟨hzc,hzF⟩,⟨hyc,hyF⟩⟩ le_rfl
  have hUV : U≤V := by dsimp only [V,U,binaryPartINormalizedWidth]; omega
  have hV : 2*W≤V := by dsimp only [V,binaryPartINormalizedWidth]; omega
  have hV' : 4*(U+1)≤V := Nat.le_add_right ..
  refine ⟨?_,⟨fun i a => ⟨(hQJ i a).1,ratFitsBits_mono hV (hQJ i a).2⟩,
    fun i a => ⟨(hQF i a).1,ratFitsBits_mono hV (hQF i a).2⟩⟩,
    ⟨hyc,hy,ratFitsBits_mono hUV hyF⟩,⟨hzc,hz,ratFitsBits_mono hUV hzF⟩,
    ⟨hGc,hGe.trans (by simp only [ex,sub_value,word_value,hy,hz]),ratFitsBits_mono hV' hGF⟩,?_⟩
  · change Q.1.value=_
    exact hQe.trans (by rw [hP₁,hP₂])
  · have hq : Q.2≤binaryNormalizePathChainBudget (nPath x.length) W := hQC
    have h₁ : y.2≤17*stepBudget U := hyC
    have h₂ : z.2≤17*stepBudget U := hzC
    have h₃ : G.2≤4*stepBudget (4*(U+1)) := hGC
    change R.2+Q.2+y.2+z.2+G.2+1≤_
    change _≤R.2+(binaryNormalizePathChainBudget (nPath x.length) W+2*(17*stepBudget U)+4*stepBudget (4*(U+1))+1)
    omega

end QMA1D

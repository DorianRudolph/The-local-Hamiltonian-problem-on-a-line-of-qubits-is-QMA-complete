import QMA1D.BinaryPartIISetup
import QMA1D.RationalPartIIIntermediateBits

/-! Compute the common Part II output grid, internal precision, and offset. -/

namespace QMA1D

open BinaryRationalExpression

set_option maxHeartbeats 1500000

structure BinaryPartIIPrecision where
  scale : BinaryRational
  outputBits : ℕ
  internalBits : ℕ

def binaryPartIIPrecision (m C p₀ : ℕ) (c g : BinaryRational) : BinaryPartIIPrecision × ℕ :=
  let n := binaryEncodeRational (m+1 : ℚ)
  let L := binaryEncodeRational (referenceChainLength m : ℚ)
  let K := binaryEncodeRational (C+1 : ℚ)
  let e := (binaryPartIIProgramScaleExpression c g n).run
  let s := (binaryPartIIGridExpression c g n L).runSufficientBits
  let p := (binaryPartIIComputationExpression e.1 (binaryTwoPower s.1) n K).runSufficientBits
  (⟨e.1,s.1,p₀+p.1⟩,e.2+s.2+p.2+s.1+m+C+p₀+100)

def binaryPartIIPrecisionWidth (w : ℕ) : ℕ := w+14*(w+1)+85*(w+1)+1

def binaryPartIIPrecisionBudget (m C p₀ w : ℕ) : ℕ :=
  let E := 14*(w+1)
  let G := 85*(w+1)
  let W := 24*(binaryPartIIPrecisionWidth w+1)
  14*stepBudget E+85*stepBudget G+G+1+24*stepBudget W+W+1+G+m+C+p₀+100

attribute [local irreducible] binaryPartIIProgramScaleExpression binaryPartIIGridExpression
  binaryPartIIComputationExpression binaryEncodeRational

theorem binaryPartIIPrecision_spec (m C p₀ w : ℕ) (c g : BinaryRational) (hw : m+C+91≤w)
    (hc : c.Canonical ∧ RatFitsBits w c.value) (hg : g.Canonical ∧ RatFitsBits w g.value) :
    let R := binaryPartIIPrecision m C p₀ c g
    (R.1.scale.Canonical ∧ R.1.scale.value=partIIProgramScale c.value g.value m ∧
      RatFitsBits (14*(w+1)) R.1.scale.value) ∧
    (R.1.outputBits=partIIOutputGrid c.value g.value m ∧ R.1.outputBits≤85*(w+1)) ∧
    (R.1.internalBits=partIIComputationBits c.value g.value m C p₀ ∧
      R.1.internalBits≤p₀+24*(binaryPartIIPrecisionWidth w+1)) ∧
    R.2≤binaryPartIIPrecisionBudget m C p₀ w := by
  intro Out
  let n := binaryEncodeRational (m+1 : ℚ)
  let L := binaryEncodeRational (referenceChainLength m : ℚ)
  let K := binaryEncodeRational (C+1 : ℚ)
  let e := (binaryPartIIProgramScaleExpression c g n).run
  let s := (binaryPartIIGridExpression c g n L).runSufficientBits
  let d := binaryTwoPower s.1
  let p := (binaryPartIIComputationExpression e.1 d n K).runSufficientBits
  let W := binaryPartIIPrecisionWidth w
  have hw' : 91≤w := by omega
  have hNat (i : ℕ) (hi : i≤w) : RatFitsBits w (i : ℚ) :=
    ratFitsBits_natCast _ (hi.trans_lt (Nat.lt_two_pow_self)) (by omega)
  have hEnc {r : ℚ} (h : RatFitsBits w r) :
      (binaryEncodeRational r).Canonical ∧ RatFitsBits w (binaryEncodeRational r).value :=
    ⟨binaryEncodeRational_canonical _,(binaryEncodeRational_exact _).symm ▸ h⟩
  have hNv : n.Canonical ∧ RatFitsBits w n.value := hEnc (by exact_mod_cast hNat (m+1) (by omega))
  have hKv : K.Canonical ∧ RatFitsBits w K.value := hEnc (by exact_mod_cast hNat (C+1) (by omega))
  have hLv : L.Canonical ∧ RatFitsBits w L.value := hEnc (by
    apply ratFitsBits_natCast _ _ (by omega)
    have h : m+1<2^(w-4) := (Nat.lt_two_pow_self : m+1<2^(m+1)).trans_le
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
    calc
      referenceChainLength m ≤ 16*(m+1) := by unfold referenceChainLength; omega
      _ < 16*2^(w-4) := Nat.mul_lt_mul_of_pos_left h (by decide)
      _ = 2^w := by rw [show 16=2^4 from rfl,← pow_add]; congr 1; omega)
  have hn : n.value=(m+1 : ℚ) := binaryEncodeRational_exact _
  have hK : K.value=(C+1 : ℚ) := binaryEncodeRational_exact _
  have hl : L.value=(referenceChainLength m : ℚ) := binaryEncodeRational_exact _
  obtain ⟨hEc,hEe,hEv,hEC⟩ := binaryPartIIProgramScaleExpression_spec c g n m w hw' hc hg hNv hn
  obtain ⟨hSe,hSv,hSC⟩ := binaryPartIIGridExpression_spec c g n L m w hw' hc hg hNv hn hLv hl
  have hsB : s.1≤85*(w+1) := hSv
  have hD : d.Canonical ∧ RatFitsBits W d.value :=
    ⟨binaryTwoPower_canonical _,by
      rw [show d.value=(2:ℚ)^s.1 from binaryTwoPower_exact _]
      exact ratFitsBits_mono (by dsimp only [W,binaryPartIIPrecisionWidth]; omega) (ratFitsBits_two_pow _)⟩
  have hLift {x : BinaryRational} {b : ℕ} (h : x.Canonical ∧ RatFitsBits b x.value) (hb : b≤W) :
      x.Canonical ∧ RatFitsBits W x.value := ⟨h.1,ratFitsBits_mono hb h.2⟩
  have hwW : w≤W := by dsimp only [W,binaryPartIIPrecisionWidth]; omega
  obtain ⟨hPe,hPv,hPC⟩ := binaryPartIIComputationExpression_spec e.1 d n K W (by omega)
    (hLift ⟨hEc,hEv⟩ (by dsimp only [W,binaryPartIIPrecisionWidth]; omega)) hD (hLift hNv hwW) (hLift hKv hwW)
  refine ⟨⟨hEc,hEe,hEv⟩,⟨hSe,hsB⟩,⟨?_,Nat.add_le_add_left hPv _⟩,?_⟩
  · change p₀+p.1=_
    rw [show p.1=_ from hPe,show e.1.value=_ from hEe,show d.value=(2:ℚ)^s.1 from binaryTwoPower_exact _,hSe,hn,hK]
    simp only [partIIComputationBits,partIIComputationTolerance,sufficientDyadicBits,zero_add,Nat.add_assoc]
  · change e.2+s.2+p.2+s.1+m+C+p₀+100≤binaryPartIIPrecisionBudget m C p₀ w
    have h₁ : e.2≤14*stepBudget (14*(w+1)) := hEC
    have h₂ : s.2≤85*stepBudget (85*(w+1))+85*(w+1)+1 := hSC
    have h₃ : p.2≤24*stepBudget (24*(W+1))+24*(W+1)+1 := hPC
    change _≤14*stepBudget (14*(w+1))+85*stepBudget (85*(w+1))+85*(w+1)+1+
      24*stepBudget (24*(W+1))+24*(W+1)+1+85*(w+1)+m+C+p₀+100
    omega

end QMA1D

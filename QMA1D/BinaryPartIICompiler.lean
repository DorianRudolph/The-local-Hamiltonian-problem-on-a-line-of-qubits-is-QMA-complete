import QMA1D.BinaryReferenceScaledEmission
import QMA1D.RationalPartIIXYZ
import QMA1D.XYZCoefficientExpressions

/-! End-to-end binary computation of the Part II dyadic fields and their offset. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def binaryPartIICompute {m : ℕ} (C p₀ : ℕ) (c g : BinaryRational) (J : Fin m → Fin 9 → BinaryRational)
    (K : Fin (m+1) → Matrix (Fin 2) (Fin 2) BinaryGaussianRat) :
    (BinaryXYZChain (referenceChainLength m) × BinaryRational) × ℕ :=
  let R := binaryPartIIPrecision m C p₀ c g
  let P := binaryReferenceProgram R.1.internalBits J K
  let E := binaryReferenceScaledEmission R.1.internalBits R.1.outputBits R.1.scale P.1
  (⟨⟨binaryEncodeRational 0,fun e a => binaryEncodeRational (fixedPhysicalExchangeRat e.val a),E.1⟩,E.2.1⟩,
    R.2+P.2+E.2.2+6*referenceChainLength m+1)

def binaryPartIIComputeWidth (setupW localW m : ℕ) : ℕ :=
  setupW+14*(setupW+1)+binaryReferenceProgramOutputWidth m localW

attribute [local irreducible] binaryPartIIPrecision binaryReferenceProgram binaryReferenceScaledEmission
  referenceRationalProgram binaryEncodeRational

theorem binaryPartIICompute_spec :
    ∃ (basisBudget gramBudget : ℕ → ℕ) (localWidth siteBudget edgeBudget : ℕ → ℕ → ℕ),
    PolynomialReferenceProgramBudget basisBudget gramBudget localWidth siteBudget edgeBudget ∧
    ∀ {m : ℕ} (C p₀ w : ℕ) (c g : BinaryRational) (J : Fin m → Fin 9 → BinaryRational)
      (K : Fin (m+1) → Matrix (Fin 2) (Fin 2) BinaryGaussianRat),
    (c.Canonical ∧ RatFitsBits w c.value) → (g.Canonical ∧ RatFitsBits w g.value) →
    (∀ e i, (J e i).Canonical ∧ RatFitsBits w (J e i).value) →
    (∀ i a b, (K i a b).fits w) →
    let c₀ := c.value
    let δ := g.value
    let p := partIIComputationBits c₀ δ m C p₀
    let bits := partIIOutputGrid c₀ δ m
    let P := partIIComputedCoefficients c₀ δ C p₀ (fun e i => (J e i).value)
      (fun i => (K i).map BinaryGaussianRat.value)
    let R := binaryPartIICompute C p₀ c g J K
    let W := w+m+C+91
    R.1.1.value=⟨0,fun e => fixedPhysicalExchangeRat e.val,fun q a => roundNearestDyadicRat bits (P.1 q a)⟩ ∧
    R.1.1.scalar.Canonical ∧ (∀ e a, (R.1.1.exchange e a).Canonical) ∧ (∀ q a, (R.1.1.field q a).Canonical) ∧
    R.1.2.Canonical ∧ R.1.2.value=roundNearestDyadicRat bits P.2 ∧
    RatFitsBits (21*(binaryPartIIComputeWidth W (localWidth p w) m+p+5)+3*bits+5) R.1.2.value ∧
    p≤p₀+24*(binaryPartIIPrecisionWidth W+1) ∧ bits≤85*(W+1) ∧
    R.2≤binaryPartIIPrecisionBudget m C p₀ W+basisBudget p+gramBudget p+(m+1)*(siteBudget p w+1)+
      m*(edgeBudget p w+1)+binaryReferenceProgramAssemblyBudget m (localWidth p w)+
      binaryReferenceScaledEmissionBudget m p bits (binaryPartIIComputeWidth W (localWidth p w) m)+
      6*referenceChainLength m+1 := by
  obtain ⟨B,G,L,S,E,hPoly,_,hProgram⟩ := binaryReferenceProgram_spec
  refine ⟨B,G,L,S,E,hPoly,?_⟩
  intro m C p₀ w c g J K hc hg hJ hK c₀ δ p bits P Out W
  let R := binaryPartIIPrecision m C p₀ c g
  let ε := R.1.scale
  let V := binaryReferenceProgram R.1.internalBits J K
  let U := binaryReferenceScaledEmission R.1.internalBits R.1.outputBits ε V.1
  let T := binaryReferenceProgramOutputWidth m (L p w)
  let Z := binaryPartIIComputeWidth W (L p w) m
  have hwW : w≤W := by dsimp only [W]; omega
  obtain ⟨hε,hBits,hP,hRC⟩ := binaryPartIIPrecision_spec m C p₀ W c g (by dsimp only [W]; omega)
    ⟨hc.1,ratFitsBits_mono hwW hc.2⟩ ⟨hg.1,ratFitsBits_mono hwW hg.2⟩
  obtain ⟨hD,hF,hS,hVC⟩ := hProgram p w J K hJ hK
  have hp : R.1.internalBits=p := hP.1
  have hb : R.1.outputBits=bits := hBits.1
  have hP' : p≤p₀+24*(binaryPartIIPrecisionWidth W+1) := hp ▸ hP.2
  have hB' : bits≤85*(W+1) := hb ▸ hBits.2
  have hεV : ε.Canonical ∧ RatFitsBits Z ε.value :=
    ⟨hε.1,ratFitsBits_mono (by dsimp only [Z,binaryPartIIComputeWidth]; omega) hε.2.2⟩
  have hZ : T≤Z := by dsimp only [T,Z,binaryPartIIComputeWidth]; omega
  have hL {x : BinaryRational} (h : x.Canonical) (hB : RatFitsBits T x.value) :
      x.Canonical ∧ RatFitsBits Z x.value := ⟨h,ratFitsBits_mono hZ hB⟩
  have hVD (q a) : (V.1.drive q a).Canonical ∧ RatFitsBits Z (V.1.drive q a).value := by
    change (BinaryReferenceProgram.drive (binaryReferenceProgram R.1.internalBits J K).1 q a).Canonical ∧ _
    simpa only [V,hp] using hL (hD q a).1 (hD q a).2.2
  have hVF (q a) : (V.1.controls q a).Canonical ∧ RatFitsBits Z (V.1.controls q a).value := by
    simpa only [V,hp] using hL (hF q a).1 (hF q a).2.2
  have hVS : V.1.shift.Canonical ∧ RatFitsBits Z V.1.shift.value := by
    simpa only [V,hp] using hL hS.1 hS.2.2
  have hM : m+1≤Z := by dsimp only [Z,binaryPartIIComputeWidth,W]; omega
  obtain ⟨hU,hUS,hUC⟩ := binaryReferenceScaledEmission_spec R.1.internalBits R.1.outputBits Z ε V.1 hM hεV hVD hVF hVS
  let Q := referenceRationalProgram p (fun e i => (J e i).value) (fun i => (K i).map BinaryGaussianRat.value)
  have hXD : (fun q a => (V.1.drive q a).value)=Q.drive := by
    funext q a
    simpa only [V,hp,Q] using (hD q a).2.1
  have hXF : (fun q a => (V.1.controls q a).value)=Q.controls := by
    funext q a
    simpa only [V,hp,Q] using (hF q a).2.1
  have hXS : V.1.shift.value=Q.shift := by
    simpa only [V,hp,Q] using hS.2.1
  have hεe : ε.value=partIIProgramScale c₀ δ m := hε.2.1
  simp only [Out,binaryPartIICompute]
  refine ⟨?_,binaryEncodeRational_canonical _,fun _ _ => binaryEncodeRational_canonical _,fun q a => (hU q a).1,
    hUS.1,?_,?_,hP',hB',?_⟩
  · have hField (q a) : (U.1 q a).value=roundNearestDyadicRat bits (P.1 q a) := by
      refine (hU q a).2.trans ?_
      rw [hb,hεe,hXD,hXF]
      rfl
    change (⟨(binaryEncodeRational 0).value,fun e a => (binaryEncodeRational (fixedPhysicalExchangeRat e.val a)).value,
      fun q a => (U.1 q a).value⟩ : RationalXYZChain _) = _
    simp only [binaryEncodeRational_exact,hField]
  · refine hUS.2.1.trans ?_
    rw [hb,hεe,hXS,hp]
    rfl
  · have hW := hUS.2.2
    change RatFitsBits (21*(Z+R.1.internalBits+5)+3*R.1.outputBits+5) U.2.1.value at hW
    rwa [hp,hb] at hW
  · have h₀ : R.2≤binaryPartIIPrecisionBudget m C p₀ W := hRC
    have h₁ : V.2≤B p+G p+(m+1)*(S p w+1)+m*(E p w+1)+binaryReferenceProgramAssemblyBudget m (L p w) := by
      simpa only [V,hp] using hVC
    have h₂ : U.2.2≤binaryReferenceScaledEmissionBudget m p bits Z := by
      change U.2.2≤_ at hUC
      rwa [hp,hb] at hUC
    change R.2+V.2+U.2.2+6*referenceChainLength m+1≤_
    simpa only [Nat.add_assoc] using Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h₀ h₁) h₂) (6*referenceChainLength m)) 1

end QMA1D

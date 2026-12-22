import QMA1D.BinaryPartIIPolynomial
import QMA1D.BinaryLongitudinalResourceAlgebra
import QMA1D.RationalLongitudinalCompiler

/-! End-to-end binary computation of the longitudinal dyadic fields and energy offset. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def binaryPartIILongitudinalCompute {m : ℕ} (C p₀ : ℕ) (c g : BinaryRational) (J : Fin m → Fin 9 → BinaryRational)
    (K : Fin (m+1) → Matrix (Fin 2) (Fin 2) BinaryGaussianRat) (u : Fin (m+1) → BinaryRational) :
    (BinaryXYZChain (referenceChainLength m) × BinaryRational) × ℕ :=
  let R := binaryPartIIPrecision m C p₀ c g
  let P := binaryReferenceProgram R.1.internalBits J K
  let Q := binaryReferenceProgramAddLongitudinal R.1.internalBits P.1 u
  let E := binaryReferenceScaledEmission R.1.internalBits R.1.outputBits R.1.scale Q.1
  (⟨⟨binaryEncodeRational 0,fun e a => binaryEncodeRational (fixedPhysicalExchangeRat e.val a),E.1⟩,E.2.1⟩,
    R.2+P.2+Q.2+E.2.2+6*referenceChainLength m+1)

def binaryPartIILongitudinalOperandWidth (W Q : ℕ) : ℕ := W+14*(W+1)+Q

attribute [local irreducible] binaryPartIIPrecision binaryReferenceProgram binaryReferenceProgramAddLongitudinal
  binaryReferenceScaledEmission referenceRationalProgram partIIComputedLongitudinalCoefficients binaryEncodeRational

theorem binaryPartIILongitudinalCompute_spec :
    ∃ (basisBudget gramBudget : ℕ → ℕ) (localWidth siteBudget edgeBudget : ℕ → ℕ → ℕ) (a b c d e : ℕ),
    PolynomialReferenceProgramBudget basisBudget gramBudget localWidth siteBudget edgeBudget ∧
    ∀ {m : ℕ} (C p₀ w : ℕ) (k g : BinaryRational) (J : Fin m → Fin 9 → BinaryRational)
      (K : Fin (m+1) → Matrix (Fin 2) (Fin 2) BinaryGaussianRat) (u : Fin (m+1) → BinaryRational),
    (k.Canonical ∧ RatFitsBits w k.value) → (g.Canonical ∧ RatFitsBits w g.value) →
    (∀ i j, (J i j).Canonical ∧ RatFitsBits w (J i j).value) →
    (∀ i a b, (K i a b).fits w) → (∀ i, (u i).Canonical ∧ RatFitsBits w (u i).value) →
    let p := partIIComputationBits k.value g.value m C p₀
    let bits := partIIOutputGrid k.value g.value m
    let P := partIIComputedLongitudinalCoefficients k.value g.value C p₀ (fun i j => (J i j).value)
      (fun i => (K i).map BinaryGaussianRat.value) (fun i => (u i).value)
    let R := binaryPartIILongitudinalCompute C p₀ k g J K u
    let W := w+m+C+91
    let X := w+binaryReferenceProgramOutputWidth m (localWidth p w)
    let Y := binaryLongitudinalUpdateWidth c d p m X
    let Z := binaryPartIILongitudinalOperandWidth W (X+Y)
    R.1.1.value=⟨0,fun i => fixedPhysicalExchangeRat i.val,fun q a => roundNearestDyadicRat bits (P.1 q a)⟩ ∧
    R.1.1.scalar.Canonical ∧ (∀ i a, (R.1.1.exchange i a).Canonical) ∧ (∀ q a, (R.1.1.field q a).Canonical) ∧
    R.1.2.Canonical ∧ R.1.2.value=roundNearestDyadicRat bits P.2 ∧
    RatFitsBits (21*(Z+p+5)+3*bits+5) R.1.2.value ∧
    p≤p₀+24*(binaryPartIIPrecisionWidth W+1) ∧ bits≤85*(W+1) ∧
    R.2≤binaryPartIIPrecisionBudget m C p₀ W+basisBudget p+gramBudget p+(m+1)*(siteBudget p w+1)+
      m*(edgeBudget p w+1)+binaryReferenceProgramAssemblyBudget m (localWidth p w)+
      binaryLongitudinalUpdateBudget a b c d e p m X+
      binaryReferenceScaledEmissionBudget m p bits Z+6*referenceChainLength m+1 := by
  obtain ⟨B,G,L,S,E,hPoly,_,hProgram⟩ := binaryReferenceProgram_spec
  obtain ⟨a,b,c,d,e,hLong⟩ := binaryReferenceProgramAddLongitudinal_spec
  refine ⟨B,G,L,S,E,a,b,c,d,e,hPoly,?_⟩
  intro m C p₀ w k g J K u hk hg hJ hK hu p bits P Out W X Y Z
  let R := binaryPartIIPrecision m C p₀ k g
  let V := binaryReferenceProgram R.1.internalBits J K
  let Q := binaryReferenceProgramAddLongitudinal R.1.internalBits V.1 u
  let ε := R.1.scale
  let U := binaryReferenceScaledEmission R.1.internalBits R.1.outputBits ε Q.1
  let J₀ (i : Fin m) (j : Fin 9) := (J i j).value
  let K₀ (i : Fin (m+1)) := (K i).map BinaryGaussianRat.value
  let u₀ (i : Fin (m+1)) := (u i).value
  let P₀ := referenceRationalProgram p J₀ K₀
  let Q₀ := referenceRationalProgram_addLongitudinal p P₀ u₀
  have hwW : w≤W := by dsimp only [W]; omega
  obtain ⟨hε,hBits,hP,hRC⟩ := binaryPartIIPrecision_spec m C p₀ W k g (by dsimp only [W]; omega)
    ⟨hk.1,ratFitsBits_mono hwW hk.2⟩ ⟨hg.1,ratFitsBits_mono hwW hg.2⟩
  have hp : R.1.internalBits=p := hP.1
  have hb : R.1.outputBits=bits := hBits.1
  obtain ⟨hD,hF,hS,hVC⟩ := hProgram p w J K hJ hK
  have hD₀ (q a) : (V.1.drive q a).Canonical ∧ RatFitsBits X (V.1.drive q a).value := by
    simpa only [V,hp] using And.intro (hD q a).1 (ratFitsBits_mono (Nat.le_add_left ..) (hD q a).2.2)
  have hF₀ (q a) : (V.1.controls q a).Canonical ∧ RatFitsBits X (V.1.controls q a).value := by
    simpa only [V,hp] using And.intro (hF q a).1 (ratFitsBits_mono (Nat.le_add_left ..) (hF q a).2.2)
  have hS₀ : V.1.shift.Canonical ∧ RatFitsBits X V.1.shift.value := by
    simpa only [V,hp] using And.intro hS.1 (ratFitsBits_mono (Nat.le_add_left ..) hS.2.2)
  have hVe : V.1.value=P₀ := by
    change (⟨fun q a => (V.1.drive q a).value,fun q a => (V.1.controls q a).value,V.1.shift.value⟩ :
      ReferenceRationalProgram m)=P₀
    change _ = (⟨P₀.drive,P₀.controls,P₀.shift⟩ : ReferenceRationalProgram m)
    congr 1
    · funext q a
      simpa only [V,hp,P₀,J₀,K₀] using (hD q a).2.1
    · funext q a
      simpa only [V,hp,P₀,J₀,K₀] using (hF q a).2.1
    · simpa only [V,hp,P₀,J₀,K₀] using hS.2.1
  obtain ⟨hQe,hQD,hQC,hQS,hQB⟩ := hLong R.1.internalBits X V.1 u
    (fun i => ⟨(hu i).1,ratFitsBits_mono (Nat.le_add_right ..) (hu i).2⟩) hF₀ hS₀
  have hQ : Q.1.value=Q₀ := hQe.trans (by rw [hp,hVe])
  have hεV : ε.Canonical ∧ RatFitsBits Z ε.value :=
    ⟨hε.1,ratFitsBits_mono (by dsimp only [Z,binaryPartIILongitudinalOperandWidth]; omega) hε.2.2⟩
  have hXZ : X≤Z := by dsimp only [Z,binaryPartIILongitudinalOperandWidth]; omega
  have hYZ : Y≤Z := by dsimp only [Z,binaryPartIILongitudinalOperandWidth]; omega
  have hQD' (q a) : (Q.1.drive q a).Canonical ∧ RatFitsBits Z (Q.1.drive q a).value := by
    have he : Q.1.drive=V.1.drive := hQD
    rw [he]
    exact ⟨(hD₀ q a).1,ratFitsBits_mono hXZ (hD₀ q a).2⟩
  have hQC' (q a) : (Q.1.controls q a).Canonical ∧ RatFitsBits Z (Q.1.controls q a).value := by
    have h := hQC q a
    have hW : binaryLongitudinalUpdateWidth c d R.1.internalBits m X≤Z := (congrArg (fun p => binaryLongitudinalUpdateWidth c d p m X) hp).trans_le hYZ
    exact ⟨h.1,ratFitsBits_mono hW h.2⟩
  have hQS' : Q.1.shift.Canonical ∧ RatFitsBits Z Q.1.shift.value := by
    have hW : binaryLongitudinalUpdateWidth c d R.1.internalBits m X≤Z := (congrArg (fun p => binaryLongitudinalUpdateWidth c d p m X) hp).trans_le hYZ
    exact ⟨hQS.1,ratFitsBits_mono hW hQS.2⟩
  have hM : m+1≤Z := by dsimp only [Z,W,binaryPartIILongitudinalOperandWidth]; omega
  obtain ⟨hU,hUS,hUC⟩ := binaryReferenceScaledEmission_spec R.1.internalBits R.1.outputBits Z ε Q.1 hM hεV hQD' hQC' hQS'
  have hXD : (fun q a => (Q.1.drive q a).value)=Q₀.drive := congrArg ReferenceRationalProgram.drive hQ
  have hXF : (fun q a => (Q.1.controls q a).value)=Q₀.controls := congrArg ReferenceRationalProgram.controls hQ
  have hXS : Q.1.shift.value=Q₀.shift := congrArg ReferenceRationalProgram.shift hQ
  have hεe : ε.value=partIIProgramScale k.value g.value m := hε.2.1
  simp only [Out,binaryPartIILongitudinalCompute]
  refine ⟨?_,binaryEncodeRational_canonical _,fun _ _ => binaryEncodeRational_canonical _,fun q a => (hU q a).1,
    hUS.1,?_,?_,hp ▸ hP.2,hb ▸ hBits.2,?_⟩
  · have hField (q a) : (U.1 q a).value=roundNearestDyadicRat bits (P.1 q a) := by
      refine (hU q a).2.trans ?_
      rw [hb,hεe,hXD,hXF]
      simp only [P,partIIComputedLongitudinalCoefficients,Q₀,P₀,p,J₀,K₀,u₀]
    change (⟨(binaryEncodeRational 0).value,fun i a => (binaryEncodeRational (fixedPhysicalExchangeRat i.val a)).value,
      fun q a => (U.1 q a).value⟩ : RationalXYZChain _) = _
    simp only [binaryEncodeRational_exact,hField]
  · refine hUS.2.1.trans ?_
    rw [hb,hεe,hXS,hp]
    simp only [P,partIIComputedLongitudinalCoefficients,Q₀,P₀,p,J₀,K₀,u₀]
  · have h := hUS.2.2
    change RatFitsBits (21*(Z+R.1.internalBits+5)+3*R.1.outputBits+5) U.2.1.value at h
    rwa [hp,hb] at h
  · have h₀ : R.2≤binaryPartIIPrecisionBudget m C p₀ W := hRC
    have h₁ : V.2≤B p+G p+(m+1)*(S p w+1)+m*(E p w+1)+binaryReferenceProgramAssemblyBudget m (L p w) := by
      simpa only [V,hp] using hVC
    have h₂ : Q.2≤binaryLongitudinalUpdateBudget a b c d e p m X := by
      change Q.2≤binaryLongitudinalUpdateBudget a b c d e R.1.internalBits m X at hQB
      rwa [hp] at hQB
    have h₃ : U.2.2≤binaryReferenceScaledEmissionBudget m p bits Z := by
      change U.2.2≤_ at hUC
      rwa [hp,hb] at hUC
    change R.2+V.2+Q.2+U.2.2+6*referenceChainLength m+1≤_
    simpa only [Nat.add_assoc] using Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h₀ h₁) h₂) h₃) (6*referenceChainLength m)) 1

end QMA1D

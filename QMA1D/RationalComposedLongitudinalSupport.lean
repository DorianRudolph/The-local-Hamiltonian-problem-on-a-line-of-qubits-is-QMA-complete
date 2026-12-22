import QMA1D.RationalComposedLongitudinal
import QMA1D.RationalPartISupport

/-! For a fixed original chain length and gap, the computed output background is fixed. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem RationalXYZChain.background_eq {n : ℕ} (H K : RationalXYZChain n)
    (hs : H.scalar=K.scalar) (he : ∀ i a, H.exchange i a=K.exchange i a)
    (hf : ∀ i a, a≠.Z → H.field i a=K.field i a) : H.withoutLongitudinal=K.withoutLongitudinal := by
  cases H
  cases K
  unfold RationalXYZChain.withoutLongitudinal
  congr 1
  · exact funext fun i => funext fun a => he i a
  · funext i a
    by_cases h : a=.Z
    · simp [h]
    · simp only [ite_eq_right h]
      exact hf i a h

private theorem RationalXYZChain.background_cast {n n' : ℕ} (e : n=n') (Q : RationalXYZChain n) :
    (Q.cast e).withoutLongitudinal=Q.withoutLongitudinal.cast e := by cases e; rfl

theorem rationalComposeLongitudinalXYZ_fixedSupport {n : ℕ} (p : PartIRationalParameters) (q : PartIILongitudinalParameters)
    (hn : 2≤n) (a b a' b' : ℚ) (hd : b-a=b'-a')
    (H K : Fin (n-1) → Matrix (Fin 64) (Fin 64) GaussianRat)
    (i : Fin (referenceChainLength (nPath n-1))) (j : PauliAxis)
    (hout : ∀ e, i≠referenceLongitudinalSite e ∨ j≠.Z) :
    (rationalComposeLongitudinalXYZ p q hn a b H).1.field i j=
      (rationalComposeLongitudinalXYZ p q hn a' b' K).1.field i j := by
  let F := partIRationalCompute p hn (b-a) H
  let G := partIRationalCompute p hn (b'-a') K
  let T := partIRationalThresholds F.1 F.2 a b
  let S := partIRationalThresholds G.1 G.2 a' b'
  let U := partIRationalNormalize F.1 F.2
  let V := partIRationalNormalize G.1 G.2
  let U' := U.cast (pathSize_succ hn).symm
  let V' := V.cast (pathSize_succ hn).symm
  have hD : F.2=G.2 := by
    change (partIRationalCompute p hn (b-a) H).2=(partIRationalCompute p hn (b'-a') K).2
    rw [partIRationalCompute_normalizer,partIRationalCompute_normalizer,hd]
  have hGap : T.2-T.1=S.2-S.1 := by
    change (partIRationalThresholds F.1 F.2 a b).2-(partIRationalThresholds F.1 F.2 a b).1=
      (partIRationalThresholds G.1 G.2 a' b').2-(partIRationalThresholds G.1 G.2 a' b').1
    rw [partIRationalThresholds_gap,partIRationalThresholds_gap,hD,hd]
  have h := partIRationalNormalize_fixedSupport p hn (b-a) H K
  let W (δ : ℚ) := let P := partIRationalCompute p hn δ K; partIRationalNormalize P.1 P.2
  have hN : 1≤n := by omega
  change (∀ e axis, U.exchange e axis=(W (b-a)).exchange e axis) ∧
    (∀ r axis, ¬ pathReadoutAddress hN r axis → U.field r axis=(W (b-a)).field r axis) at h
  obtain ⟨hJ,hF⟩ := h
  have hScalar : U.scalar=(W (b-a)).scalar := by
    simp only [U,W,partIRationalNormalize,RationalXYZChain.scale,RationalXYZChain.scalarless,mul_zero]
  have hB₀ : U.withoutLongitudinal=(W (b-a)).withoutLongitudinal := by
    refine RationalXYZChain.background_eq U (W (b-a)) hScalar hJ ?_
    intro r a ha
    exact hF r a (fun ⟨_,_,he⟩ => ha (congrArg Prod.snd he))
  have hB : U.withoutLongitudinal=V.withoutLongitudinal :=
    hB₀.trans (congrArg (fun δ => (W δ).withoutLongitudinal) hd)
  have hB' : U'.withoutLongitudinal=V'.withoutLongitudinal := by
    change (U.cast _).withoutLongitudinal=(V.cast _).withoutLongitudinal
    rw [RationalXYZChain.background_cast,RationalXYZChain.background_cast,hB]
  change (partIICompileXYZLongitudinal q.chart q.rotationBound q.rotationMinimum q.scale
    (T.2-T.1) q.coefficientBound q.coefficientMinimum U'.withoutLongitudinal (fun e => U'.field e .Z)).1.field i j=
    (partIICompileXYZLongitudinal q.chart q.rotationBound q.rotationMinimum q.scale
    (S.2-S.1) q.coefficientBound q.coefficientMinimum V'.withoutLongitudinal (fun e => V'.field e .Z)).1.field i j
  rw [hGap,hB']
  exact partIICompileXYZLongitudinal_support _ _ _ _ _ _ _ _ _ _ i j hout

end QMA1D

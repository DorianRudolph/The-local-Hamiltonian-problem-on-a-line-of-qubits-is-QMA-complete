import QMA1D.RationalPartIHandoff
import QMA1D.RationalPartIGrowth
import QMA1D.PathFieldSupport

/-! The effective Part I coefficients put all instance dependence on the same longitudinal addresses. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedVariables false

private theorem rationalLongitudinalXYZ_exchange {q : ℕ} (c : ℚ × (Fin q → ℚ))
    (e : Fin (q-1)) (a : PauliAxis) : (rationalLongitudinalXYZ c).exchange e a=0 := by
  change (∑ x : Empty, (if (x.elim : Fin (q-1) × PauliAxis)=(e,a) then (x.elim : ℚ) else 0))=0
  exact Finset.sum_eq_zero fun x _ => x.elim

private theorem rationalLongitudinalXYZ_field_ne {q : ℕ} (c : ℚ × (Fin q → ℚ))
    (p : Fin q) (a : PauliAxis) (ha : a≠.Z) : (rationalLongitudinalXYZ c).field p a=0 := by
  have h (r : Fin q) : (r,PauliAxis.Z)≠(p,a) := fun he => ha (congrArg Prod.snd he).symm
  change (∑ r : Fin q, if (r,PauliAxis.Z)=(p,a) then -(c.2 r/2) else 0)=0
  exact Finset.sum_eq_zero fun r _ => by rw [if_neg (h r)]

private theorem rationalPathMediatorReadout_exchange {n : ℕ} (hn : 1≤n) (τ : ℚ)
    (u : Fin (n-1) → Fin medD → ℚ) (e : Fin (nPath n-1)) (a : PauliAxis) :
    (rationalPathMediatorReadout hn τ u).exchange e a=0 := by
  simp only [rationalPathMediatorReadout,RationalXYZChain.sum,rationalPathRotatedBlock,rationalXYZOfTerms]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun z _ => ?_
  simp only [rationalLongitudinalXYZ_exchange,ite_self]

private theorem rationalPathMediatorReadout_field_outside {n : ℕ} (hn : 1≤n) (τ : ℚ)
    (u : Fin (n-1) → Fin medD → ℚ) (q : Fin (nPath n)) (a : PauliAxis)
    (h : ¬ pathReadoutAddress hn q a) : (rationalPathMediatorReadout hn τ u).field q a=0 := by
  simp only [rationalPathMediatorReadout,RationalXYZChain.sum,rationalPathRotatedBlock,rationalXYZOfTerms]
  refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun z _ => ?_
  by_cases hz : z.2=.Z
  · have hAxis : (cliffordPerm (pathBlockKind (pathMediatorBlock e)) z.2).axis=.Z := by
      rw [hz]
      cases he : pathSiteIsOdd (bondLeft e) <;> simp [pathBlockKind,he,cliffordPerm]
    have hne : (pathBlockQubitRat hn (pathMediatorBlock e) z.1,PauliAxis.Z)≠(q,a) := by
      rw [pathBlockQubitRat_exact]
      exact fun he => h ⟨e,z.1,he.symm⟩
    simp only [hAxis,hne,ite_false]
  · rw [rationalLongitudinalXYZ_field_ne _ _ _ hz,zero_mul,ite_self]

attribute [local irreducible] rationalPathSiteTables rationalPathMediatorSolution rationalPathMediatorDrive
  rationalPathPerturbationBudget rationalParentPenalty rationalPathParentXYZ rationalPathMediatorSquares
  rationalPathSitePenalty

private theorem rationalPathXYZ_exchange_indep {n : ℕ} (hn : 1≤n) (Δ : ℕ) (t s τ β : ℚ)
    (u v : Fin (n-1) → Fin medD → ℚ) (e : Fin (nPath n-1)) (a : PauliAxis) :
    (rationalPathXYZ hn Δ t s τ β u).exchange e a=(rationalPathXYZ hn Δ t s τ β v).exchange e a := by
  let R := (rationalPathParentXYZ hn).scale (Δ : ℚ)
  let S := (rationalPathMediatorSquares hn β τ).scale (1/τ^8191)
  let T := rationalPathSitePenalty hn t s
  change R.exchange e a+(S.exchange e a+(T.exchange e a+(rationalPathMediatorReadout hn τ u).exchange e a))=
    R.exchange e a+(S.exchange e a+(T.exchange e a+(rationalPathMediatorReadout hn τ v).exchange e a))
  rw [rationalPathMediatorReadout_exchange,rationalPathMediatorReadout_exchange]

private theorem rationalPathXYZ_field_indep {n : ℕ} (hn : 1≤n) (Δ : ℕ) (t s τ β : ℚ)
    (u v : Fin (n-1) → Fin medD → ℚ) (q : Fin (nPath n)) (a : PauliAxis)
    (h : ¬ pathReadoutAddress hn q a) :
    (rationalPathXYZ hn Δ t s τ β u).field q a=(rationalPathXYZ hn Δ t s τ β v).field q a := by
  let R := (rationalPathParentXYZ hn).scale (Δ : ℚ)
  let S := (rationalPathMediatorSquares hn β τ).scale (1/τ^8191)
  let T := rationalPathSitePenalty hn t s
  change R.field q a+(S.field q a+(T.field q a+(rationalPathMediatorReadout hn τ u).field q a))=
    R.field q a+(S.field q a+(T.field q a+(rationalPathMediatorReadout hn τ v).field q a))
  rw [rationalPathMediatorReadout_field_outside _ _ _ _ _ h,rationalPathMediatorReadout_field_outside _ _ _ _ _ h]

theorem partIRationalCompute_fixedSupport {n : ℕ} (p : PartIRationalParameters) (hn : 2≤n) (δ : ℚ)
    (H K : Fin (n-1) → Matrix (Fin 64) (Fin 64) GaussianRat) :
    let b := (partIRationalCompute p hn δ H).1
    let c := (partIRationalCompute p hn δ K).1
    (∀ e a, b.exchange e a=c.exchange e a) ∧
    (∀ q a, ¬ pathReadoutAddress (show 1≤n by omega) q a → b.field q a=c.field q a) := by
  intro b c
  let η := δ/64
  let t := (rationalPathSiteScales n p.siteDrive η).1
  let s := (rationalPathSiteScales n p.siteDrive η).2
  let τ := rationalPathMediatorDrive n p.mediatorDrive η t s p.tableBound p.siteNorm
  let Δ := rationalParentPenalty p.parentGap
    (rationalPathPerturbationBudget n t s τ p.tableBound p.siteNorm p.mediatorReadNorm p.mediatorSquareNorm) η
  let bits := sufficientDyadicBits 0 (η/(xyzCoefficientCount (nPath n) : ℚ))
  let u (A : Fin (n-1) → Matrix (Fin 64) (Fin 64) GaussianRat) :=
    rationalPathMediatorSolution p.mediatorAxis τ (rationalPathSiteTables A t s p.siteGram p.siteStride
      p.siteExtra p.contactExtra (rationalPathSiteBits n η t s p.sitePrecision))
  have hN : 1≤n := by omega
  let F := rationalPathXYZ hN Δ t s τ p.mediatorAxis (u H)
  let G := rationalPathXYZ hN Δ t s τ p.mediatorAxis (u K)
  have hB : b=F.roundDown bits := by rfl
  have hC : c=G.roundDown bits := by rfl
  constructor
  · intro e a
    let M (X : RationalXYZChain (nPath n)) := X.exchange e a
    have hE : M (F.roundDown bits)=M (G.roundDown bits) :=
      congrArg (roundDyadicRat bits) (rationalPathXYZ_exchange_indep hN Δ t s τ p.mediatorAxis (u H) (u K) e a)
    exact (congrArg M hB).trans (hE.trans (congrArg M hC).symm)
  · intro q a h
    let M (X : RationalXYZChain (nPath n)) := X.field q a
    have hF : M (F.roundDown bits)=M (G.roundDown bits) :=
      congrArg (roundDyadicRat bits) (rationalPathXYZ_field_indep hN Δ t s τ p.mediatorAxis (u H) (u K) q a h)
    exact (congrArg M hB).trans (hF.trans (congrArg M hC).symm)

theorem partIRationalNormalize_fixedSupport {n : ℕ} (p : PartIRationalParameters) (hn : 2≤n) (δ : ℚ)
    (H K : Fin (n-1) → Matrix (Fin 64) (Fin 64) GaussianRat) :
    let b := partIRationalCompute p hn δ H
    let c := partIRationalCompute p hn δ K
    let F := partIRationalNormalize b.1 b.2
    let G := partIRationalNormalize c.1 c.2
    (∀ e a, F.exchange e a=G.exchange e a) ∧
    (∀ q a, ¬ pathReadoutAddress (show 1≤n by omega) q a → F.field q a=G.field q a) := by
  intro b c F G
  have hD : b.2=c.2 := (partIRationalCompute_normalizer hn δ H).trans (partIRationalCompute_normalizer hn δ K).symm
  obtain ⟨hJ,hF⟩ := partIRationalCompute_fixedSupport p hn δ H K
  change (∀ e a, b.1.exchange e a=c.1.exchange e a) at hJ
  change (∀ q a, ¬ pathReadoutAddress (show 1≤n by omega) q a → b.1.field q a=c.1.field q a) at hF
  constructor
  · intro e a
    exact congrArg₂ (fun D J : ℚ => (1/D)*J) hD (hJ e a)
  · intro q a h
    exact congrArg₂ (fun D F : ℚ => (1/D)*F) hD (hF q a h)

end QMA1D

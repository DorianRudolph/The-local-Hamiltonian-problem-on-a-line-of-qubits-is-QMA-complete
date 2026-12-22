import QMA1D.XYZMediatorExpressions
import QMA1D.RationalPathPhysicalEnergy

/-! Charged assembly and dyadic emission of the Part I physical chain. -/

namespace QMA1D

open BinaryRationalExpression XYZCoefficientExpressions

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def binaryPathPhysicalExpressions {n : ℕ} (hn : 1≤n) (Δ t s τ : BinaryRational) (β : ℚ)
    (u : Fin (n-1) → Fin medD → BinaryRational) : XYZCoefficientExpressions (nPath n) :=
  ((pathParentExpressions hn).scale (word Δ)).add
    (((pathMediatorSquareExpressions hn β (word τ)).scale ((inputConstant 1).div ((word τ).pow 8191))).add
      ((pathSitePenaltyExpressions hn (word t) (word s)).add (pathMediatorReadoutExpressions hn (word τ) (fun e j => word (u e j)))))

@[simp] theorem binaryPathPhysicalExpressions_value {n : ℕ} (hn : 1≤n) (Δ t s τ : BinaryRational) (β : ℚ)
    (u : Fin (n-1) → Fin medD → BinaryRational) (d : ℕ) (hΔ : Δ.value=(d : ℚ)) :
    (binaryPathPhysicalExpressions hn Δ t s τ β u).value=rationalPathXYZ hn d t.value s.value τ.value β (fun e j => (u e j).value) := by
  simp [binaryPathPhysicalExpressions,rationalPathXYZ,hΔ]

def binaryPathPhysicalExpressionSize (n : ℕ) : ℕ :=
  pathParentExpressionSize n+2+(1+(n-1)*(mediatorSquareExpressionSize 1+1))+16387+
    (1+2*n*(1843+130))+(1+(n-1)*(rotatedLongitudinalExpressionSize medD (mediatorPhysicalFieldExpressionSize 1 1)+1))+3

theorem binaryPathPhysicalExpressions_size {n : ℕ} (hn : 1≤n) (Δ t s τ : BinaryRational) (β : ℚ)
    (u : Fin (n-1) → Fin medD → BinaryRational) :
    (binaryPathPhysicalExpressions hn Δ t s τ β u).sizeBounded (binaryPathPhysicalExpressionSize n) := by
  have hP := scale_size (word Δ) _ (pathParentExpressions_size hn)
  have hM := scale_size ((inputConstant 1).div ((word τ).pow 8191)) _ (pathMediatorSquareExpressions_size hn β (word τ) (t := 1) le_rfl)
  have hS := pathSitePenaltyExpressions_size hn (word t) (word s) (w := 1) le_rfl le_rfl
  have hR := pathMediatorReadoutExpressions_size hn (word τ) (fun e j => word (u e j)) (t := 1) (s := 1) le_rfl (fun _ _ => le_rfl)
  have h := add_size _ _ hP (add_size _ _ hM (add_size _ _ hS hR))
  apply size_mono h
  simp only [binaryPathPhysicalExpressionSize,div_size,inputConstant_size,pow_size,word_size]
  omega

theorem binaryPathPhysicalExpressions_literals (β : ℚ) : ∃ c : ℕ, ∀ {n w : ℕ} (hn : 1≤n) (Δ t s τ : BinaryRational)
    (u : Fin (n-1) → Fin medD → BinaryRational), c≤w →
    (Δ.Canonical ∧ RatFitsBits w Δ.value) → (t.Canonical ∧ RatFitsBits w t.value) →
    (s.Canonical ∧ RatFitsBits w s.value) → (τ.Canonical ∧ RatFitsBits w τ.value) →
    (∀ e j, (u e j).Canonical ∧ RatFitsBits w (u e j).value) →
    (binaryPathPhysicalExpressions hn Δ t s τ β u).literalsBounded w := by
  obtain ⟨a,hP⟩ := pathParentExpressions_literals
  obtain ⟨b,hM⟩ := pathMediatorSquareExpressions_literals β
  obtain ⟨c,hS⟩ := pathSitePenaltyExpressions_literals
  obtain ⟨d,hR⟩ := pathMediatorReadoutExpressions_literals
  let C := a+b+c+d+1
  refine ⟨C,?_⟩
  intro n w hn Δ t s τ u hW hΔ ht hs hτ hu
  have hW' : 0<w := by dsimp only [C] at hW; omega
  have h₁ := inputConstant_bound 1 w (ratFitsBits_mono hW' (by unfold RatFitsBits; decide : RatFitsBits 1 (1:ℚ)))
  have hpm : ((pathParentExpressions hn).scale (word Δ)).literalsBounded w := by
    exact scale_literals _ _ hΔ (XYZCoefficientExpressions.literals_mono (hP hn) (by dsimp only [C] at hW; omega : a≤w))
  have hm := scale_literals ((inputConstant 1).div ((word τ).pow 8191)) _
    ⟨h₁,pow_bounded _ 8191 w hW' hτ⟩ (hM hn (word τ) (by dsimp only [C] at hW; omega) hτ)
  have hS' := hS hn (word t) (word s) (by dsimp only [C] at hW; omega) ht hs
  have hR' := hR hn (word τ) (fun e j => word (u e j)) (by dsimp only [C] at hW; omega) hτ hu
  exact add_literals _ _ hpm (add_literals _ _ hm (add_literals _ _ hS' hR'))

def binaryPathPhysical {n : ℕ} (hn : 1≤n) (p : ℕ) (Δ t s τ : BinaryRational) (β : ℚ)
    (u : Fin (n-1) → Fin medD → BinaryRational) : BinaryXYZChain (nPath n) × ℕ :=
  roundChain p (binaryPathPhysicalExpressions hn Δ t s τ β u)

theorem binaryPathPhysical_spec (β : ℚ) : ∃ c : ℕ, ∀ {n w : ℕ} (hn : 1≤n) (p d : ℕ) (Δ t s τ : BinaryRational)
    (u : Fin (n-1) → Fin medD → BinaryRational), c≤w → Δ.value=(d : ℚ) →
    (Δ.Canonical ∧ RatFitsBits w Δ.value) → (t.Canonical ∧ RatFitsBits w t.value) →
    (s.Canonical ∧ RatFitsBits w s.value) → (τ.Canonical ∧ RatFitsBits w τ.value) →
    (∀ e j, (u e j).Canonical ∧ RatFitsBits w (u e j).value) →
    let R := binaryPathPhysical hn p Δ t s τ β u
    R.1.value=(rationalPathXYZ hn d t.value s.value τ.value β (fun e j => (u e j).value)).roundDown p ∧
      (R.1.scalar.Canonical ∧ (∀ e a, (R.1.exchange e a).Canonical) ∧ ∀ i a, (R.1.field i a).Canonical) ∧
      R.2≤xyzCoefficientCount (nPath n)*(roundEntryBudget p w (binaryPathPhysicalExpressionSize n)+1) := by
  obtain ⟨c,hC⟩ := binaryPathPhysicalExpressions_literals β
  refine ⟨c,?_⟩
  intro n w hn p d Δ t s τ u hW hDe hΔ ht hs hτ hu R
  let E := binaryPathPhysicalExpressions hn Δ t s τ β u
  have hL := hC hn Δ t s τ u hW hΔ ht hs hτ hu
  have hS := binaryPathPhysicalExpressions_size hn Δ t s τ β u
  obtain ⟨he,hCost⟩ := roundChain_spec p w _ E hL hS
  rw [binaryPathPhysicalExpressions_value hn Δ t s τ β u d hDe] at he
  exact ⟨he,roundChain_canonical p w _ E hL hS,hCost⟩

end QMA1D

import QMA1D.RationalPathBlockBits
import QMA1D.RationalPathMediatorPhysical

/-! Polynomial-width fields and scalar shift emitted by the Part I mediator readout. -/

namespace QMA1D

set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

attribute [local irreducible] mediatorBasisFieldsRat centralProductRat mediatorControlCoefficientRat

theorem mediatorPhysicalFieldsRat_bits : ∃ C : ℕ, ∀ {w v : ℕ} (τ : ℚ) (u : Fin medD → ℚ),
    RatFitsBits w τ → (∀ j, RatFitsBits v (u j)) →
    let b := 1+medD*(C+medD*(1+2*w)+v+2)
    RatFitsBits b (mediatorPhysicalFieldsRat τ u).1 ∧ ∀ j, RatFitsBits b ((mediatorPhysicalFieldsRat τ u).2 j) := by
  obtain ⟨C,hC⟩ := finiteRatEntryBits (fun j : Fin medD => centralProductRat medD j.val)
  obtain ⟨A,hA⟩ := finiteRatEntryBits (fun j : Fin medD => (mediatorBasisFieldsRat j).1)
  obtain ⟨B,hB⟩ := finiteRatEntryBits (fun j : Fin medD × Fin medD => (mediatorBasisFieldsRat j.1).2 j.2)
  refine ⟨C+A+B,?_⟩
  intro w v τ u hτ hu b
  have hCoeff (r : Fin medD) : RatFitsBits (C+(1+medD*(1+2*w))+v) (mediatorControlCoefficientRat τ u r) := by
    have hP := ratFitsBits_pow (ratFitsBits_pow hτ 2) r.val
    have h := ratFitsBits_mul (ratFitsBits_div_total (hC r) hP) (hu r)
    have hp : 1+r.val*(1+2*w)≤1+medD*(1+2*w) := Nat.add_le_add_left (Nat.mul_le_mul_right _ r.isLt.le) _
    unfold mediatorControlCoefficientRat
    exact ratFitsBits_mono (Nat.add_le_add_right (Nat.add_le_add_left hp _) _) h
  let W := C+A+B+medD*(1+2*w)+v+1
  have hS (f : Fin medD → ℚ) (h : ∀ i, RatFitsBits W (f i)) : RatFitsBits b (∑ i, f i) := by
    simpa only [Finset.card_univ,Fintype.card_fin,W,b,Nat.add_assoc] using ratFitsBits_finset_sum Finset.univ f W (fun i _ => h i)
  have hSc (i : Fin medD) : RatFitsBits W (mediatorControlCoefficientRat τ u i*(mediatorBasisFieldsRat i).1) :=
    ratFitsBits_mono (by dsimp only [W]; omega) (ratFitsBits_mul (hCoeff i) (hA i))
  have hFi (j i : Fin medD) : RatFitsBits W (mediatorControlCoefficientRat τ u i*(mediatorBasisFieldsRat i).2 j) :=
    ratFitsBits_mono (by dsimp only [W]; omega) (ratFitsBits_mul (hCoeff i) (hB (i,j)))
  unfold mediatorPhysicalFieldsRat
  exact ⟨hS _ hSc,fun j => hS _ (hFi j)⟩

def mediatorReadoutBlockWidth (C w v : ℕ) : ℕ :=
  let B := 1+medD*(C+medD*(1+2*w)+v+2)
  let W := B+3+medD*(2*B+6)
  W+1+6*medD*(W+2)

theorem rationalPathMediatorReadout_bits : ∃ C : ℕ, ∀ {n w v : ℕ} (hn : 1≤n) (τ : ℚ)
    (u : Fin (n-1) → Fin medD → ℚ), RatFitsBits w τ → (∀ e i, RatFitsBits v (u e i)) →
    (rationalPathMediatorReadout hn τ u).fitsBits (1+(n-1)*(mediatorReadoutBlockWidth C w v+1)) := by
  obtain ⟨C,hC⟩ := mediatorPhysicalFieldsRat_bits
  refine ⟨C,?_⟩
  intro n w v hn τ u hτ hu
  have hTerm (e : Fin (n-1)) : (rationalPathRotatedBlock hn (pathMediatorBlock e)
      (rationalLongitudinalXYZ (mediatorPhysicalFieldsRat τ (u e)))).fitsBits (mediatorReadoutBlockWidth C w v) := by
    obtain ⟨hSc,hFi⟩ := hC τ (u e) hτ (hu e)
    exact rationalPathRotatedBlock_bits hn (pathMediatorBlock e) _ (rationalLongitudinalXYZ_bits _ hSc hFi)
  simpa only [rationalPathMediatorReadout,Fintype.card_fin] using RationalXYZChain.fitsBits_sum _ hTerm

end QMA1D

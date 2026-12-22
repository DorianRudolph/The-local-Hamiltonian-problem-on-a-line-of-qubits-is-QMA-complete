import QMA1D.ResponseSecondOrderBits
import QMA1D.ReferenceRationalByproductFields

/-! Widths of the computed site and edge counterfields. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem rationalPauliControl_bits : ∃ c : ℕ, ∀ (A : Matrix (Fin 2) (Fin 2) GaussianRat)
    (w : ℕ), (∀ i j, GaussianRatFitsBits w (A i j)) → ∀ a, RatFitsBits (c+8*w) (referenceRationalPauli a A) := by
  obtain ⟨c,hC⟩ := finiteGaussianEntryBits (fun ij : PauliAxis × Fin 2 × Fin 2 => gaussianRatPauli ij.1 ij.2.1 ij.2.2)
  refine ⟨1+2*(1+2*(2*c+2)+1)+2,fun A w hA a => ?_⟩
  have hM := GaussianRatFitsBits.matrix_mul (fun i j => hC (a,i,j)) hA
  have hT := GaussianRatFitsBits.trace (fun i => hM i i)
  unfold referenceRationalPauli
  have h := ratFitsBits_div_total hT.1 (by unfold RatFitsBits; decide : RatFitsBits 2 (2:ℚ))
  refine ratFitsBits_mono ?_ h
  simp only [Fintype.card_fin]
  omega

theorem referenceRationalSiteFields_bits : ∃ u v : ℕ, ∀ (p w r : ℕ) (K : Matrix (Fin 2) (Fin 2) GaussianRat)
    (hK : ∀ i j, GaussianRatFitsBits w (K i j)) (hW : ∀ i j, GaussianRatFitsBits r (responseRationalCoreBasis p i j)) (a : PauliAxis),
    RatFitsBits (2*rationalDeterminantBits 3 (max (u+8*w) (referenceFieldMatrixBitBound v r)))
      (referenceRationalSiteFields p K a) := by
  obtain ⟨c,hC⟩ := rationalPauliControl_bits
  obtain ⟨d,hD⟩ := referenceRationalFieldSolve_bits
  have hc : RatFitsBits 91 responseTargetRat := by
    unfold responseTargetRat
    rw [one_div]
    exact ratFitsBits_inv (ratFitsBits_two_pow 90) (by positivity)
  refine ⟨91+c,d,fun p w r K hK hW a => ?_⟩
  exact hD _ _ r _ hW (fun a => ratFitsBits_mono (by omega) (ratFitsBits_mul hc (hC K w hK a))) a

theorem referenceRationalByproductFields_bits : ∃ u v : ℕ, ∀ p (t : Fin 9 → ℚ) (w r : ℕ)
    (hB : ∀ i j, GaussianRatFitsBits w (responseComputedSecondOrder p t i j))
    (hW : ∀ i j, GaussianRatFitsBits r (responseRationalCoreBasis p i j)) (right : Bool) (a : PauliAxis),
    RatFitsBits (2*rationalDeterminantBits 3 (max (u+32*w) (referenceFieldMatrixBitBound v r)))
      (referenceRationalByproductFields p t right a) := by
  obtain ⟨c,hC⟩ := responseRationalPauliCoordinate_bits
  obtain ⟨d,hD⟩ := referenceRationalFieldSolve_bits
  refine ⟨c,d,fun p t w r hB hW right a => ?_⟩
  simp only [referenceRationalByproductFields,eagerFiniteMatrix_eq]
  exact hD _ _ r _ hW (fun a => ratFitsBits_neg (hC _ w hB _)) a

end QMA1D

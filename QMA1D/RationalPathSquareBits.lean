import QMA1D.RationalPathBlockBits
import QMA1D.RationalPathMediatorPhysical

/-! Polynomial-width coefficients of the mediator square penalty in Part I. -/

namespace QMA1D

set_option maxHeartbeats 1500000

private theorem fieldPair_fixed_bits {n : ℕ} (a : ℚ × (Fin n → ℚ)) :
    ∃ C : ℕ, RatFitsBits C a.1 ∧ ∀ j, RatFitsBits C (a.2 j) := by
  obtain ⟨C,hC⟩ := finiteRatEntryBits (fun _ : Unit => a.1)
  obtain ⟨D,hD⟩ := finiteRatEntryBits a.2
  exact ⟨C+D,ratFitsBits_mono (Nat.le_add_right ..) (hC ()),fun j => ratFitsBits_mono (Nat.le_add_left ..) (hD j)⟩

def longitudinalBlockWidth (q w : ℕ) : ℕ :=
  let W := w+3+q*(2*w+6)
  W+1+6*q*(W+2)

theorem rationalPathMediatorSector_bits {n w v : ℕ} (hn : 1≤n) (β τ : ℚ) (e : Fin (n-1))
    (L R : ℚ × (Fin 63 → ℚ)) (C : ℚ × (Fin medD → ℚ))
    (hβ : RatFitsBits w β) (hτ : RatFitsBits w τ)
    (hL : RatFitsBits v L.1 ∧ ∀ j, RatFitsBits v (L.2 j))
    (hR : RatFitsBits v R.1 ∧ ∀ j, RatFitsBits v (R.2 j))
    (hC : RatFitsBits v C.1 ∧ ∀ j, RatFitsBits v (C.2 j)) :
    (rationalPathMediatorSector hn β τ e L R C).fitsBits
      (2*longitudinalBlockWidth 63 v+longitudinalBlockWidth medD v+3*w+26) := by
  let m := pathMediatorBlock e
  let L' := rationalPathRotatedBlock hn (pathAuxContactBlock e false) (rationalLongitudinalXYZ L)
  let R' := rationalPathRotatedBlock hn (pathAuxContactBlock e true) (rationalLongitudinalXYZ R)
  let C' := rationalPathRotatedBlock hn m (rationalLongitudinalXYZ C)
  let l := rationalXYZBond (rationalPathMediatorLeftBond hn e) (if pathSiteIsOdd (bondLeft e) then .X else .Y) 1
  let r := rationalXYZBond (rationalPathMediatorRightBond hn e) (if pathSiteIsOdd (bondLeft e) then .Y else .X)
    (if pathSiteIsOdd (bondLeft e) then 1 else -1)
  have hl : L'.fitsBits (longitudinalBlockWidth 63 v) :=
    rationalPathRotatedBlock_bits hn (pathAuxContactBlock e false) _ (rationalLongitudinalXYZ_bits L hL.1 hL.2)
  have hr : R'.fitsBits (longitudinalBlockWidth 63 v) :=
    rationalPathRotatedBlock_bits hn (pathAuxContactBlock e true) _ (rationalLongitudinalXYZ_bits R hR.1 hR.2)
  have hC' : C'.fitsBits (longitudinalBlockWidth medD v) :=
    rationalPathRotatedBlock_bits hn m _ (rationalLongitudinalXYZ_bits C hC.1 hC.2)
  have h₁ : RatFitsBits 1 (1:ℚ) := by unfold RatFitsBits; decide
  have h₂ : RatFitsBits 2 (2:ℚ) := by unfold RatFitsBits; decide
  have hJ : l.fitsBits 4 := rationalXYZBond_bits _ _ _ h₁
  have hK : r.fitsBits 4 := rationalXYZBond_bits _ _ _ (by split; exacts [h₁,ratFitsBits_neg h₁])
  have hV := rationalPathRotatedField_bits hn m 0 .X 2 h₂
  have hW := rationalPathRotatedField_bits hn m (Fin.last 4095) .Y 2 h₂
  have hA := RationalXYZChain.fitsBits_scale (RationalXYZChain.fitsBits_add hV hJ) hτ
  have hB := RationalXYZChain.fitsBits_scale (RationalXYZChain.fitsBits_add hW hK) (ratFitsBits_mul hτ hβ)
  have hD := RationalXYZChain.fitsBits_add (RationalXYZChain.fitsBits_add (RationalXYZChain.fitsBits_add
    (RationalXYZChain.fitsBits_add hl hr) hC') hA) hB
  exact RationalXYZChain.fitsBits_mono hD (by omega)

theorem rationalPathMediatorSquares_bits (β : ℚ) : ∃ C D : ℕ, ∀ {n w : ℕ} (hn : 1≤n) (τ : ℚ),
    RatFitsBits w τ →
    let v := C+2*w+1
    (rationalPathMediatorSquares hn β τ).fitsBits
      (1+(n-1)*(2*longitudinalBlockWidth 63 v+longitudinalBlockWidth medD v+3*(w+D)+27)) := by
  obtain ⟨A,hA⟩ := fieldPair_fixed_bits (mediatorOuterFieldsRat 1)
  obtain ⟨B,hB⟩ := fieldPair_fixed_bits (mediatorOuterFieldsRat β)
  obtain ⟨G,hG⟩ := fieldPair_fixed_bits mediatorSquareFieldsRat
  obtain ⟨D,hD⟩ := finiteRatEntryBits (fun _ : Unit => β)
  refine ⟨A+B+G,D,?_⟩
  intro n w hn τ hτ v
  have hPow := ratFitsBits_pow hτ 2
  have hScale {q z : ℕ} (f : ℚ × (Fin q → ℚ))
      (hf : RatFitsBits z f.1 ∧ ∀ j, RatFitsBits z (f.2 j)) (hz : (1+2*w)+z≤v) :
      RatFitsBits v (rationalFieldPairScale (τ^2) f).1 ∧ ∀ j, RatFitsBits v ((rationalFieldPairScale (τ^2) f).2 j) :=
    ⟨ratFitsBits_mono hz (ratFitsBits_mul hPow hf.1),fun j => ratFitsBits_mono hz (ratFitsBits_mul hPow (hf.2 j))⟩
  have hL := hScale _ hA (by dsimp only [v]; omega)
  have hR := hScale _ hB (by dsimp only [v]; omega)
  have hC : RatFitsBits v mediatorSquareFieldsRat.1 ∧ ∀ j, RatFitsBits v (mediatorSquareFieldsRat.2 j) :=
    ⟨ratFitsBits_mono (by dsimp only [v]; omega) hG.1,fun j => ratFitsBits_mono (by dsimp only [v]; omega) (hG.2 j)⟩
  have hTerm (e : Fin (n-1)) := rationalPathMediatorSector_bits hn β τ e _ _ _
    (ratFitsBits_mono (q := w+D) (Nat.le_add_left ..) (hD ()))
    (ratFitsBits_mono (q := w+D) (Nat.le_add_right ..) hτ) hL hR hC
  simpa only [rationalPathMediatorSquares,Fintype.card_fin,Nat.add_assoc] using RationalXYZChain.fitsBits_sum _ hTerm

end QMA1D

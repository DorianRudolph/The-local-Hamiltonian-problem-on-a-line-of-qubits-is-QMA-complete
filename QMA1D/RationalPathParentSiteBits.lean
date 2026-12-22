import QMA1D.RationalPathBlockBits

/-! Polynomial-width parent and site penalty coefficients before final Part I rounding. -/

namespace QMA1D

set_option maxHeartbeats 1500000

theorem rationalPathParentXYZ_bits : ∃ C : ℕ, ∀ {n : ℕ} (hn : 1≤n),
    (rationalPathParentXYZ hn).fitsBits (1+(4*n)*(C+1)) := by
  obtain ⟨a,ha⟩ := RationalXYZChain.fixedFitsBits rationalDataParent
  obtain ⟨b,hb⟩ := RationalXYZChain.fixedFitsBits (rationalWeightedParent (rationalCentralWeightRoot medD))
  obtain ⟨c,hc⟩ := RationalXYZChain.fixedFitsBits (rationalWeightedParent (fun j : Fin 63 => j.val+1))
  let w := a+b+c
  let C := w+1+6*medD*(w+2)
  refine ⟨C,?_⟩
  intro n hn
  have hLocal (j : PathParentBlock n) : (rationalPathParentBlock j).fitsBits w := by
    rcases j with j|j|j
    · exact RationalXYZChain.fitsBits_mono ha (by dsimp only [w]; omega)
    · exact RationalXYZChain.fitsBits_mono hb (by dsimp only [w]; omega)
    · exact RationalXYZChain.fitsBits_mono hc (by dsimp only [w]; omega)
  have hLen (j : PathParentBlock n) : pathParentBlockLength j≤medD := by
    rcases j with j|j|j
    · exact (by decide : 7≤medD)
    · exact le_rfl
    · exact (by decide : 63≤medD)
  have hRot (j : PathParentBlock n) : (rationalPathRotatedBlock hn j (rationalPathParentBlock j)).fitsBits C :=
    RationalXYZChain.fitsBits_mono (rationalPathRotatedBlock_bits hn j _ (hLocal j))
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 (hLen j))) _)
  have h := RationalXYZChain.fitsBits_sum _ hRot
  refine RationalXYZChain.fitsBits_mono h (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)
  simp only [PathParentBlock,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega

theorem rationalPathSiteContact_bits : ∃ C : ℕ, ∀ {n w : ℕ} (hn : 1≤n) (e : Fin (n-1)) (side : Bool)
    (t : ℚ), RatFitsBits w t → (rationalPathSiteContact hn e side t).fitsBits (C+3*w) := by
  obtain ⟨a,ha⟩ := RationalXYZChain.fixedFitsBits (rationalLongitudinalXYZ siteSquareFieldsRat)
  obtain ⟨b,hb⟩ := RationalXYZChain.fixedFitsBits rationalDataContactSquare
  let A := a+1+6*63*(a+2)
  let B := b+1+6*7*(b+2)
  refine ⟨A+B+29,?_⟩
  intro n w hn e side t ht
  let aux := pathAuxContactBlock e side
  let data := pathDataContactBlock e side
  let F := rationalPathRotatedField hn aux 0
  let J (s : PauliAxis) := rationalXYZBond (rationalPathDataAuxBond hn e side)
    (cliffordPerm (pathBlockKind data) s).axis
  have hA : (rationalPathRotatedBlock hn aux (rationalLongitudinalXYZ siteSquareFieldsRat)).fitsBits A :=
    rationalPathRotatedBlock_bits hn aux _ ha
  have hB : (rationalPathRotatedBlock hn data rationalDataContactSquare).fitsBits B :=
    rationalPathRotatedBlock_bits hn data _ hb
  have hF : (F .X 2).fitsBits 6 := rationalPathRotatedField_bits hn aux 0 .X 2 (by unfold RatFitsBits; decide : RatFitsBits 2 (2:ℚ))
  have hG : (F .Y 1).fitsBits 5 := rationalPathRotatedField_bits hn aux 0 .Y 1 (by unfold RatFitsBits; decide : RatFitsBits 1 (1:ℚ))
  have hJ : (J .X (5/4)).fitsBits 6 := rationalXYZBond_bits _ _ _ (by norm_num [RatFitsBits] : RatFitsBits 3 (5/4:ℚ))
  have hI : (J .Y (3/4)).fitsBits 6 := rationalXYZBond_bits _ _ _ (by norm_num [RatFitsBits] : RatFitsBits 3 (3/4:ℚ))
  have hC := RationalXYZChain.fitsBits_scale (RationalXYZChain.fitsBits_add (RationalXYZChain.fitsBits_add hF hJ)
    (RationalXYZChain.fitsBits_add hG hI)) ht
  have hD := RationalXYZChain.fitsBits_scale hB (ratFitsBits_pow ht 2)
  exact RationalXYZChain.fitsBits_mono (RationalXYZChain.fitsBits_add (RationalXYZChain.fitsBits_add hA hC) hD)
    (by omega)

theorem rationalPathSitePenalty_bits : ∃ C : ℕ, ∀ {n w : ℕ} (hn : 1≤n) (t s : ℚ),
    RatFitsBits w t → RatFitsBits w s → (rationalPathSitePenalty hn t s).fitsBits (1+(2*n)*(C+130*w+3)) := by
  obtain ⟨C,hC⟩ := rationalPathSiteContact_bits
  refine ⟨C,?_⟩
  intro n w hn t s ht hs
  have h₁ : RatFitsBits 1 (1 : ℚ) := by unfold RatFitsBits; decide
  let d (e : Fin (n-1) × Bool) := if pathSiteIsOdd (pathContactSite e.1 e.2) then t else s
  have hD (e : Fin (n-1) × Bool) : RatFitsBits w (d e) := by unfold d; split <;> assumption
  have h (e : Fin (n-1) × Bool) : ((rationalPathSiteContact hn e.1 e.2 (d e)).scale (1/(d e)^127)).fitsBits (C+130*w+2) := by
    have hScale := ratFitsBits_div_total h₁ (ratFitsBits_pow (hD e) 127)
    exact RationalXYZChain.fitsBits_mono (RationalXYZChain.fitsBits_scale (hC hn e.1 e.2 _ (hD e)) hScale) (by omega)
  have hSum := RationalXYZChain.fitsBits_sum _ h
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hSum
  exact RationalXYZChain.fitsBits_mono hSum (by
    have h : (n-1)*2≤2*n := by omega
    exact Nat.add_le_add_left (Nat.mul_le_mul h (by omega)) _)

end QMA1D

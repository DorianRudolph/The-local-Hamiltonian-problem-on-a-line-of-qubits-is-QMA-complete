import QMA1D.XYZCoefficientExpressions
import QMA1D.RationalPathBlockBits

/-! Expression-level placement, rotation, and summation of the Part I blocks. -/

namespace QMA1D

open BinaryRationalExpression XYZCoefficientExpressions

set_option maxHeartbeats 1500000

private def pathAxisAddress (n : ℕ) : Fin (n*3) ≃ (Fin n × PauliAxis) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) responseAxisEquiv.symm)

def pathContactAddress (n : ℕ) : Fin ((n-1)*2) ≃ (Fin (n-1) × Bool) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finTwoEquiv)

def pathParentAddress (n : ℕ) : Fin (n+((n-1)+(n-1)*2)) ≃ PathParentBlock n :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (pathContactAddress n))))

def pathRotatedExpressionBlock {n : ℕ} (hn : 1≤n) (b : PathParentBlock n)
    (H : XYZCoefficientExpressions (pathParentBlockLength b)) : XYZCoefficientExpressions (nPath n) :=
  let k := pathParentBlockLength b
  let rot := cliffordPerm (pathBlockKind b)
  let E := pathAxisAddress (k-1)
  let F := pathAxisAddress k
  ofTerms H.scalar (fun r => let z := E r; (pathBlockBondRat hn b z.1,(rot z.2).axis))
    (fun r => let z := E r; H.exchange z.1 z.2)
    (fun r => let z := F r; (pathBlockQubitRat hn b z.1,(rot z.2).axis))
    (fun r => let z := F r; (H.field z.1 z.2).mul (inputConstant ((rot z.2).sign : ℚ)))

@[simp] theorem pathRotatedExpressionBlock_value {n : ℕ} (hn : 1≤n) (b : PathParentBlock n)
    (H : XYZCoefficientExpressions (pathParentBlockLength b)) :
    (pathRotatedExpressionBlock hn b H).value=rationalPathRotatedBlock hn b H.value := by
  let k := pathParentBlockLength b
  let rot := cliffordPerm (pathBlockKind b)
  have h := ofTerms_equiv_value (pathAxisAddress (k-1)) (pathAxisAddress k) H.scalar
    (fun z => (pathBlockBondRat hn b z.1,(rot z.2).axis)) (fun z => H.exchange z.1 z.2)
    (fun z => (pathBlockQubitRat hn b z.1,(rot z.2).axis))
    (fun z => (H.field z.1 z.2).mul (inputConstant ((rot z.2).sign : ℚ)))
  simpa only [k,rot,pathRotatedExpressionBlock,rationalPathRotatedBlock,XYZCoefficientExpressions.value,mul_value,inputConstant_value] using h

theorem pathRotatedExpressionBlock_size {n t : ℕ} (hn : 1≤n) (b : PathParentBlock n)
    (H : XYZCoefficientExpressions (pathParentBlockLength b)) (hH : H.sizeBounded t) :
    (pathRotatedExpressionBlock hn b H).sizeBounded (t+3+6*pathParentBlockLength b*(t+3)) := by
  let k := pathParentBlockLength b
  unfold pathRotatedExpressionBlock
  apply size_mono (ofTerms_size _ _ _ _ _ (t := t+2) (by omega) (hH.1.trans (by omega))
    (fun i => (hH.2.1 _ _).trans (by omega)) (fun i => by
      rw [mul_size,inputConstant_size]
      have h := hH.2.2 ((pathAxisAddress (pathParentBlockLength b)) i).1 ((pathAxisAddress (pathParentBlockLength b)) i).2
      omega))
  change t+2+1+((k-1)*3+k*3)*(t+2+1)≤t+3+6*k*(t+3)
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

theorem pathRotatedExpressionBlock_literals {n w : ℕ} (hn : 1≤n) (b : PathParentBlock n)
    (H : XYZCoefficientExpressions (pathParentBlockLength b)) (hw : 0<w) (hH : H.literalsBounded w) :
    (pathRotatedExpressionBlock hn b H).literalsBounded w := by
  have hSign (a : PauliAxis) : RatFitsBits w ((cliffordPerm (pathBlockKind b) a).sign : ℚ) := by
    refine ratFitsBits_mono hw ?_
    generalize pathBlockKind b=k
    cases k <;> cases a <;> unfold RatFitsBits <;> decide
  unfold pathRotatedExpressionBlock
  exact ofTerms_literals _ _ _ _ _ hw hH.1 (fun _ => hH.2.1 _ _)
    (fun _ => ⟨hH.2.2 _ _,inputConstant_bound _ _ (hSign _)⟩)

def pathParentExpressions {n : ℕ} (hn : 1≤n) : XYZCoefficientExpressions (nPath n) :=
  sumFin fun i => let b := pathParentAddress n i; pathRotatedExpressionBlock hn b (constants (rationalPathParentBlock b))

@[simp] theorem pathParentExpressions_value {n : ℕ} (hn : 1≤n) :
    (pathParentExpressions hn).value=rationalPathParentXYZ hn := by
  have h := sumFin_equiv_value (pathParentAddress n) (fun b => pathRotatedExpressionBlock hn b (constants (rationalPathParentBlock b)))
  simpa only [pathParentExpressions,pathRotatedExpressionBlock_value,constants_value,rationalPathParentXYZ] using h

def pathParentExpressionSize (n : ℕ) : ℕ := 1+4*n*(5+24*medD)

theorem pathParentExpressions_size {n : ℕ} (hn : 1≤n) :
    (pathParentExpressions hn).sizeBounded (pathParentExpressionSize n) := by
  have hLen (b : PathParentBlock n) : pathParentBlockLength b≤medD := by
    rcases b with b|b|b
    · exact (by decide : 7≤medD)
    · exact le_rfl
    · exact (by decide : 63≤medD)
  have h (b : PathParentBlock n) :
      (pathRotatedExpressionBlock hn b (constants (rationalPathParentBlock b))).sizeBounded (4+24*medD) := by
    refine size_mono (pathRotatedExpressionBlock_size hn b _ (constants_size _)) ?_
    have h := Nat.mul_le_mul_left 24 (hLen b)
    omega
  refine size_mono (sumFin_size _ (fun i => h (pathParentAddress n i))) ?_
  unfold pathParentExpressionSize
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

theorem pathParentExpressions_literals : ∃ w : ℕ, ∀ {n : ℕ} (hn : 1≤n), (pathParentExpressions hn).literalsBounded w := by
  obtain ⟨a,ha⟩ := RationalXYZChain.fixedFitsBits rationalDataParent
  obtain ⟨b,hb⟩ := RationalXYZChain.fixedFitsBits (rationalWeightedParent (rationalCentralWeightRoot medD))
  obtain ⟨c,hc⟩ := RationalXYZChain.fixedFitsBits (rationalWeightedParent (fun j : Fin 63 => j.val+1))
  let w := a+b+c+1
  refine ⟨w,?_⟩
  intro n hn
  have hw : 0<w := by dsimp only [w]; omega
  have h (j : PathParentBlock n) : (rationalPathParentBlock j).fitsBits w := by
    rcases j with j|j|j
    · exact RationalXYZChain.fitsBits_mono ha (by dsimp only [w]; omega)
    · exact RationalXYZChain.fitsBits_mono hb (by dsimp only [w]; omega)
    · exact RationalXYZChain.fitsBits_mono hc (by dsimp only [w]; omega)
  apply sumFin_literals _ hw
  intro i
  let b := pathParentAddress n i
  exact pathRotatedExpressionBlock_literals hn b _ hw (constants_literals _ (h b).1 (h b).2.1 (h b).2.2)

def pathSiteContactExpressions {n : ℕ} (hn : 1≤n) (e : Fin (n-1)) (side : Bool) (t : BinaryRationalExpression) :
    XYZCoefficientExpressions (nPath n) :=
  let aux := pathAuxContactBlock e side
  let data := pathDataContactBlock e side
  let F (a : PauliAxis) (h : ℚ) := constants (rationalPathRotatedField hn aux 0 a h)
  let J (a : PauliAxis) (j : ℚ) := constants (rationalXYZBond (rationalPathDataAuxBond hn e side) (cliffordPerm (pathBlockKind data) a).axis j)
  let A := pathRotatedExpressionBlock hn aux (constants (rationalLongitudinalXYZ siteSquareFieldsRat))
  let B := pathRotatedExpressionBlock hn data (constants rationalDataContactSquare)
  let C := ((F .X 2).add (J .X (5/4))).add ((F .Y 1).add (J .Y (3/4)))
  (A.add (C.scale t)).add (B.scale (t.pow 2))

@[simp] theorem pathSiteContactExpressions_value {n : ℕ} (hn : 1≤n) (e : Fin (n-1)) (side : Bool)
    (t : BinaryRationalExpression) : (pathSiteContactExpressions hn e side t).value=rationalPathSiteContact hn e side t.value := by
  simp [pathSiteContactExpressions,rationalPathSiteContact]

theorem pathSiteContactExpressions_size {n : ℕ} (hn : 1≤n) (e : Fin (n-1)) (side : Bool) (t : BinaryRationalExpression) :
    (pathSiteContactExpressions hn e side t).sizeBounded (1710+3*t.size) := by
  let aux := pathAuxContactBlock e side
  let data := pathDataContactBlock e side
  let F (a : PauliAxis) (h : ℚ) := constants (rationalPathRotatedField hn aux 0 a h)
  let J (a : PauliAxis) (j : ℚ) := constants (rationalXYZBond (rationalPathDataAuxBond hn e side) (cliffordPerm (pathBlockKind data) a).axis j)
  let A := pathRotatedExpressionBlock hn aux (constants (rationalLongitudinalXYZ siteSquareFieldsRat))
  let B := pathRotatedExpressionBlock hn data (constants rationalDataContactSquare)
  let C := ((F .X 2).add (J .X (5/4))).add ((F .Y 1).add (J .Y (3/4)))
  have hA : A.sizeBounded (4+24*63) := pathRotatedExpressionBlock_size hn aux _ (constants_size _)
  have hB : B.sizeBounded (4+24*7) := pathRotatedExpressionBlock_size hn data _ (constants_size _)
  have hC : C.sizeBounded 7 := add_size _ _ (add_size _ _ (constants_size _) (constants_size _))
    (add_size _ _ (constants_size _) (constants_size _))
  have h := add_size _ _ (add_size _ _ hA (scale_size t C hC)) (scale_size (t.pow 2) B hB)
  change ((A.add (C.scale t)).add (B.scale (t.pow 2))).sizeBounded _
  apply size_mono h
  rw [pow_size]
  omega

theorem pathSiteContactExpressions_literals : ∃ c : ℕ, ∀ {n w : ℕ} (hn : 1≤n) (e : Fin (n-1)) (side : Bool)
    (t : BinaryRationalExpression), c≤w → t.literalsBounded w → (pathSiteContactExpressions hn e side t).literalsBounded w := by
  obtain ⟨a,ha⟩ := RationalXYZChain.fixedFitsBits (rationalLongitudinalXYZ siteSquareFieldsRat)
  obtain ⟨b,hb⟩ := RationalXYZChain.fixedFitsBits rationalDataContactSquare
  let c := a+b+6
  refine ⟨c,?_⟩
  intro n w hn e side t hw ht
  let aux := pathAuxContactBlock e side
  let data := pathDataContactBlock e side
  let F (a : PauliAxis) (h : ℚ) := constants (rationalPathRotatedField hn aux 0 a h)
  let J (a : PauliAxis) (j : ℚ) := constants (rationalXYZBond (rationalPathDataAuxBond hn e side) (cliffordPerm (pathBlockKind data) a).axis j)
  have hw' : 0<w := by dsimp only [c] at hw; omega
  have ⟨ha₀,ha₁,ha₂⟩ := RationalXYZChain.fitsBits_mono ha (by dsimp only [c] at hw; omega : a≤w)
  have ⟨hb₀,hb₁,hb₂⟩ := RationalXYZChain.fitsBits_mono hb (by dsimp only [c] at hw; omega : b≤w)
  have hA := pathRotatedExpressionBlock_literals hn aux _ hw' (constants_literals _ ha₀ ha₁ ha₂)
  have hB := pathRotatedExpressionBlock_literals hn data _ hw' (constants_literals _ hb₀ hb₁ hb₂)
  have hField (x : PauliAxis) (s : ℚ) (hs : RatFitsBits 2 s) : (F x s).literalsBounded w := by
    obtain ⟨h₀,h₁,h₂⟩ := RationalXYZChain.fitsBits_mono (rationalPathRotatedField_bits hn aux 0 x s hs)
      (by dsimp only [c] at hw; omega : 6≤w)
    exact constants_literals _ h₀ h₁ h₂
  have hBond (x : PauliAxis) (s : ℚ) (hs : RatFitsBits 3 s) : (J x s).literalsBounded w := by
    obtain ⟨h₀,h₁,h₂⟩ := RationalXYZChain.fitsBits_mono (rationalXYZBond_bits (rationalPathDataAuxBond hn e side)
      (cliffordPerm (pathBlockKind data) x).axis s hs) (by dsimp only [c] at hw; omega : 6≤w)
    exact constants_literals _ h₀ h₁ h₂
  have hC := add_literals _ _ (add_literals _ _ (hField .X 2 (by norm_num [RatFitsBits])) (hBond .X (5/4) (by norm_num [RatFitsBits])))
    (add_literals _ _ (hField .Y 1 (by norm_num [RatFitsBits])) (hBond .Y (3/4) (by norm_num [RatFitsBits])))
  exact add_literals _ _ (add_literals _ _ hA (scale_literals _ _ ht hC)) (scale_literals _ _ (pow_bounded _ 2 w hw' ht) hB)

def pathSitePenaltyExpressions {n : ℕ} (hn : 1≤n) (t s : BinaryRationalExpression) : XYZCoefficientExpressions (nPath n) :=
  sumFin fun i =>
    let e := pathContactAddress n i
    let d := if pathSiteIsOdd (pathContactSite e.1 e.2) then t else s
    (pathSiteContactExpressions hn e.1 e.2 d).scale ((inputConstant 1).div (d.pow 127))

@[simp] theorem pathSitePenaltyExpressions_value {n : ℕ} (hn : 1≤n) (t s : BinaryRationalExpression) :
    (pathSitePenaltyExpressions hn t s).value=rationalPathSitePenalty hn t.value s.value := by
  let H (e : Fin (n-1) × Bool) :=
    let d := if pathSiteIsOdd (pathContactSite e.1 e.2) then t else s
    (pathSiteContactExpressions hn e.1 e.2 d).scale ((inputConstant 1).div (d.pow 127))
  have h := sumFin_equiv_value (pathContactAddress n) H
  change (XYZCoefficientExpressions.sumFin (fun i => H (pathContactAddress n i))).value=_
  rw [h,rationalPathSitePenalty]
  congr 1
  funext e
  simp only [H]
  split <;> simp

theorem pathSitePenaltyExpressions_size {n w : ℕ} (hn : 1≤n) (t s : BinaryRationalExpression)
    (ht : t.size≤w) (hs : s.size≤w) : (pathSitePenaltyExpressions hn t s).sizeBounded (1+2*n*(1843+130*w)) := by
  refine size_mono (sumFin_size _ (s := 1842+130*w) ?_) ?_
  · intro i
    let e := pathContactAddress n i
    let d := if pathSiteIsOdd (pathContactSite e.1 e.2) then t else s
    have hd : d.size≤w := by unfold d; split <;> assumption
    have h := scale_size ((inputConstant 1).div (d.pow 127)) _ (pathSiteContactExpressions_size hn e.1 e.2 d)
    apply size_mono h
    simp only [div_size,inputConstant_size,pow_size]
    omega
  · rw [show 1842+130*w+1=1843+130*w by omega]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (show (n-1)*2≤2*n by omega)) 1

theorem pathSitePenaltyExpressions_literals : ∃ c : ℕ, ∀ {n w : ℕ} (hn : 1≤n) (t s : BinaryRationalExpression),
    c≤w → t.literalsBounded w → s.literalsBounded w → (pathSitePenaltyExpressions hn t s).literalsBounded w := by
  obtain ⟨c,hC⟩ := pathSiteContactExpressions_literals
  refine ⟨c+1,?_⟩
  intro n w hn t s hw ht hs
  have hw' : 0<w := by omega
  have h₁ := inputConstant_bound 1 w (ratFitsBits_mono hw' (by unfold RatFitsBits; decide : RatFitsBits 1 (1:ℚ)))
  apply sumFin_literals _ hw'
  intro i
  let e := pathContactAddress n i
  let d := if pathSiteIsOdd (pathContactSite e.1 e.2) then t else s
  have hd : d.literalsBounded w := by unfold d; split <;> assumption
  exact scale_literals _ _ ⟨h₁,pow_bounded _ 127 w hw' hd⟩ (hC hn e.1 e.2 d (by omega) hd)

end QMA1D

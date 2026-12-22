import QMA1D.XYZPathExpressions
import QMA1D.RationalPathSquareBits

/-! Expression-level construction of the mediator exchange and readout coefficients. -/

namespace QMA1D

open BinaryRationalExpression XYZCoefficientExpressions

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def longitudinalExpressions {n : ℕ} (a : BinaryRationalExpression × (Fin n → BinaryRationalExpression)) : XYZCoefficientExpressions n :=
  let g (i : Fin n) := (a.2 i).div (inputConstant 2)
  ofTerms (a.1.add (BinaryRationalExpression.sumFin g)) (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (fun i : Fin n => (i,.Z)) (fun i => (g i).negate)

@[simp] theorem longitudinalExpressions_value {n : ℕ} (a : BinaryRationalExpression × (Fin n → BinaryRationalExpression)) :
    (longitudinalExpressions a).value=rationalLongitudinalXYZ (a.1.value,fun i => (a.2 i).value) := by
  let g (i : Fin n) := (a.2 i).div (inputConstant 2)
  have h := ofTerms_equiv_value finZeroEquiv (Equiv.refl (Fin n)) (a.1.add (BinaryRationalExpression.sumFin g))
    (fun i : Empty => i.elim) (fun i : Empty => (i.elim : BinaryRationalExpression)) (fun i : Fin n => (i,.Z)) (fun i => (g i).negate)
  have he (i : Fin 0) : (finZeroEquiv i).elim=(i.elim0 : Fin (n-1) × PauliAxis) := i.elim0
  have hE (i : Fin 0) : (finZeroEquiv i).elim=(i.elim0 : BinaryRationalExpression) := i.elim0
  have h₀ (i : Empty) : (i.elim : BinaryRationalExpression).value=(i.elim : ℚ) := i.elim
  simpa only [longitudinalExpressions,rationalLongitudinalXYZ,Equiv.refl_apply,he,hE,h₀,
    BinaryRationalExpression.add_value,BinaryRationalExpression.sumFin_value,g,div_value,inputConstant_value,
    show ∀ z : BinaryRationalExpression, z.negate.value=-z.value from fun _ => rfl] using h

def longitudinalExpressionsSize (n t : ℕ) : ℕ :=
  let b := t+2+n*(t+4)
  b+5+n*(b+5)

theorem longitudinalExpressions_size {n t : ℕ} (a : BinaryRationalExpression × (Fin n → BinaryRationalExpression))
    (h₁ : a.1.size≤t) (h₂ : ∀ i, (a.2 i).size≤t) : (longitudinalExpressions a).sizeBounded (longitudinalExpressionsSize n t) := by
  let g (i : Fin n) := (a.2 i).div (inputConstant 2)
  let b := t+2+n*(t+4)
  have hg (i : Fin n) : (g i).size≤t+3 := by simp only [g,div_size,inputConstant_size]; have := h₂ i; omega
  have hsum := BinaryRationalExpression.sumFin_size_le g (t+3) hg
  have h : (a.1.add (BinaryRationalExpression.sumFin g)).size≤b := by
    rw [BinaryRationalExpression.add_size]
    change (BinaryRationalExpression.sumFin g).size≤1+n*(t+3+1) at hsum
    dsimp only [b]
    rw [show t+3+1=t+4 by omega] at hsum
    omega
  unfold longitudinalExpressions
  apply size_mono (ofTerms_size _ _ _ _ _ (t := b+4) (by omega) (h.trans (by omega)) (fun i => i.elim0)
    (fun i => by have hi := hg i; change (g i).size+1≤b+4; dsimp only [b]; omega))
  change b+4+1+(0+n)*(b+4+1)≤b+5+n*(b+5)
  simp only [zero_add]
  rw [show b+4+1=b+5 by omega]

theorem longitudinalExpressions_literals {n w : ℕ} (a : BinaryRationalExpression × (Fin n → BinaryRationalExpression))
    (hw : 2≤w) (h₁ : a.1.literalsBounded w) (h₂ : ∀ i, (a.2 i).literalsBounded w) : (longitudinalExpressions a).literalsBounded w := by
  have hC := inputConstant_bound 2 w (ratFitsBits_mono hw (by norm_num [RatFitsBits] : RatFitsBits 2 (2:ℚ)))
  have hg (i : Fin n) : ((a.2 i).div (inputConstant 2)).literalsBounded w := ⟨h₂ i,hC⟩
  exact ofTerms_literals _ _ _ _ _ (by omega) ⟨h₁,BinaryRationalExpression.sumFin_bounded _ _ (by omega) hg⟩
    (fun i => i.elim0) hg

def constantFieldPair {n : ℕ} (a : ℚ × (Fin n → ℚ)) : BinaryRationalExpression × (Fin n → BinaryRationalExpression) :=
  (inputConstant a.1,fun i => inputConstant (a.2 i))

def scaleExpressionFieldPair {n : ℕ} (c : BinaryRationalExpression) (a : BinaryRationalExpression × (Fin n → BinaryRationalExpression)) :
    BinaryRationalExpression × (Fin n → BinaryRationalExpression) := (c.mul a.1,fun i => c.mul (a.2 i))

def pathMediatorSquareExpression {n : ℕ} (hn : 1≤n) (β : ℚ) (τ : BinaryRationalExpression) (e : Fin (n-1)) : XYZCoefficientExpressions (nPath n) :=
    let m := pathMediatorBlock e
    let L := pathRotatedExpressionBlock hn (pathAuxContactBlock e false)
      (longitudinalExpressions (scaleExpressionFieldPair (τ.pow 2) (constantFieldPair (mediatorOuterFieldsRat 1))))
    let R := pathRotatedExpressionBlock hn (pathAuxContactBlock e true)
      (longitudinalExpressions (scaleExpressionFieldPair (τ.pow 2) (constantFieldPair (mediatorOuterFieldsRat β))))
    let C := pathRotatedExpressionBlock hn m (longitudinalExpressions (constantFieldPair mediatorSquareFieldsRat))
    let l := constants (rationalXYZBond (rationalPathMediatorLeftBond hn e) (if pathSiteIsOdd (bondLeft e) then .X else .Y) 1)
    let r := constants (rationalXYZBond (rationalPathMediatorRightBond hn e) (if pathSiteIsOdd (bondLeft e) then .Y else .X)
      (if pathSiteIsOdd (bondLeft e) then 1 else -1))
    let A := (constants (rationalPathRotatedField hn m 0 .X 2)).add l
    let B := (constants (rationalPathRotatedField hn m (Fin.last 4095) .Y 2)).add r
    (((L.add R).add C).add (A.scale τ)).add (B.scale (τ.mul (inputConstant β)))

def pathMediatorSquareExpressions {n : ℕ} (hn : 1≤n) (β : ℚ) (τ : BinaryRationalExpression) : XYZCoefficientExpressions (nPath n) :=
  sumFin (pathMediatorSquareExpression hn β τ)

@[simp] theorem pathMediatorSquareExpressions_value {n : ℕ} (hn : 1≤n) (β : ℚ) (τ : BinaryRationalExpression) :
    (pathMediatorSquareExpressions hn β τ).value=rationalPathMediatorSquares hn β τ.value := by
  simp [pathMediatorSquareExpressions,pathMediatorSquareExpression,rationalPathMediatorSquares,rationalPathMediatorSector,
    scaleExpressionFieldPair,constantFieldPair,rationalFieldPairScale]

def rotatedLongitudinalExpressionSize (n t : ℕ) : ℕ :=
  let b := longitudinalExpressionsSize n t
  b+3+6*n*(b+3)

theorem rotatedLongitudinalExpression_size {n t : ℕ} (hn : 1≤n) (b : PathParentBlock n)
    (a : BinaryRationalExpression × (Fin (pathParentBlockLength b) → BinaryRationalExpression))
    (h₁ : a.1.size≤t) (h₂ : ∀ i, (a.2 i).size≤t) :
    (pathRotatedExpressionBlock hn b (longitudinalExpressions a)).sizeBounded (rotatedLongitudinalExpressionSize (pathParentBlockLength b) t) :=
  pathRotatedExpressionBlock_size hn b _ (longitudinalExpressions_size a h₁ h₂)

theorem rotatedLongitudinalExpression_literals {n w : ℕ} (hn : 1≤n) (b : PathParentBlock n)
    (a : BinaryRationalExpression × (Fin (pathParentBlockLength b) → BinaryRationalExpression))
    (hw : 2≤w) (h₁ : a.1.literalsBounded w) (h₂ : ∀ i, (a.2 i).literalsBounded w) :
    (pathRotatedExpressionBlock hn b (longitudinalExpressions a)).literalsBounded w :=
  pathRotatedExpressionBlock_literals hn b _ (by omega) (longitudinalExpressions_literals a hw h₁ h₂)

def mediatorSquareExpressionSize (t : ℕ) : ℕ :=
  2*rotatedLongitudinalExpressionSize 63 (2*t+5)+rotatedLongitudinalExpressionSize medD 1+2*t+14

theorem pathMediatorSquareExpressions_size {n t : ℕ} (hn : 1≤n) (β : ℚ) (τ : BinaryRationalExpression) (hτ : τ.size≤t) :
    (pathMediatorSquareExpressions hn β τ).sizeBounded (1+(n-1)*(mediatorSquareExpressionSize t+1)) := by
  apply sumFin_size
  intro e
  let m := pathMediatorBlock e
  let P (a : ℚ × (Fin 63 → ℚ)) := scaleExpressionFieldPair (τ.pow 2) (constantFieldPair a)
  let L := pathRotatedExpressionBlock hn (pathAuxContactBlock e false) (longitudinalExpressions (P (mediatorOuterFieldsRat 1)))
  let R := pathRotatedExpressionBlock hn (pathAuxContactBlock e true) (longitudinalExpressions (P (mediatorOuterFieldsRat β)))
  let C := pathRotatedExpressionBlock hn m (longitudinalExpressions (constantFieldPair mediatorSquareFieldsRat))
  let l := constants (rationalXYZBond (rationalPathMediatorLeftBond hn e) (if pathSiteIsOdd (bondLeft e) then .X else .Y) 1)
  let r := constants (rationalXYZBond (rationalPathMediatorRightBond hn e) (if pathSiteIsOdd (bondLeft e) then .Y else .X)
    (if pathSiteIsOdd (bondLeft e) then 1 else -1))
  let A := (constants (rationalPathRotatedField hn m 0 .X 2)).add l
  let B := (constants (rationalPathRotatedField hn m (Fin.last 4095) .Y 2)).add r
  have hP (a : ℚ × (Fin 63 → ℚ)) : (P a).1.size≤2*t+5 ∧ ∀ i, ((P a).2 i).size≤2*t+5 := by
    simp only [P,scaleExpressionFieldPair,constantFieldPair,mul_size,pow_size,inputConstant_size]
    exact ⟨by omega,fun _ => by omega⟩
  have hL : L.sizeBounded (rotatedLongitudinalExpressionSize 63 (2*t+5)) :=
    rotatedLongitudinalExpression_size hn (pathAuxContactBlock e false) _ (hP _).1 (hP _).2
  have hR : R.sizeBounded (rotatedLongitudinalExpressionSize 63 (2*t+5)) :=
    rotatedLongitudinalExpression_size hn (pathAuxContactBlock e true) _ (hP _).1 (hP _).2
  have hC : C.sizeBounded (rotatedLongitudinalExpressionSize medD 1) := rotatedLongitudinalExpression_size hn m _ le_rfl (fun _ => le_rfl)
  have hA : A.sizeBounded 3 := add_size _ _ (constants_size _) (constants_size _)
  have hB : B.sizeBounded 3 := add_size _ _ (constants_size _) (constants_size _)
  have h := add_size _ _ (add_size _ _ (add_size _ _ (add_size _ _ hL hR) hC) (scale_size τ A hA))
    (scale_size (τ.mul (inputConstant β)) B hB)
  apply size_mono h
  simp only [mediatorSquareExpressionSize,mul_size,inputConstant_size]
  omega

private theorem fixedFieldPairBits {n : ℕ} (a : ℚ × (Fin n → ℚ)) : ∃ c : ℕ, RatFitsBits c a.1 ∧ ∀ i, RatFitsBits c (a.2 i) := by
  obtain ⟨c,hc⟩ := finiteRatEntryBits (fun _ : Unit => a.1)
  obtain ⟨d,hd⟩ := finiteRatEntryBits a.2
  exact ⟨c+d,ratFitsBits_mono (Nat.le_add_right ..) (hc ()),fun i => ratFitsBits_mono (Nat.le_add_left ..) (hd i)⟩

theorem pathMediatorSquareExpressions_literals (β : ℚ) : ∃ c : ℕ, ∀ {n w : ℕ} (hn : 1≤n) (τ : BinaryRationalExpression),
    c≤w → τ.literalsBounded w → (pathMediatorSquareExpressions hn β τ).literalsBounded w := by
  obtain ⟨a,ha⟩ := fixedFieldPairBits (mediatorOuterFieldsRat 1)
  obtain ⟨b,hb⟩ := fixedFieldPairBits (mediatorOuterFieldsRat β)
  obtain ⟨c,hc⟩ := fixedFieldPairBits mediatorSquareFieldsRat
  obtain ⟨d,hd⟩ := finiteRatEntryBits (fun _ : Unit => β)
  let C := a+b+c+d+6
  refine ⟨C,?_⟩
  intro n w hn τ hw hτ
  have hw' : 2≤w := by dsimp only [C] at hw; omega
  have hP {k z : ℕ} (f : ℚ × (Fin k → ℚ)) (h : RatFitsBits z f.1 ∧ ∀ j, RatFitsBits z (f.2 j)) (hz : z≤w) :
      (constantFieldPair f).1.literalsBounded w ∧ ∀ j, ((constantFieldPair f).2 j).literalsBounded w :=
    ⟨inputConstant_bound _ _ (ratFitsBits_mono hz h.1),fun i => inputConstant_bound _ _ (ratFitsBits_mono hz (h.2 i))⟩
  have hL := hP _ ha (by dsimp only [C] at hw; omega)
  have hR := hP _ hb (by dsimp only [C] at hw; omega)
  have hM := hP _ hc (by dsimp only [C] at hw; omega)
  have hβ := inputConstant_bound β w (ratFitsBits_mono (by dsimp only [C] at hw; omega) (hd ()))
  have hτ₂ := pow_bounded τ 2 w (by omega) hτ
  apply sumFin_literals _ (by omega)
  intro e
  let m := pathMediatorBlock e
  let l := rationalXYZBond (rationalPathMediatorLeftBond hn e) (if pathSiteIsOdd (bondLeft e) then .X else .Y) 1
  let r := rationalXYZBond (rationalPathMediatorRightBond hn e) (if pathSiteIsOdd (bondLeft e) then .Y else .X)
    (if pathSiteIsOdd (bondLeft e) then 1 else -1)
  have hL' := rotatedLongitudinalExpression_literals hn (pathAuxContactBlock e false)
    (scaleExpressionFieldPair (τ.pow 2) (constantFieldPair (mediatorOuterFieldsRat 1))) hw' ⟨hτ₂,hL.1⟩ (fun i => ⟨hτ₂,hL.2 i⟩)
  have hR' := rotatedLongitudinalExpression_literals hn (pathAuxContactBlock e true)
    (scaleExpressionFieldPair (τ.pow 2) (constantFieldPair (mediatorOuterFieldsRat β))) hw' ⟨hτ₂,hR.1⟩ (fun i => ⟨hτ₂,hR.2 i⟩)
  have hM' := rotatedLongitudinalExpression_literals hn m (constantFieldPair mediatorSquareFieldsRat) hw' hM.1 hM.2
  have h₁ : RatFitsBits 1 (1:ℚ) := by unfold RatFitsBits; decide
  have h₂ : RatFitsBits 2 (2:ℚ) := by unfold RatFitsBits; decide
  have hLbond : l.fitsBits 4 := rationalXYZBond_bits _ _ _ h₁
  have hRbond : r.fitsBits 4 := rationalXYZBond_bits _ _ _ (by split_ifs; exacts [h₁,ratFitsBits_neg h₁])
  have hXfield := rationalPathRotatedField_bits hn m 0 .X 2 h₂
  have hYfield := rationalPathRotatedField_bits hn m (Fin.last 4095) .Y 2 h₂
  have hFixed {H : RationalXYZChain (nPath n)} {s : ℕ} (h : H.fitsBits s) (hs : s≤6) : (constants H).literalsBounded w := by
    let h' := RationalXYZChain.fitsBits_mono h (by dsimp only [C] at hw; omega : s≤w)
    exact constants_literals _ h'.1 h'.2.1 h'.2.2
  have hA := add_literals _ _ (hFixed hXfield le_rfl) (hFixed hLbond (by decide))
  have hB := add_literals _ _ (hFixed hYfield le_rfl) (hFixed hRbond (by decide))
  exact add_literals _ _ (add_literals _ _ (add_literals _ _ (add_literals _ _ hL' hR') hM') (scale_literals _ _ hτ hA))
    (scale_literals _ _ ⟨hτ,hβ⟩ hB)

def mediatorControlExpression (τ : BinaryRationalExpression) (u : Fin medD → BinaryRationalExpression) (r : Fin medD) :
    BinaryRationalExpression :=
  ((inputConstant (centralProductRat medD r.val)).div ((τ.pow 2).pow r.val)).mul (u r)

def mediatorPhysicalFieldExpressions (τ : BinaryRationalExpression) (u : Fin medD → BinaryRationalExpression) :
    BinaryRationalExpression × (Fin medD → BinaryRationalExpression) :=
  (BinaryRationalExpression.sumFin (fun r => (mediatorControlExpression τ u r).mul (inputConstant (mediatorBasisFieldsRat r).1)),
    fun j => BinaryRationalExpression.sumFin (fun r => (mediatorControlExpression τ u r).mul (inputConstant ((mediatorBasisFieldsRat r).2 j))))

@[simp] theorem mediatorPhysicalFieldExpressions_value (τ : BinaryRationalExpression) (u : Fin medD → BinaryRationalExpression) :
    let R := mediatorPhysicalFieldExpressions τ u
    (R.1.value,fun j => (R.2 j).value)=mediatorPhysicalFieldsRat τ.value (fun r => (u r).value) := by
  simp [mediatorPhysicalFieldExpressions,mediatorControlExpression,mediatorPhysicalFieldsRat,mediatorControlCoefficientRat]

def mediatorPhysicalFieldExpressionSize (t s : ℕ) : ℕ := 1+medD*(8+medD*(2*t+4)+s)

theorem mediatorPhysicalFieldExpressions_size (τ : BinaryRationalExpression) (u : Fin medD → BinaryRationalExpression) (t s : ℕ)
    (ht : τ.size≤t) (hs : ∀ i, (u i).size≤s) :
    let R := mediatorPhysicalFieldExpressions τ u
    R.1.size≤mediatorPhysicalFieldExpressionSize t s ∧ ∀ j, (R.2 j).size≤mediatorPhysicalFieldExpressionSize t s := by
  have h (f : Fin medD → ℚ) (r : Fin medD) : ((mediatorControlExpression τ u r).mul (inputConstant (f r))).size≤
      7+medD*(2*t+4)+s := by
    simp only [mediatorControlExpression,mul_size,div_size,inputConstant_size,pow_size]
    have h₀ : 1+2*(τ.size+1)+1≤2*t+4 := by omega
    have h₁ := Nat.mul_le_mul (Nat.le_of_lt r.isLt) h₀
    have := hs r
    omega
  have hS (f : Fin medD → ℚ) := BinaryRationalExpression.sumFin_size_le _ _ (h f)
  have hEq : 7+medD*(2*t+4)+s+1=8+medD*(2*t+4)+s := by omega
  simp only [mediatorPhysicalFieldExpressions,mediatorPhysicalFieldExpressionSize,← hEq]
  exact ⟨hS _,fun j => hS (fun r => (mediatorBasisFieldsRat r).2 j)⟩

theorem mediatorPhysicalFieldExpressions_literals : ∃ c : ℕ, ∀ {w : ℕ} (τ : BinaryRationalExpression) (u : Fin medD → BinaryRationalExpression),
    c≤w → τ.literalsBounded w → (∀ r, (u r).literalsBounded w) →
    let R := mediatorPhysicalFieldExpressions τ u
    R.1.literalsBounded w ∧ ∀ j, (R.2 j).literalsBounded w := by
  obtain ⟨a,ha⟩ := finiteRatEntryBits (fun r : Fin medD => centralProductRat medD r.val)
  obtain ⟨b,hb⟩ := finiteRatEntryBits (fun r : Fin medD => (mediatorBasisFieldsRat r).1)
  obtain ⟨c,hc⟩ := finiteRatEntryBits (fun r : Fin medD × Fin medD => (mediatorBasisFieldsRat r.1).2 r.2)
  let C := a+b+c+2
  refine ⟨C,?_⟩
  intro w τ u hw hτ hu R
  have hw' : 0<w := by dsimp only [C] at hw; omega
  have hτ₂ := pow_bounded τ 2 w hw' hτ
  have h (r : Fin medD) : (mediatorControlExpression τ u r).literalsBounded w :=
    ⟨⟨inputConstant_bound _ _ (ratFitsBits_mono (by dsimp only [C] at hw; omega) (ha r)),pow_bounded _ r.val w hw' hτ₂⟩,hu r⟩
  refine ⟨BinaryRationalExpression.sumFin_bounded _ _ hw' (fun r => ⟨h r,inputConstant_bound _ _ (ratFitsBits_mono ?_ (hb r))⟩),
    fun j => BinaryRationalExpression.sumFin_bounded _ _ hw' (fun r => ⟨h r,inputConstant_bound _ _ (ratFitsBits_mono ?_ (hc (r,j)))⟩)⟩ <;>
    dsimp only [C] at hw <;> omega

def pathMediatorReadoutExpressions {n : ℕ} (hn : 1≤n) (τ : BinaryRationalExpression) (u : Fin (n-1) → Fin medD → BinaryRationalExpression) :
    XYZCoefficientExpressions (nPath n) :=
  sumFin fun e => pathRotatedExpressionBlock hn (pathMediatorBlock e) (longitudinalExpressions (mediatorPhysicalFieldExpressions τ (u e)))

@[simp] theorem pathMediatorReadoutExpressions_value {n : ℕ} (hn : 1≤n) (τ : BinaryRationalExpression)
    (u : Fin (n-1) → Fin medD → BinaryRationalExpression) :
    (pathMediatorReadoutExpressions hn τ u).value=rationalPathMediatorReadout hn τ.value (fun e j => (u e j).value) := by
  simp [pathMediatorReadoutExpressions,rationalPathMediatorReadout]

theorem pathMediatorReadoutExpressions_size {n t s : ℕ} (hn : 1≤n) (τ : BinaryRationalExpression)
    (u : Fin (n-1) → Fin medD → BinaryRationalExpression) (ht : τ.size≤t) (hu : ∀ e j, (u e j).size≤s) :
    (pathMediatorReadoutExpressions hn τ u).sizeBounded (1+(n-1)*(rotatedLongitudinalExpressionSize medD (mediatorPhysicalFieldExpressionSize t s)+1)) := by
  apply sumFin_size
  intro e
  obtain ⟨h₁,h₂⟩ := mediatorPhysicalFieldExpressions_size τ (u e) t s ht (hu e)
  exact rotatedLongitudinalExpression_size hn (pathMediatorBlock e) _ h₁ h₂

theorem pathMediatorReadoutExpressions_literals : ∃ c : ℕ, ∀ {n w : ℕ} (hn : 1≤n) (τ : BinaryRationalExpression)
    (u : Fin (n-1) → Fin medD → BinaryRationalExpression), c≤w → τ.literalsBounded w →
    (∀ e j, (u e j).literalsBounded w) → (pathMediatorReadoutExpressions hn τ u).literalsBounded w := by
  obtain ⟨c,hC⟩ := mediatorPhysicalFieldExpressions_literals
  refine ⟨c+2,?_⟩
  intro n w hn τ u hw hτ hu
  apply sumFin_literals _ (by omega)
  intro e
  obtain ⟨h₁,h₂⟩ := hC τ (u e) (by omega) hτ (hu e)
  exact rotatedLongitudinalExpression_literals hn (pathMediatorBlock e) _ (by omega) h₁ h₂

end QMA1D

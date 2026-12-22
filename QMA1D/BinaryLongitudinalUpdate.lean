import QMA1D.BinaryCoreAxisCoordinates
import QMA1D.BinaryReferenceAssembly
import QMA1D.BinaryReferenceProgram
import QMA1D.RationalLongitudinalProgram

/-! Add the designated longitudinal fields and their scalar correction in the binary field program. -/

namespace QMA1D

open BinaryRationalExpression

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def binaryLongitudinalStrengthShift (radius center : BinaryRational) : (BinaryRational × BinaryRational) × ℕ :=
  let t := ((inputConstant responseTargetRat).div (word radius)).run
  let s := ((word t.1).mul (word center)).run
  ((t.1,s.1),t.2+s.2+1)

theorem binaryLongitudinalStrengthShift_spec (radius center : BinaryRational) (w : ℕ) (hw : 91≤w)
    (hr : radius.Canonical ∧ RatFitsBits w radius.value) (hc : center.Canonical ∧ RatFitsBits w center.value) :
    let R := binaryLongitudinalStrengthShift radius center
    let V := w+4*(w+1)
    (R.1.1.Canonical ∧ R.1.1.value=responseTargetRat/radius.value ∧ RatFitsBits V R.1.1.value) ∧
    (R.1.2.Canonical ∧ R.1.2.value=responseTargetRat/radius.value*center.value ∧ RatFitsBits (3*(V+1)) R.1.2.value) ∧
    R.2≤4*stepBudget (4*(w+1))+3*stepBudget (3*(V+1))+1 := by
  let t := ((inputConstant responseTargetRat).div (word radius)).run
  let s := ((word t.1).mul (word center)).run
  let V := w+4*(w+1)
  have hτ : RatFitsBits w responseTargetRat := ratFitsBits_mono hw
    (by unfold responseTargetRat; rw [one_div]; exact ratFitsBits_inv_total (ratFitsBits_two_pow 90))
  obtain ⟨ht,hte,htf,htc⟩ := ((inputConstant responseTargetRat).div (word radius)).run_spec w 4
    ⟨inputConstant_bound _ _ hτ,hr⟩ le_rfl
  have htF : RatFitsBits V t.1.value := ratFitsBits_mono (Nat.le_add_left ..) htf
  have htE : t.1.value=responseTargetRat/radius.value := hte.trans (by simp)
  obtain ⟨hs,hse,hsf,hsc⟩ := ((word t.1).mul (word center)).run_spec V 3
    ⟨⟨ht,htF⟩,⟨hc.1,ratFitsBits_mono (Nat.le_add_right ..) hc.2⟩⟩ le_rfl
  refine ⟨⟨ht,htE,htF⟩,⟨hs,hse.trans (by simp only [mul_value,word_value,htE]),hsf⟩,?_⟩
  exact Nat.add_le_add_right (Nat.add_le_add htc hsc) 1

def binaryLongitudinalValueExpression (u t : BinaryRational) : BinaryRationalExpression := (word t).mul (word u)

def binaryLongitudinalFieldExpression {m : ℕ} (u : Fin (m+1) → BinaryRational) (t : BinaryRational)
    (q : Fin (referenceChainLength m)) (a : PauliAxis) (base : BinaryRational) : BinaryRationalExpression :=
  (word base).add (sumFin fun i => binaryReferencePlacement (referenceLongitudinalSite i) .Z
    (binaryLongitudinalValueExpression (u i) t) q a)

def binaryLongitudinalShiftSum {m : ℕ} (u : Fin (m+1) → BinaryRational) (s base : BinaryRational) :
    BinaryRationalExpression := (word base).add (sumFin fun i => binaryLongitudinalValueExpression (u i) s)

theorem binaryLongitudinalFieldExpression_spec {m : ℕ} (u : Fin (m+1) → BinaryRational) (t : BinaryRational)
    (q : Fin (referenceChainLength m)) (a : PauliAxis) (base : BinaryRational) (w : ℕ) (hw : 0<w)
    (hu : ∀ i, (u i).Canonical ∧ RatFitsBits w (u i).value)
    (ht : t.Canonical ∧ RatFitsBits w t.value) (hb : base.Canonical ∧ RatFitsBits w base.value) :
    let E := binaryLongitudinalFieldExpression u t q a base
    let s := 3+(m+1)*4
    E.run.1.Canonical ∧ E.run.1.value=base.value+
      referenceLongitudinalCoefficientsRat (fun i => t.value*(u i).value) q a ∧
      RatFitsBits (s*(w+1)) E.run.1.value ∧ E.run.2≤s*stepBudget (s*(w+1)) := by
  intro E s
  have h₀ := inputConstant_bound 0 w (ratFitsBits_mono hw (by unfold RatFitsBits; decide : RatFitsBits 1 (0:ℚ)))
  have hL : E.literalsBounded w := ⟨hb,sumFin_bounded _ w hw (fun i => by
    unfold binaryReferencePlacement
    split
    · exact ⟨ht,hu i⟩
    · exact h₀)⟩
  have hS : E.size≤s := by
    have h := sumFin_size_le (fun i => binaryReferencePlacement (referenceLongitudinalSite i) .Z
      (binaryLongitudinalValueExpression (u i) t) q a) 3 (fun _ => by
        unfold binaryReferencePlacement
        split
        · exact le_rfl
        · decide)
    change 1+(sumFin fun i => binaryReferencePlacement (referenceLongitudinalSite i) .Z
      (binaryLongitudinalValueExpression (u i) t) q a).size+1≤s
    dsimp only [s]
    omega
  obtain ⟨hc,he,hB,hC⟩ := E.run_spec w s hL hS
  exact ⟨hc,he.trans (by simp only [E,binaryLongitudinalFieldExpression,add_value,sumFin_value,binaryReferencePlacement_value,
    binaryLongitudinalValueExpression,mul_value,word_value,rationalFieldCoefficientAt,referenceLongitudinalCoefficientsRat]),hB,hC⟩

theorem binaryLongitudinalShiftSum_spec {m : ℕ} (u : Fin (m+1) → BinaryRational) (s base : BinaryRational)
    (w : ℕ) (hw : 0<w) (hu : ∀ i, (u i).Canonical ∧ RatFitsBits w (u i).value)
    (hs : s.Canonical ∧ RatFitsBits w s.value) (hb : base.Canonical ∧ RatFitsBits w base.value) :
    let E := binaryLongitudinalShiftSum u s base
    let S := 3+(m+1)*4
    E.run.1.Canonical ∧ E.run.1.value=base.value+∑ i, s.value*(u i).value ∧
      RatFitsBits (S*(w+1)) E.run.1.value ∧ E.run.2≤S*stepBudget (S*(w+1)) := by
  intro E S
  have hL : E.literalsBounded w := ⟨hb,sumFin_bounded _ w hw (fun i => ⟨hs,hu i⟩)⟩
  have hS : E.size≤S := by
    have h := sumFin_size_le (fun i => binaryLongitudinalValueExpression (u i) s) 3 (fun _ => le_rfl)
    change 1+(sumFin fun i => binaryLongitudinalValueExpression (u i) s).size+1≤S
    dsimp only [S]
    omega
  obtain ⟨hc,he,hB,hC⟩ := E.run_spec w S hL hS
  exact ⟨hc,he.trans (by simp only [E,binaryLongitudinalShiftSum,add_value,sumFin_value,
    binaryLongitudinalValueExpression,mul_value,word_value]),hB,hC⟩

def BinaryReferenceProgram.value {m : ℕ} (P : BinaryReferenceProgram m) : ReferenceRationalProgram m :=
  ⟨fun q a => (P.drive q a).value,fun q a => (P.controls q a).value,P.shift.value⟩

def binaryReferenceProgramAddLongitudinal {m : ℕ} (p : ℕ) (P : BinaryReferenceProgram m)
    (u : Fin (m+1) → BinaryRational) : BinaryReferenceProgram m × ℕ :=
  let A := binaryCoreAxisCoordinates p
  let T := binaryLongitudinalStrengthShift A.1.radius A.1.center
  let C := eagerFiniteMatrix (Matrix.of fun q b =>
    let a := responseAxisEquiv.symm b
    (binaryLongitudinalFieldExpression u T.1.1 q a (P.controls q a)).run)
  let S := (binaryLongitudinalShiftSum u T.1.2 P.shift).run
  (⟨P.drive,fun q a => (C q (responseAxisEquiv a)).1,S.1⟩,A.2+T.2+(∑ q, ∑ b, ((C q b).2+1))+S.2+1)

def binaryLongitudinalUpdateOperandWidth (c d p w : ℕ) : ℕ :=
  let W := binaryCoreAxisCoordinateWidth c d p+91
  let V := W+4*(W+1)
  w+V+3*(V+1)

def binaryLongitudinalUpdateWidth (c d p m w : ℕ) : ℕ :=
  (3+(m+1)*4)*(binaryLongitudinalUpdateOperandWidth c d p w+1)

def binaryLongitudinalUpdateBudget (a b c d e p m w : ℕ) : ℕ :=
  let W := binaryCoreAxisCoordinateWidth c d p+91
  let V := W+4*(W+1)
  let s := 3+(m+1)*4
  let t := s*stepBudget (binaryLongitudinalUpdateWidth c d p m w)
  binaryCoreAxisCoordinateBudget a b c d e p+4*stepBudget (4*(W+1))+3*stepBudget (3*(V+1))+1+
    referenceChainLength m*(3*(t+1))+t+1

attribute [local irreducible] binaryCoreAxisCoordinates binaryLongitudinalStrengthShift
  binaryLongitudinalFieldExpression binaryLongitudinalShiftSum

theorem binaryReferenceProgramAddLongitudinal_spec : ∃ a b c d e : ℕ,
    ∀ {m : ℕ} (p w : ℕ) (P : BinaryReferenceProgram m) (u : Fin (m+1) → BinaryRational),
    (∀ i, (u i).Canonical ∧ RatFitsBits w (u i).value) →
    (∀ q a, (P.controls q a).Canonical ∧ RatFitsBits w (P.controls q a).value) →
    (P.shift.Canonical ∧ RatFitsBits w P.shift.value) →
    let R := binaryReferenceProgramAddLongitudinal p P u
    let V := binaryLongitudinalUpdateWidth c d p m w
    R.1.value=referenceRationalProgram_addLongitudinal p P.value (fun i => (u i).value) ∧
    R.1.drive=P.drive ∧
    (∀ q a, (R.1.controls q a).Canonical ∧ RatFitsBits V (R.1.controls q a).value) ∧
    (R.1.shift.Canonical ∧ RatFitsBits V R.1.shift.value) ∧
    R.2≤binaryLongitudinalUpdateBudget a b c d e p m w := by
  obtain ⟨a,b,c,d,e,hAxis⟩ := binaryCoreAxisCoordinates_spec
  refine ⟨a,b,c,d,e,?_⟩
  intro m p w P u hu hP hS Out V
  let A := binaryCoreAxisCoordinates p
  let T := binaryLongitudinalStrengthShift A.1.radius A.1.center
  let F (q : Fin (referenceChainLength m)) (b : Fin 3) :=
    let a := responseAxisEquiv.symm b
    (binaryLongitudinalFieldExpression u T.1.1 q a (P.controls q a)).run
  let S := (binaryLongitudinalShiftSum u T.1.2 P.shift).run
  let W := binaryCoreAxisCoordinateWidth c d p+91
  let U := W+4*(W+1)
  let Z := binaryLongitudinalUpdateOperandWidth c d p w
  obtain ⟨_,_,_,hμ,hr,hAC⟩ := hAxis p
  have hW : 91≤W := Nat.le_add_left ..
  obtain ⟨ht,hs,hTC⟩ := binaryLongitudinalStrengthShift_spec A.1.radius A.1.center W hW
    ⟨hr.1,ratFitsBits_mono (Nat.le_add_right ..) hr.2.2⟩ ⟨hμ.1,ratFitsBits_mono (Nat.le_add_right ..) hμ.2.2⟩
  have hte : T.1.1.value=referenceLongitudinalStrengthRat p := ht.2.1.trans
    (by rw [show A.1.radius.value=_ from hr.2.1]; rfl)
  have hse : T.1.2.value=referenceLongitudinalShiftRat p := hs.2.1.trans
    (by rw [show A.1.radius.value=_ from hr.2.1,show A.1.center.value=_ from hμ.2.1]; rfl)
  have hZ : 0<Z := by dsimp only [Z,binaryLongitudinalUpdateOperandWidth]; omega
  have hwZ : w≤Z := by dsimp only [Z,binaryLongitudinalUpdateOperandWidth]; omega
  have htZ : U≤Z := by dsimp only [U,Z,W,binaryLongitudinalUpdateOperandWidth]; omega
  have hsZ : 3*(U+1)≤Z := by dsimp only [U,Z,W,binaryLongitudinalUpdateOperandWidth]; omega
  have lift {x : BinaryRational} (hx : x.Canonical ∧ RatFitsBits w x.value) :
      x.Canonical ∧ RatFitsBits Z x.value := ⟨hx.1,ratFitsBits_mono hwZ hx.2⟩
  have hf (q : Fin (referenceChainLength m)) (b : Fin 3) :=
    binaryLongitudinalFieldExpression_spec u T.1.1 q (responseAxisEquiv.symm b) (P.controls q (responseAxisEquiv.symm b))
      Z hZ (fun i => lift (hu i)) ⟨ht.1,ratFitsBits_mono htZ ht.2.2⟩ (lift (hP ..))
  obtain ⟨hSc,hSe,hSF,hSC⟩ := binaryLongitudinalShiftSum_spec u T.1.2 P.shift Z hZ
    (fun i => lift (hu i)) ⟨hs.1,ratFitsBits_mono hsZ hs.2.2⟩ (lift hS)
  simp only [Out,binaryReferenceProgramAddLongitudinal,eagerFiniteMatrix_apply,Matrix.of_apply]
  refine ⟨?_,True.intro,fun q a => ⟨(hf q (responseAxisEquiv a)).1,(hf q (responseAxisEquiv a)).2.2.1⟩,⟨hSc,hSF⟩,?_⟩
  · have hField (q a) : (F q (responseAxisEquiv a)).1.value=(P.controls q a).value+
        referenceLongitudinalCoefficientsRat (fun i => referenceLongitudinalStrengthRat p*(u i).value) q a := by
      simpa only [F,Equiv.symm_apply_apply,hte] using (hf q (responseAxisEquiv a)).2.1
    have hShift : S.1.value=P.shift.value+∑ i, referenceLongitudinalShiftRat p*(u i).value := by
      simpa only [hse] using hSe
    change (⟨fun q a => (P.drive q a).value,fun q a => (F q (responseAxisEquiv a)).1.value,S.1.value⟩ :
      ReferenceRationalProgram m)=_
    simp only [hField,hShift,referenceRationalProgram_addLongitudinal,BinaryReferenceProgram.value]
    rfl
  · let t := (3+(m+1)*4)*stepBudget V
    have hRow (q : Fin (referenceChainLength m)) : (∑ b : Fin 3, ((F q b).2+1))≤3*(t+1) := by
      calc
        _ ≤ ∑ _ : Fin 3, (t+1) := Finset.sum_le_sum (fun b _ => Nat.add_le_add_right (hf q b).2.2.2 1)
        _ = _ := by simp
    have hAll : (∑ q, ∑ b : Fin 3, ((F q b).2+1))≤referenceChainLength m*(3*(t+1)) := by
      calc
        _ ≤ ∑ _ : Fin (referenceChainLength m), (3*(t+1)) := Finset.sum_le_sum (fun q _ => hRow q)
        _ = _ := by simp
    have hA' : A.2≤binaryCoreAxisCoordinateBudget a b c d e p := hAC
    have hT' : T.2≤4*stepBudget (4*(W+1))+3*stepBudget (3*(U+1))+1 := hTC
    have hS' : S.2≤t := hSC
    change A.2+T.2+(∑ q, ∑ b : Fin 3, ((F q b).2+1))+S.2+1≤_
    change _≤binaryCoreAxisCoordinateBudget a b c d e p+4*stepBudget (4*(W+1))+
      3*stepBudget (3*(U+1))+1+referenceChainLength m*(3*(t+1))+t+1
    omega

end QMA1D

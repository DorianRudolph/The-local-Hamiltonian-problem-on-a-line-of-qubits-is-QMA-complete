import QMA1D.BinaryExpressionSums
import QMA1D.RationalFieldProgram
import QMA1D.BinaryGaussianRatEntries

/-! Assemble the reference drive, controls, and scalar from the local binary values. -/

namespace QMA1D

open BinaryRationalExpression

set_option maxHeartbeats 1000000

def binaryReferencePlacement {m : ℕ} (q : Fin (referenceChainLength m)) (a : PauliAxis)
    (e : BinaryRationalExpression) (j : Fin (referenceChainLength m)) (b : PauliAxis) :
    BinaryRationalExpression :=
  if j=q ∧ b=a then e else inputConstant 0

theorem binaryReferencePlacement_value {m : ℕ} (q j : Fin (referenceChainLength m))
    (a b : PauliAxis) (e : BinaryRationalExpression) :
    (binaryReferencePlacement q a e j b).value=rationalFieldCoefficientAt q a e.value j b := by
  by_cases h : j=q ∧ b=a <;> simp [binaryReferencePlacement,rationalFieldCoefficientAt,h]

private theorem binaryReferencePlacement_size {m : ℕ} (q j : Fin (referenceChainLength m))
    (a b : PauliAxis) (e : BinaryRationalExpression) (s : ℕ) (hs : 1≤s) (he : e.size≤s) :
    (binaryReferencePlacement q a e j b).size≤s := by
  unfold binaryReferencePlacement
  split
  · exact he
  · exact hs

private theorem binaryReferencePlacement_bounded {m : ℕ} (q j : Fin (referenceChainLength m))
    (a b : PauliAxis) (e : BinaryRationalExpression) (w : ℕ) (hw : 0<w) (he : e.literalsBounded w) :
    (binaryReferencePlacement q a e j b).literalsBounded w := by
  unfold binaryReferencePlacement
  split
  · exact he
  · exact inputConstant_bound 0 w (ratFitsBits_mono hw (by unfold RatFitsBits; decide : RatFitsBits 1 (0:ℚ)))

def binaryReferenceDriveExpression {m : ℕ} (x : Fin m → Fin 6 → BinaryGaussianRat)
    (i : Fin (referenceChainLength m)) (a : PauliAxis) : BinaryRationalExpression :=
  sumFin fun e => sumFin fun j =>
    let q := referencePhysicalPosition (.inr e) (responseActiveSite j)
    (binaryReferencePlacement q (responseRealAxis j) (word (x e j).re) i a).add
      (binaryReferencePlacement q (responseImagAxis j)
        ((word (x e j).im).mul (inputConstant (responseImagSignRat j))) i a)

theorem binaryReferenceDriveExpression_spec {m : ℕ} (x : Fin m → Fin 6 → BinaryGaussianRat)
    (i : Fin (referenceChainLength m)) (a : PauliAxis) (w : ℕ) (hw : 0<w)
    (hx : ∀ e j, (x e j).fits w) :
    let R := (binaryReferenceDriveExpression x i a).run
    let s := 1+m*38
    R.1.Canonical ∧ R.1.value=referenceMediatorDriveRat (fun e j => (x e j).value) i a ∧
      RatFitsBits (s*(w+1)) R.1.value ∧ R.2≤s*stepBudget (s*(w+1)) := by
  intro R s
  let E := binaryReferenceDriveExpression x i a
  have hL : E.literalsBounded w := by
    apply sumFin_bounded _ w hw
    intro e
    apply sumFin_bounded _ w hw
    intro j
    have hSign : RatFitsBits w (responseImagSignRat j) := by
      unfold responseImagSignRat
      split
      · exact ratFitsBits_mono hw (by unfold RatFitsBits; decide : RatFitsBits 1 (-1:ℚ))
      · exact ratFitsBits_mono hw (by unfold RatFitsBits; decide : RatFitsBits 1 (1:ℚ))
    exact ⟨binaryReferencePlacement_bounded _ _ _ _ _ w hw (hx e j).1,
      binaryReferencePlacement_bounded _ _ _ _ _ w hw ⟨(hx e j).2,inputConstant_bound _ w hSign⟩⟩
  have hS : E.size≤s := by
    dsimp only [E,s,binaryReferenceDriveExpression]
    apply sumFin_size_le _ 37
    intro e
    apply sumFin_size_le _ 5
    intro j
    exact Nat.succ_le_succ (Nat.add_le_add (binaryReferencePlacement_size _ _ _ _ _ 1 le_rfl le_rfl)
      (binaryReferencePlacement_size _ _ _ _ _ 3 (by decide) le_rfl))
  obtain ⟨hc,he,hB,hC⟩ := E.run_spec w s hL hS
  refine ⟨hc,he.trans ?_,hB,hC⟩
  simp only [E,binaryReferenceDriveExpression,sumFin_value,add_value,binaryReferencePlacement_value,mul_value,
    word_value,inputConstant_value,referenceMediatorDriveRat,BinaryGaussianRat.value,Finset.sum_apply,Pi.add_apply]

def binaryReferenceCoreExpression {m : ℕ} (i : Fin (m+1)) (f : PauliAxis → BinaryRational)
    (q : Fin (referenceChainLength m)) (a : PauliAxis) : BinaryRationalExpression :=
  sumFin fun k : Fin 3 =>
    let b := responseAxisEquiv.symm k
    binaryReferencePlacement (referencePhysicalPosition (.inl i) (if coreControlRight b then 2 else 0))
      b (word (f b)) q a

theorem binaryReferenceCoreExpression_value {m : ℕ} (i : Fin (m+1)) (f : PauliAxis → BinaryRational)
    (q : Fin (referenceChainLength m)) (a : PauliAxis) :
    (binaryReferenceCoreExpression i f q a).value=referenceCoreControlRat i (fun b => (f b).value) q a := by
  simp only [binaryReferenceCoreExpression,sumFin_value,binaryReferencePlacement_value,word_value,
    referenceCoreControlRat,Finset.sum_apply]
  exact Fintype.sum_equiv responseAxisEquiv.symm _ _ (fun k => by simp)

private theorem binaryReferenceCoreExpression_size {m : ℕ} (i : Fin (m+1)) (f : PauliAxis → BinaryRational)
    (q : Fin (referenceChainLength m)) (a : PauliAxis) : (binaryReferenceCoreExpression i f q a).size≤7 :=
  sumFin_size_le _ 1 (fun _ => binaryReferencePlacement_size _ _ _ _ _ 1 le_rfl le_rfl)

private theorem binaryReferenceCoreExpression_bounded {m : ℕ} (i : Fin (m+1)) (f : PauliAxis → BinaryRational)
    (q : Fin (referenceChainLength m)) (a : PauliAxis) (w : ℕ) (hw : 0<w)
    (hf : ∀ b, (f b).Canonical ∧ RatFitsBits w (f b).value) :
    (binaryReferenceCoreExpression i f q a).literalsBounded w :=
  sumFin_bounded _ w hw (fun k => binaryReferencePlacement_bounded _ _ _ _ _ w hw (hf (responseAxisEquiv.symm k)))

def binaryReferenceControlsExpression {m : ℕ} (f : Fin (m+1) → PauliAxis → BinaryRational)
    (l r : Fin m → PauliAxis → BinaryRational) (q : Fin (referenceChainLength m)) (a : PauliAxis) :
    BinaryRationalExpression :=
  (sumFin fun i => binaryReferenceCoreExpression i (f i) q a).add
    (sumFin fun e => (binaryReferenceCoreExpression e.castSucc (l e) q a).add
      (binaryReferenceCoreExpression e.succ (r e) q a))

theorem binaryReferenceControlsExpression_spec {m : ℕ} (f : Fin (m+1) → PauliAxis → BinaryRational)
    (l r : Fin m → PauliAxis → BinaryRational) (q : Fin (referenceChainLength m)) (a : PauliAxis)
    (w : ℕ) (hw : 0<w)
    (hf : ∀ i b, (f i b).Canonical ∧ RatFitsBits w (f i b).value)
    (hl : ∀ e b, (l e b).Canonical ∧ RatFitsBits w (l e b).value)
    (hr : ∀ e b, (r e b).Canonical ∧ RatFitsBits w (r e b).value) :
    let R := (binaryReferenceControlsExpression f l r q a).run
    let s := 11+24*m
    R.1.Canonical ∧ R.1.value=referenceCoreControlsRat (fun i b => (f i b).value)
      (fun e b => (l e b).value) (fun e b => (r e b).value) q a ∧
      RatFitsBits (s*(w+1)) R.1.value ∧ R.2≤s*stepBudget (s*(w+1)) := by
  intro R s
  let E := binaryReferenceControlsExpression f l r q a
  have hL : E.literalsBounded w :=
    ⟨sumFin_bounded _ w hw (fun i => binaryReferenceCoreExpression_bounded _ _ _ _ w hw (hf i)),
      sumFin_bounded _ w hw (fun e => ⟨binaryReferenceCoreExpression_bounded _ _ _ _ w hw (hl e),
        binaryReferenceCoreExpression_bounded _ _ _ _ w hw (hr e)⟩)⟩
  have hS₀ := sumFin_size_le (fun i => binaryReferenceCoreExpression i (f i) q a) 7
    (fun _ => binaryReferenceCoreExpression_size _ _ _ _)
  have hS₁ := sumFin_size_le (fun e => (binaryReferenceCoreExpression e.castSucc (l e) q a).add
    (binaryReferenceCoreExpression e.succ (r e) q a)) 15
    (fun _ => Nat.succ_le_succ (Nat.add_le_add (binaryReferenceCoreExpression_size _ _ _ _)
      (binaryReferenceCoreExpression_size _ _ _ _)))
  have hS : E.size≤s := by
    change (sumFin fun i => binaryReferenceCoreExpression i (f i) q a).size+
      (sumFin fun e => (binaryReferenceCoreExpression e.castSucc (l e) q a).add
        (binaryReferenceCoreExpression e.succ (r e) q a)).size+1≤s
    dsimp only [s]
    omega
  obtain ⟨hc,he,hB,hC⟩ := E.run_spec w s hL hS
  refine ⟨hc,he.trans ?_,hB,hC⟩
  simp only [E,binaryReferenceControlsExpression,sumFin_value,add_value,binaryReferenceCoreExpression_value,
    referenceCoreControlsRat,Finset.sum_apply,Pi.add_apply]

def binaryReferenceLocalShiftSum {m : ℕ} (s : Fin (m+1) → BinaryRational) (t : Fin m → BinaryRational) :
    BinaryRationalExpression :=
  (sumFin fun i => word (s i)).add (sumFin fun e => word (t e))

theorem binaryReferenceLocalShiftSum_spec {m : ℕ} (s : Fin (m+1) → BinaryRational)
    (t : Fin m → BinaryRational) (w : ℕ) (hw : 0<w)
    (hs : ∀ i, (s i).Canonical ∧ RatFitsBits w (s i).value)
    (ht : ∀ e, (t e).Canonical ∧ RatFitsBits w (t e).value) :
    let R := (binaryReferenceLocalShiftSum s t).run
    let z := 5+4*m
    R.1.Canonical ∧ R.1.value=(∑ i, (s i).value)+(∑ e, (t e).value) ∧
      RatFitsBits (z*(w+1)) R.1.value ∧ R.2≤z*stepBudget (z*(w+1)) := by
  intro R z
  let E := binaryReferenceLocalShiftSum s t
  have hL : E.literalsBounded w := ⟨sumFin_bounded _ w hw hs,sumFin_bounded _ w hw ht⟩
  have hS₀ := sumFin_size_le (fun i => word (s i)) 1 (fun _ => le_rfl)
  have hS₁ := sumFin_size_le (fun e => word (t e)) 1 (fun _ => le_rfl)
  have hS : E.size≤z := by
    change (sumFin fun i => word (s i)).size+(sumFin fun e => word (t e)).size+1≤z
    dsimp only [z]
    omega
  obtain ⟨hc,he,hB,hC⟩ := E.run_spec w z hL hS
  exact ⟨hc,he.trans (by simp only [E,binaryReferenceLocalShiftSum,add_value,sumFin_value,word_value]),hB,hC⟩

end QMA1D

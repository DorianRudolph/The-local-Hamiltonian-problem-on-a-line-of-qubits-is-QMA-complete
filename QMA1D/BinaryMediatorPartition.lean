import QMA1D.BinaryMediatorReadout
import QMA1D.MediatorRationalTables

/-! Charged evaluation of the mediator partition function on its rational address. -/

namespace QMA1D

open BinaryRationalExpression

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def binaryCentralPartitionExpression (D : ℕ) (x : BinaryRational) : BinaryRationalExpression :=
  sumFin fun r : Fin (D+1) => ((word x).pow r.val).div (inputConstant (centralProductRat D r.val))

theorem binaryCentralPartitionExpression_value (D : ℕ) (x : BinaryRational) :
    (binaryCentralPartitionExpression D x).value=centralPartitionRat D x.value := by
  simp [binaryCentralPartitionExpression,centralPartitionRat]

def binaryCentralPartitionSize (D : ℕ) : ℕ := 1+(D+1)*(5+2*D)

theorem binaryCentralPartitionExpression_size (D : ℕ) (x : BinaryRational) :
    (binaryCentralPartitionExpression D x).size≤binaryCentralPartitionSize D := by
  unfold binaryCentralPartitionExpression binaryCentralPartitionSize
  rw [show 5+2*D=4+2*D+1 by omega]
  apply sumFin_size_le _ (4+2*D)
  intro r
  change ((word x).pow r.val).size+2+1≤4+2*D
  rw [pow_size]
  simp only [size]
  have := r.isLt
  omega

theorem binaryCentralPartitionExpression_spec (D w : ℕ) (x : BinaryRational)
    (hx : x.Canonical ∧ RatFitsBits w x.value) (hD : ∀ r : Fin (D+1), RatFitsBits w (centralProductRat D r.val)) :
    let R := (binaryCentralPartitionExpression D x).run
    R.1.Canonical ∧ R.1.value=centralPartitionRat D x.value ∧
      RatFitsBits (binaryCentralPartitionSize D*(w+1)) R.1.value ∧
      R.2≤binaryCentralPartitionSize D*stepBudget (binaryCentralPartitionSize D*(w+1)) := by
  intro R
  let e := binaryCentralPartitionExpression D x
  have hw : 0<w := ratFitsBits_pos hx.2
  have hL : e.literalsBounded w := sumFin_bounded _ w hw
    (fun r => ⟨pow_bounded _ r.val w hw hx,inputConstant_bound _ w (hD r)⟩)
  obtain ⟨hc,he⟩ := e.run_exact w hL
  have hS := binaryCentralPartitionExpression_size D x
  have hSize : e.size≤binaryCentralPartitionSize D := hS
  have hW := Nat.mul_le_mul_right (w+1) hSize
  have hCost := (e.run_cost w (binaryCentralPartitionSize D*(w+1)) hL hW).trans (Nat.mul_le_mul_right _ hSize)
  exact ⟨hc,he.trans (binaryCentralPartitionExpression_value D x),he.symm ▸ ratFitsBits_mono hW (e.value_bits w hL),hCost⟩

def binaryMediatorPartition (D : ℕ) (h a : BinaryRational) : BinaryRational × ℕ :=
  let x := h.multiply a
  let r := (binaryCentralPartitionExpression D x.1).run
  (r.1,x.2+r.2+1)

def binaryMediatorPartitionWidth (D w : ℕ) : ℕ := binaryCentralPartitionSize D*(2*w+1)

def binaryMediatorPartitionBudget (D w : ℕ) : ℕ :=
  rationalInstructionBudget 0 w+binaryCentralPartitionSize D*stepBudget (binaryMediatorPartitionWidth D w)+1

theorem binaryMediatorPartition_spec (D w : ℕ) (h a : BinaryRational)
    (hh : h.Canonical ∧ RatFitsBits w h.value) (ha : a.Canonical ∧ RatFitsBits w a.value)
    (hD : ∀ r : Fin (D+1), RatFitsBits w (centralProductRat D r.val)) :
    let R := binaryMediatorPartition D h a
    R.1.Canonical ∧ R.1.value=centralPartitionRat D (h.value*a.value) ∧ RatFitsBits (binaryMediatorPartitionWidth D w) R.1.value ∧
      R.2≤binaryMediatorPartitionBudget D w := by
  intro R
  let x := h.multiply a
  have hx : x.1.Canonical := BinaryRational.multiply_canonical hh.1 ha.1
  have he : x.1.value=h.value*a.value := h.multiply_exact a hh.1.2.2.1 ha.1.2.2.1
  have hf : RatFitsBits (2*w) x.1.value := by rw [he,two_mul]; exact ratFitsBits_mul hh.2 ha.2
  obtain ⟨hc,he',hB,hC⟩ := binaryCentralPartitionExpression_spec D (2*w) x.1 ⟨hx,hf⟩
    (fun r => ratFitsBits_mono (by omega) (hD r))
  have hX := BinaryRationalFoldOp.applyBinary_cost .product w (BinaryRational.fits_of_canonical hh.1 hh.2)
    (BinaryRational.fits_of_canonical ha.1 ha.2)
  refine ⟨hc,he'.trans (congrArg (centralPartitionRat D) he),hB,?_⟩
  change x.2≤_ at hX
  change x.2+(binaryCentralPartitionExpression D x.1).run.2+1≤_
  exact Nat.add_le_add_right (Nat.add_le_add hX hC) 1

def binaryMediatorReadoutTable {D : ℕ} (a c g : Fin D → BinaryRational) (h : BinaryRational) :
    (Fin D → BinaryRational) × ℕ :=
  let z := eagerFiniteVector (fun i => binaryMediatorPartition D h (a i))
  let R := eagerFiniteVector (fun i => binaryReadoutCorrection a c (fun j => (z j).1) g h i)
  ((fun i => (R i).1),(∑ i, (z i).2)+(∑ i, (R i).2)+1)

def binaryMediatorReadoutTableBudget (D w : ℕ) : ℕ :=
  D*binaryMediatorPartitionBudget D w+D*binaryReadoutCorrectionBudget D (w+binaryMediatorPartitionWidth D w)+1

theorem binaryMediatorReadoutTable_spec {D : ℕ} (a c g : Fin D → BinaryRational) (h : BinaryRational) (w : ℕ)
    (ha : ∀ i, (a i).Canonical ∧ RatFitsBits w (a i).value) (hc : ∀ i, (c i).Canonical ∧ RatFitsBits w (c i).value)
    (hg : ∀ i, (g i).Canonical ∧ RatFitsBits w (g i).value) (hh : h.Canonical ∧ RatFitsBits w h.value)
    (hD : ∀ r : Fin (D+1), RatFitsBits w (centralProductRat D r.val)) :
    let R := binaryMediatorReadoutTable a c g h
    (∀ i, (R.1 i).Canonical ∧ (R.1 i).value=rationalReadoutCorrection (fun j => (a j).value) (fun j => (c j).value)
      (fun j => centralPartitionRat D (h.value*(a j).value)) (fun j => (g j).value) h.value i) ∧
      R.2≤binaryMediatorReadoutTableBudget D w := by
  intro Out
  let z := eagerFiniteVector (fun i => binaryMediatorPartition D h (a i))
  let R := eagerFiniteVector (fun i => binaryReadoutCorrection a c (fun j => (z j).1) g h i)
  let W := w+binaryMediatorPartitionWidth D w
  have hz (i : Fin D) : (z i).1.Canonical ∧ (z i).1.value=centralPartitionRat D (h.value*(a i).value) ∧
      RatFitsBits (binaryMediatorPartitionWidth D w) (z i).1.value ∧ (z i).2≤binaryMediatorPartitionBudget D w := by
    simpa only [z,eagerFiniteVector_eq] using binaryMediatorPartition_spec D w h (a i) hh (ha i) hD
  have hWidth {q : BinaryRational} (hq : q.Canonical ∧ RatFitsBits w q.value) : q.Canonical ∧ RatFitsBits W q.value :=
    ⟨hq.1,ratFitsBits_mono (Nat.le_add_right ..) hq.2⟩
  have hR (i : Fin D) := binaryReadoutCorrection_exact a c (fun j => (z j).1) g h i
    (fun j => (ha j).1) (fun j => (hc j).1) (fun j => (hz j).1) (fun j => (hg j).1) hh.1
  have he : (fun j => (z j).1.value)=(fun j => centralPartitionRat D (h.value*(a j).value)) := funext fun j => (hz j).2.1
  refine ⟨fun i => ?_,?_⟩
  · simp only [Out,binaryMediatorReadoutTable,eagerFiniteVector_eq]
    have hExact := hR i
    dsimp only [z] at hExact he
    simp only [eagerFiniteVector_eq] at hExact he
    rwa [he] at hExact
  · have hZCost : (∑ i : Fin D, (z i).2)≤D*binaryMediatorPartitionBudget D w := by
      calc
        _ ≤ ∑ _ : Fin D, binaryMediatorPartitionBudget D w := Finset.sum_le_sum (fun i _ => (hz i).2.2.2)
        _ = _ := by simp
    have hRCost : (∑ i : Fin D, (R i).2)≤D*binaryReadoutCorrectionBudget D W := by
      calc
        _ ≤ ∑ _ : Fin D, binaryReadoutCorrectionBudget D W := Finset.sum_le_sum (fun i _ => by
          simp only [R,eagerFiniteVector_eq]
          exact binaryReadoutCorrection_cost a c (fun j => (z j).1) g h i W
            (fun j => hWidth (ha j)) (fun j => hWidth (hc j))
            (fun j => ⟨(hz j).1,ratFitsBits_mono (Nat.le_add_left ..) (hz j).2.2.1⟩)
            (fun j => hWidth (hg j)) (hWidth hh))
        _ = _ := by simp
    change (∑ i : Fin D, (z i).2)+(∑ i : Fin D, (R i).2)+1≤_
    unfold binaryMediatorReadoutTableBudget
    exact Nat.add_le_add_right (Nat.add_le_add hZCost hRCost) 1

def binaryMediatorTable (β : ℚ) (τ : BinaryRational) (g : Fin medD → BinaryRational) :
    (Fin medD → BinaryRational) × ℕ :=
  let a := eagerFiniteVector (fun j => binaryEncodeRational (mediatorAddressRat β j))
  let c := eagerFiniteVector (fun j => binaryEncodeRational (mediatorReadoutCorrectionRat j))
  let h := τ.multiply τ
  let R := binaryMediatorReadoutTable a c g h.1
  (R.1,h.2+R.2+2*medD+1)

def binaryMediatorTableBudget (a c d w : ℕ) : ℕ :=
  rationalInstructionBudget 0 w+binaryMediatorReadoutTableBudget medD (a+c+d+2*w)+2*medD+1

attribute [local irreducible] binaryMediatorReadoutTable mediatorTableRat

theorem binaryMediatorTable_spec (β : ℚ) : ∃ a c d : ℕ, ∀ (τ : BinaryRational) (g : Fin medD → BinaryRational) (w : ℕ),
    τ.Canonical → RatFitsBits w τ.value → (∀ j, (g j).Canonical ∧ RatFitsBits w (g j).value) →
    let R := binaryMediatorTable β τ g
    (∀ i, (R.1 i).Canonical ∧ (R.1 i).value=mediatorTableRat β τ.value (fun j => (g j).value) i) ∧
      R.2≤binaryMediatorTableBudget a c d w := by
  obtain ⟨a,ha⟩ := finiteRatEntryBits (mediatorAddressRat β)
  obtain ⟨c,hc⟩ := finiteRatEntryBits mediatorReadoutCorrectionRat
  obtain ⟨d,hd⟩ := finiteRatEntryBits (fun j : Fin (medD+1) => centralProductRat medD j.val)
  refine ⟨a,c,d,?_⟩
  intro τ g w hτ hw hg Out
  let A := eagerFiniteVector (fun j => binaryEncodeRational (mediatorAddressRat β j))
  let C := eagerFiniteVector (fun j => binaryEncodeRational (mediatorReadoutCorrectionRat j))
  let h := τ.multiply τ
  let R := binaryMediatorReadoutTable A C g h.1
  let W := a+c+d+2*w
  have hAV : (fun j => (A j).value)=mediatorAddressRat β := funext (fun j => by simp [A])
  have hCV : (fun j => (C j).value)=mediatorReadoutCorrectionRat := funext (fun j => by simp [C])
  have hAf (j : Fin medD) : (A j).Canonical ∧ RatFitsBits W (A j).value := by
    simp only [A,eagerFiniteVector_eq,binaryEncodeRational_exact]
    exact ⟨binaryEncodeRational_canonical _,ratFitsBits_mono (by dsimp only [W]; omega) (ha j)⟩
  have hCf (j : Fin medD) : (C j).Canonical ∧ RatFitsBits W (C j).value := by
    simp only [C,eagerFiniteVector_eq,binaryEncodeRational_exact]
    exact ⟨binaryEncodeRational_canonical _,ratFitsBits_mono (by dsimp only [W]; omega) (hc j)⟩
  have hV : h.1.value=τ.value^2 := by rw [pow_two]; exact τ.multiply_exact τ hτ.2.2.1 hτ.2.2.1
  have hFit : h.1.Canonical ∧ RatFitsBits W h.1.value := by
    refine ⟨BinaryRational.multiply_canonical hτ hτ,?_⟩
    rw [hV,pow_two]
    exact ratFitsBits_mono (by dsimp only [W]; omega) (ratFitsBits_mul hw hw)
  obtain ⟨hR,hRC⟩ := binaryMediatorReadoutTable_spec A C g h.1 W hAf hCf
    (fun j => ⟨(hg j).1,ratFitsBits_mono (by dsimp only [W]; omega) (hg j).2⟩) hFit
    (fun j => ratFitsBits_mono (by dsimp only [W]; omega) (hd j))
  have hMult := BinaryRationalFoldOp.applyBinary_cost .product w (BinaryRational.fits_of_canonical hτ hw)
    (BinaryRational.fits_of_canonical hτ hw)
  simp only [Out,binaryMediatorTable]
  refine ⟨fun i => ?_,?_⟩
  · have he := (hR i).2
    have hZ (j : Fin medD) : (A j).value=mediatorAddressRat β j := congrFun hAV j
    refine ⟨(hR i).1,?_⟩
    simpa only [mediatorTableRat,hAV,hCV,hV,hZ] using he
  · change h.2≤_ at hMult
    change R.2≤binaryMediatorReadoutTableBudget medD W at hRC
    change h.2+R.2+2*medD+1≤rationalInstructionBudget 0 w+binaryMediatorReadoutTableBudget medD W+2*medD+1
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hMult hRC) _) _

end QMA1D

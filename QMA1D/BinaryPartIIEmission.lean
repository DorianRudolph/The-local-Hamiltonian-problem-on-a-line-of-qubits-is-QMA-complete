import QMA1D.BinaryNearestDyadic
import QMA1D.BinaryRationalFold
import QMA1D.RationalPartIIIntermediateBits

/-! Charged emission of the final rounded fixed-exchange fields from computed program values. -/

namespace QMA1D

set_option maxHeartbeats 1500000

def binaryReferenceOutputField (p : ℕ) (unit ε drive control : BinaryRational) (gauge : Bool) :
    BinaryRational × ℕ :=
  let e2 := ε.multiply ε
  let d := ε.multiply drive
  let c := e2.1.multiply control
  let f := unit.add d.1
  let g := f.1.add c.1
  let r := binaryNearestDyadic p (if gauge then g.1.negate else g.1)
  (r.1,e2.2+d.2+c.2+f.2+g.2+r.2+4)

theorem binaryReferenceOutputField_exact (p : ℕ) (unit ε drive control : BinaryRational) (gauge : Bool)
    (hU : unit.Canonical) (hE : ε.Canonical) (hD : drive.Canonical) (hC : control.Canonical) :
    let R := binaryReferenceOutputField p unit ε drive control gauge
    R.1.Canonical ∧ R.1.value=roundNearestDyadicRat p
      ((if gauge then -1 else 1)*(unit.value+ε.value*drive.value+ε.value^2*control.value)) := by
  let e2 := ε.multiply ε
  let d := ε.multiply drive
  let c := e2.1.multiply control
  let f := unit.add d.1
  let g := f.1.add c.1
  have he2 := BinaryRational.multiply_canonical hE hE
  have hd := BinaryRational.multiply_canonical hE hD
  have hc := BinaryRational.multiply_canonical he2 hC
  have hf := BinaryRational.add_canonical hU hd
  have hg := BinaryRational.add_canonical hf hc
  have he : g.1.value=unit.value+ε.value*drive.value+ε.value^2*control.value := by
    simp only [g,f,c,d,e2,BinaryRational.add_exact _ _ hf.2.2.1 hc.2.2.1,
      BinaryRational.add_exact _ _ hU.2.2.1 hd.2.2.1,BinaryRational.multiply_exact _ _ he2.2.2.1 hC.2.2.1,
      BinaryRational.multiply_exact _ _ hE.2.2.1 hD.2.2.1,BinaryRational.multiply_exact _ _ hE.2.2.1 hE.2.2.1,pow_two]
  cases gauge <;> simp only [binaryReferenceOutputField,ite_true,Bool.false_eq_true,ite_false,
    one_mul,neg_one_mul]
  · exact ⟨(binaryNearestDyadic_exact p g.1 hg).1,
      (binaryNearestDyadic_exact p g.1 hg).2.trans (congrArg (roundNearestDyadicRat p) he)⟩
  · have h := binaryNearestDyadic_exact p g.1.negate (BinaryRational.negate_canonical hg)
    exact ⟨h.1,h.2.trans (congrArg (roundNearestDyadicRat p) (g.1.negate_exact.trans (congrArg Neg.neg he)))⟩

def binaryReferenceOutputFieldBudget (p W : ℕ) : ℕ :=
  5*rationalInstructionBudget 0 W+rationalInstructionBudget 0 (W+p+2)+
    4*rationalInstructionBudget 2 (W+3*p+5)+3*p+16

theorem binaryReferenceOutputField_cost (p w : ℕ) (unit ε drive control : BinaryRational) (gauge : Bool)
    (hU : unit.Canonical) (hE : ε.Canonical) (hD : drive.Canonical) (hC : control.Canonical)
    (hUw : RatFitsBits w unit.value) (hEw : RatFitsBits w ε.value)
    (hDw : RatFitsBits w drive.value) (hCw : RatFitsBits w control.value) :
    (binaryReferenceOutputField p unit ε drive control gauge).2≤binaryReferenceOutputFieldBudget p (6*w+2) := by
  let e2 := ε.multiply ε
  let d := ε.multiply drive
  let c := e2.1.multiply control
  let f := unit.add d.1
  let g := f.1.add c.1
  let G := if gauge then g.1.negate else g.1
  let W := 6*w+2
  have he2 := BinaryRational.multiply_canonical hE hE
  have hd := BinaryRational.multiply_canonical hE hD
  have hc := BinaryRational.multiply_canonical he2 hC
  have hf := BinaryRational.add_canonical hU hd
  have hg := BinaryRational.add_canonical hf hc
  have he2w : RatFitsBits (w+w) e2.1.value := by
    rw [show e2.1.value=_ from ε.multiply_exact ε hE.2.2.1 hE.2.2.1]
    exact ratFitsBits_mul hEw hEw
  have hdw : RatFitsBits (w+w) d.1.value := by
    rw [show d.1.value=_ from ε.multiply_exact drive hE.2.2.1 hD.2.2.1]
    exact ratFitsBits_mul hEw hDw
  have hcw : RatFitsBits (w+w+w) c.1.value := by
    rw [show c.1.value=_ from e2.1.multiply_exact control he2.2.2.1 hC.2.2.1]
    exact ratFitsBits_mul he2w hCw
  have hfw : RatFitsBits (w+(w+w)+1) f.1.value := by
    rw [show f.1.value=_ from unit.add_exact d.1 hU.2.2.1 hd.2.2.1]
    exact ratFitsBits_add hUw hdw
  have hgw : RatFitsBits W g.1.value := by
    rw [show g.1.value=_ from f.1.add_exact c.1 hf.2.2.1 hc.2.2.1]
    exact ratFitsBits_mono (by dsimp only [W]; omega) (ratFitsBits_add hfw hcw)
  have hFit {x : BinaryRational} {n : ℕ} (h : x.Canonical) (hn : RatFitsBits n x.value) (hnW : n≤W) :=
    BinaryRational.fits_of_canonical h (ratFitsBits_mono hnW hn)
  have hU' := hFit hU hUw (by dsimp only [W]; omega)
  have hE' := hFit hE hEw (by dsimp only [W]; omega)
  have hD' := hFit hD hDw (by dsimp only [W]; omega)
  have hC' := hFit hC hCw (by dsimp only [W]; omega)
  have he2' := hFit he2 he2w (by dsimp only [W]; omega)
  have hd' := hFit hd hdw (by dsimp only [W]; omega)
  have hc' := hFit hc hcw (by dsimp only [W]; omega)
  have hf' := hFit hf hfw (by dsimp only [W]; omega)
  have he2Cost := BinaryRationalFoldOp.applyBinary_cost .product W hE' hE'
  have hdCost := BinaryRationalFoldOp.applyBinary_cost .product W hE' hD'
  have hcCost := BinaryRationalFoldOp.applyBinary_cost .product W he2' hC'
  have hfCost := BinaryRationalFoldOp.applyBinary_cost .sum W hU' hd'
  have hgCost := BinaryRationalFoldOp.applyBinary_cost .sum W hf' hc'
  have hG : G.Canonical ∧ RatFitsBits W G.value := by
    cases gauge
    · exact ⟨hg,hgw⟩
    · exact ⟨BinaryRational.negate_canonical hg,by rw [show G.value=-g.1.value from g.1.negate_exact]; exact ratFitsBits_neg hgw⟩
  have hR := binaryNearestDyadic_cost p W G hG.1 hG.2
  change e2.2≤_ at he2Cost
  change d.2≤_ at hdCost
  change c.2≤_ at hcCost
  change f.2≤_ at hfCost
  change g.2≤_ at hgCost
  change e2.2+d.2+c.2+f.2+g.2+(binaryNearestDyadic p G).2+4≤binaryReferenceOutputFieldBudget p W
  unfold binaryReferenceOutputFieldBudget
  omega

structure BinaryReferenceFieldInputs (m : ℕ) where
  scale : BinaryRational
  unit : Fin (referenceChainLength m) → PauliAxis → BinaryRational
  drive : Fin (referenceChainLength m) → PauliAxis → BinaryRational
  control : Fin (referenceChainLength m) → PauliAxis → BinaryRational
  shift : BinaryRational

def binaryReferenceGauge (q : ℕ) (a : PauliAxis) : Bool := decide (a≠.Z ∧ fixedGaugeBit q=1)

def binaryReferenceChainEmission {m : ℕ} (p : ℕ) (F : BinaryReferenceFieldInputs m) :
    (Fin (referenceChainLength m) → PauliAxis → BinaryRational) × BinaryRational × ℕ :=
  let R (q : Fin (referenceChainLength m)) (a : PauliAxis) :=
    binaryReferenceOutputField p (F.unit q a) F.scale (F.drive q a) (F.control q a) (binaryReferenceGauge q a)
  let s := binaryNearestDyadic p F.shift
  (fun q a => (R q a).1,s.1,s.2+∑ q, ∑ a, (R q a).2)

theorem binaryReferenceChainEmission_exact {m : ℕ} (p : ℕ) (F : BinaryReferenceFieldInputs m)
    (hScale : F.scale.Canonical) (hShift : F.shift.Canonical)
    (hU : ∀ q a, (F.unit q a).Canonical ∧ (F.unit q a).value=referenceUnitFieldRat m q a)
    (hD : ∀ q a, (F.drive q a).Canonical) (hC : ∀ q a, (F.control q a).Canonical) :
    let R := binaryReferenceChainEmission p F
    (∀ q a, (R.1 q a).Canonical ∧ (R.1 q a).value=roundNearestDyadicRat p
      (referenceOutputFieldsRat m F.scale.value (fun q a => (F.drive q a).value) (fun q a => (F.control q a).value) q a)) ∧
      R.2.1.Canonical ∧ R.2.1.value=roundNearestDyadicRat p F.shift.value := by
  refine ⟨?_,binaryNearestDyadic_exact p F.shift hShift⟩
  intro q a
  obtain ⟨hc,he⟩ := binaryReferenceOutputField_exact p _ _ _ _ (binaryReferenceGauge q a)
    (hU q a).1 hScale (hD q a) (hC q a)
  refine ⟨hc,?_⟩
  change (binaryReferenceOutputField p _ _ _ _ (binaryReferenceGauge q a)).1.value=_
  rw [he,(hU q a).2]
  congr 1
  simp only [referenceOutputFieldsRat,referenceFixedSpinSignRat,binaryReferenceGauge,decide_eq_true_eq]

theorem binaryReferenceChainEmission_cost {m : ℕ} (p w : ℕ) (F : BinaryReferenceFieldInputs m)
    (hScale : F.scale.Canonical ∧ RatFitsBits w F.scale.value)
    (hShift : F.shift.Canonical ∧ RatFitsBits w F.shift.value)
    (hU : ∀ q a, (F.unit q a).Canonical ∧ RatFitsBits w (F.unit q a).value)
    (hD : ∀ q a, (F.drive q a).Canonical ∧ RatFitsBits w (F.drive q a).value)
    (hC : ∀ q a, (F.control q a).Canonical ∧ RatFitsBits w (F.control q a).value) :
    (binaryReferenceChainEmission p F).2.2≤
      rationalInstructionBudget 0 (w+p+2)+4*rationalInstructionBudget 2 (w+3*p+5)+3*p+12+
        referenceChainLength m*(3*binaryReferenceOutputFieldBudget p (6*w+2)) := by
  have hShift := binaryNearestDyadic_cost p w F.shift hShift.1 hShift.2
  have hTerm (q : Fin (referenceChainLength m)) (a : PauliAxis) :=
    binaryReferenceOutputField_cost p w _ _ _ _ (binaryReferenceGauge q a) (hU q a).1 hScale.1 (hD q a).1 (hC q a).1
      (hU q a).2 hScale.2 (hD q a).2 (hC q a).2
  have hRow (q : Fin (referenceChainLength m)) :
      (∑ a, (binaryReferenceOutputField p (F.unit q a) F.scale (F.drive q a) (F.control q a)
        (binaryReferenceGauge q a)).2)≤3*binaryReferenceOutputFieldBudget p (6*w+2) := by
    have hCard : Fintype.card PauliAxis=3 := by decide
    exact (Finset.sum_le_sum (g := fun _ => binaryReferenceOutputFieldBudget p (6*w+2)) (fun a _ => hTerm q a)).trans_eq
      (by simp [hCard])
  have hTotal := Finset.sum_le_sum (s := Finset.univ) (g := fun _ => 3*binaryReferenceOutputFieldBudget p (6*w+2))
    (fun q _ => hRow q)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hTotal
  exact Nat.add_le_add hShift hTotal

end QMA1D

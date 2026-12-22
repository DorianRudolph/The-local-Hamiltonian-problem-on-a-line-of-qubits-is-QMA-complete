import QMA1D.BinaryRationalFold
import QMA1D.RationalOperandEncoding
import QMA1D.TuringMachineIteration
import QMA1D.TuringMachineMapRows

/-! A rational fold reads one operand at a time and retains a single rational
accumulator. The state width is bounded by the operand widths. -/

namespace QMA1D

open Turing

set_option maxHeartbeats 1500000

structure RationalFoldMachineInput where
  operands : List BinaryRational
  canonical : ∀ a∈operands, a.Canonical

private structure FoldState where
  pending : List BinaryRational
  accumulator : BinaryRational
  pendingCanonical : ∀ a∈pending, a.Canonical
  accumulatorCanonical : accumulator.Canonical

private abbrev FoldLetter := RationalWordLetter ⊕ (Option RationalWordLetter ⊕ RationalWordLetter)

private def queueCell (a : Option RationalWordLetter) : FoldLetter := .inr (.inl a)
private def neutralCell (a : RationalWordLetter) : FoldLetter := .inr (.inr a)

private def pendingTape (xs : List BinaryRational) : List FoldLetter :=
  (encodedRows binaryRationalWord xs).map queueCell

private def fallbackTape (op : BinaryRationalFoldOp) : List FoldLetter :=
  (binaryRationalWord op.baseBinary).map neutralCell

private def foldStateTape (op : BinaryRationalFoldOp) (s : FoldState) : List FoldLetter :=
  (binaryRationalWord s.accumulator).map Sum.inl++pendingTape s.pending++fallbackTape op

private theorem foldHead_canonical (op : BinaryRationalFoldOp) (s : FoldState) :
    (s.pending.headD op.baseBinary).Canonical := by
  rcases h : s.pending with _|⟨a,as⟩
  · exact (BinaryRationalFoldOp.baseBinary_spec op).1
  · change a.Canonical
    exact s.pendingCanonical a (by simp [h])

private def foldOperands (op : BinaryRationalFoldOp) (s : FoldState) : PositiveRationalOperands :=
  ⟨(s.pending.headD op.baseBinary,s.accumulator),(foldHead_canonical op s).2.2.1,s.accumulatorCanonical.2.2.1⟩

private def foldStep (op : BinaryRationalFoldOp) (s : FoldState) : FoldState :=
  let v := op.applyBinary (s.pending.headD op.baseBinary) s.accumulator
  ⟨s.pending.tail,v.1,fun a ha => s.pendingCanonical a (List.mem_of_mem_tail ha),
    (op.applyBinary_spec (foldHead_canonical op s) s.accumulatorCanonical).1⟩

private def foldRead (seen : Bool) : FoldLetter → Bool × Option RationalOperandLetter
  | .inl a => (seen,some (.inr a))
  | .inr (.inl none) => (true,none)
  | .inr (.inl (some a)) => (seen,if seen then none else some (.inl a))
  | .inr (.inr a) => (seen,if seen then none else some (.inl a))

private def foldReadWord (xs : List FoldLetter) : List RationalOperandLetter :=
  columnScan foldRead (fun _ => []) false xs

private theorem foldRead_acc (as : List RationalWordLetter) (xs : List FoldLetter) :
    columnScan foldRead (fun _ => []) false (as.map Sum.inl++xs)=
      as.map Sum.inr++columnScan foldRead (fun _ => []) false xs := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons,List.cons_append,columnScan,foldRead,Option.toList,List.nil_append,ih]

private theorem foldRead_head (as : List RationalWordLetter) (xs : List FoldLetter) :
    columnScan foldRead (fun _ => []) false (as.map (queueCell ∘ some)++xs)=
      as.map Sum.inl++columnScan foldRead (fun _ => []) false xs := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    change Sum.inl a::columnScan foldRead (fun _ => []) false (as.map (queueCell ∘ some)++xs)=_
    exact congrArg (List.cons (Sum.inl a)) ih

private theorem foldRead_after (as : List (Option RationalWordLetter)) (bs : List RationalWordLetter) :
    columnScan foldRead (fun _ => []) true (as.map queueCell++bs.map neutralCell)=[] := by
  induction as with
  | nil =>
    simp only [List.map_nil,List.nil_append]
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      simpa only [List.map_cons,columnScan,foldRead,neutralCell,ite_true,Option.toList,List.nil_append] using ih
  | cons a as ih =>
    cases a <;> simpa only [List.map_cons,List.cons_append,columnScan,foldRead,queueCell,ite_true,
      Option.toList,List.nil_append] using ih

private theorem foldRead_fallback (bs : List RationalWordLetter) :
    columnScan foldRead (fun _ => []) false (bs.map neutralCell)=bs.map Sum.inl := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons,columnScan,foldRead,neutralCell,Bool.false_eq_true,ite_false,Option.toList,
      List.singleton_append,ih]

private theorem pendingTape_cons (a : BinaryRational) (as : List BinaryRational) :
    pendingTape (a::as)=(binaryRationalWord a).map (queueCell ∘ some)++[queueCell none]++pendingTape as := by
  simp only [pendingTape,encodedRows,List.flatMap_cons,List.map_append,List.map_map,List.map_cons,List.map_nil]

private theorem foldReadWord_exact (op : BinaryRationalFoldOp) (s : FoldState) :
    foldReadWord (foldStateTape op s)=
      (binaryRationalWord s.accumulator).map Sum.inr++(binaryRationalWord (s.pending.headD op.baseBinary)).map Sum.inl := by
  simp only [foldReadWord,foldStateTape,List.append_assoc,foldRead_acc]
  cases h : s.pending with
  | nil => simp only [pendingTape,encodedRows,List.flatMap_nil,List.map_nil,List.nil_append,fallbackTape,
      foldRead_fallback,List.headD_nil]
  | cons a as =>
    rw [pendingTape_cons]
    simp only [List.append_assoc,List.singleton_append,foldRead_head,List.headD_cons]
    change _++(_++(columnScan foldRead (fun _ => []) true
      ((encodedRows binaryRationalWord as).map queueCell++(binaryRationalWord op.baseBinary).map neutralCell)))=_
    rw [foldRead_after,List.append_nil]

private noncomputable def foldReadWord_polytime :
    TM2ComputableInPolyTime (fun xs => xs) (fun ys => ys) foldReadWord := by
  let F := columnScanOptional_polytime false foldRead (fun _ => none) (.inl (.inr false))
  let G := machineComposition_polytime F (wordReverse_polytime (.inl (.inr false) : RationalOperandLetter)) (.inl (.inr false))
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro xs
  simpa only [foldReadWord,Function.comp_def,id,List.reverse_reverse,Option.toList] using G.outputsFun xs

private noncomputable def foldOperands_polytime (op : BinaryRationalFoldOp) :
    TM2ComputableInPolyTime (foldStateTape op)
      (fun p : PositiveRationalOperands => rationalOperandWords p.val.1 p.val.2) (foldOperands op) := by
  let I := idComputableInPolyTime (fun xs : List RationalWordLetter => xs)
  let F := machineTaggedMap_polytime I I (.inr false) (.inr false) (.inr false) (.inr false)
  let G := machineComposition_polytime foldReadWord_polytime F (.inl (.inr false))
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro s
  have h := G.outputsFun (foldStateTape op s)
  have hl (a b : List RationalWordLetter) : taggedLeft (a.map Sum.inr++b.map Sum.inl)=b := by
    simp [taggedLeft,List.filterMap_append,List.filterMap_map,Function.comp_def]
  have hr (a b : List RationalWordLetter) : taggedRight (a.map Sum.inr++b.map Sum.inl)=a := by
    simp [taggedRight,List.filterMap_append,List.filterMap_map,Function.comp_def]
  simpa only [Function.comp_def,id,foldReadWord_exact,hl,hr,foldOperands,rationalOperandWords] using h

private def dropFirstRow (seen : Bool) (x : FoldLetter) : Bool × Option FoldLetter :=
  match x with
  | .inl _ => (seen,none)
  | .inr (.inl none) => (true,if seen then some x else none)
  | .inr (.inl (some _)) => (seen,if seen then some x else none)
  | .inr (.inr _) => (seen,some x)

private def foldTailWord (xs : List FoldLetter) : List FoldLetter :=
  columnScan dropFirstRow (fun _ => []) false xs

private theorem dropFirstRow_acc (as : List RationalWordLetter) (xs : List FoldLetter) :
    columnScan dropFirstRow (fun _ => []) false (as.map Sum.inl++xs)=
      columnScan dropFirstRow (fun _ => []) false xs := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simpa only [List.map_cons,List.cons_append,columnScan,dropFirstRow,Option.toList,List.nil_append] using ih

private theorem dropFirstRow_head (as : List RationalWordLetter) (xs : List FoldLetter) :
    columnScan dropFirstRow (fun _ => []) false (as.map (queueCell ∘ some)++xs)=
      columnScan dropFirstRow (fun _ => []) false xs := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simpa only [List.map_cons,List.cons_append,columnScan,dropFirstRow,queueCell,Function.comp_def,
      Bool.false_eq_true,ite_false,Option.toList,List.nil_append] using ih

private theorem dropFirstRow_fallback (as : List RationalWordLetter) (seen : Bool) :
    columnScan dropFirstRow (fun _ => []) seen (as.map neutralCell)=as.map neutralCell := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons,columnScan,dropFirstRow,neutralCell,Option.toList,List.singleton_append,ih]

private theorem dropFirstRow_done (as : List (Option RationalWordLetter)) (bs : List RationalWordLetter) :
    columnScan dropFirstRow (fun _ => []) true (as.map queueCell++bs.map neutralCell)=
      as.map queueCell++bs.map neutralCell := by
  induction as with
  | nil => simpa only [List.map_nil,List.nil_append] using dropFirstRow_fallback bs true
  | cons a as ih => cases a <;>
      simp only [List.map_cons,List.cons_append,columnScan,dropFirstRow,queueCell,ite_true,Option.toList,
        List.nil_append,ih]

private theorem foldTailWord_exact (op : BinaryRationalFoldOp) (s : FoldState) :
    foldTailWord (foldStateTape op s)=pendingTape s.pending.tail++fallbackTape op := by
  simp only [foldTailWord,foldStateTape,List.append_assoc,dropFirstRow_acc]
  cases h : s.pending with
  | nil => simp only [pendingTape,encodedRows,List.flatMap_nil,List.map_nil,List.nil_append,fallbackTape,
      dropFirstRow_fallback,List.tail_nil]
  | cons a as =>
    rw [pendingTape_cons]
    simp only [List.append_assoc,List.singleton_append,dropFirstRow_head,List.tail_cons]
    change columnScan dropFirstRow (fun _ => []) true
      ((encodedRows binaryRationalWord as).map queueCell++(binaryRationalWord op.baseBinary).map neutralCell)=_
    exact dropFirstRow_done _ _

private noncomputable def foldTailWord_polytime :
    TM2ComputableInPolyTime (fun xs => xs) (fun ys => ys) foldTailWord := by
  let F := columnScanOptional_polytime false dropFirstRow (fun _ => none) (queueCell none)
  let G := machineComposition_polytime F (wordReverse_polytime (queueCell none)) (queueCell none)
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro xs
  simpa only [foldTailWord,Function.comp_def,id,List.reverse_reverse,Option.toList] using G.outputsFun xs

private noncomputable def applyFold_polytime (op : BinaryRationalFoldOp) :
    TM2ComputableInPolyTime (fun p : PositiveRationalOperands => rationalOperandWords p.val.1 p.val.2)
      binaryRationalWord (fun p => (op.applyBinary p.val.1 p.val.2).1) := by
  cases op
  · exact rationalRegisterAdd_polytime
  · exact rationalRegisterMultiply_polytime

private noncomputable def foldStep_polytime (op : BinaryRationalFoldOp) :
    TM2ComputableInPolyTime (foldStateTape op) (foldStateTape op) (foldStep op) := by
  let A := machineComposition_polytime (foldOperands_polytime op) (applyFold_polytime op) (.inl (.inr false))
  let B : TM2ComputableInPolyTime (foldStateTape op) (fun x : List FoldLetter => x)
      (fun s => pendingTape s.pending.tail++fallbackTape op) := by
    refine {toTM2ComputableAux:=foldTailWord_polytime.toTM2ComputableAux,time:=foldTailWord_polytime.time,outputsFun:=?_}
    intro s
    simpa only [id,foldTailWord_exact] using foldTailWord_polytime.outputsFun (foldStateTape op s)
  let C := machineEncodedFanout_polytime A B (queueCell none) (.inr false) (queueCell none)
  let D := wordFilterMap_polytime (fun a : RationalWordLetter ⊕ FoldLetter => some (Sum.elim Sum.inl id a)) (queueCell none)
  let G := machineComposition_polytime C D (.inr (queueCell none))
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro s
  simpa only [Function.comp_def,id,foldOperands,foldStateTape,foldStep,List.filterMap_append,List.filterMap_map,
    Sum.elim_inl,Sum.elim_inr,List.filterMap_eq_map',List.map_id_fun,List.map_append,List.map_map,List.append_assoc]
    using G.outputsFun s

private def foldStart (op : BinaryRationalFoldOp) (p : RationalFoldMachineInput) : FoldState :=
  ⟨p.operands.reverse,op.baseBinary,fun a ha => p.canonical a (List.mem_reverse.mp ha),
    (BinaryRationalFoldOp.baseBinary_spec op).1⟩

private theorem rationalWord_fits (q : BinaryRational) (hq : q.Canonical) (W : ℕ)
    (h : (binaryRationalWord q).length ≤ W) : RatFitsBits W q.value := by
  obtain ⟨hn,hd⟩ := q.canonical_num_den hq
  have he : (binaryRationalWord q).length=1+q.numerator.magnitude.length+q.denominator.length := by
    simp [binaryRationalWord]
    omega
  rw [he] at h
  rw [RatFitsBits,hn,hd]
  exact ⟨(binaryValueLE_lt_radix _).trans_le (Nat.pow_le_pow_right (by decide) (by omega)),
    (binaryValueLE_lt_radix _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩

private theorem pendingTape_part_length (xs : List BinaryRational) (x : BinaryRational) (h : x∈xs) :
    (binaryRationalWord x).length≤(pendingTape xs).length := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rw [pendingTape_cons]
    simp only [List.length_append,List.length_map,List.length_singleton]
    rcases List.mem_cons.mp h with rfl|hs
    · omega
    · have h₀ := ih hs
      omega

private theorem pendingTape_tail_length (xs : List BinaryRational) : (pendingTape xs.tail).length≤(pendingTape xs).length := by
  cases xs with
  | nil => exact le_rfl
  | cons a xs =>
    rw [pendingTape_cons]
    simp only [List.tail_cons,List.length_append]
    omega

private theorem fallback_fits (op : BinaryRationalFoldOp) (W : ℕ) (hW : 1 ≤ W) :
    RatFitsBits W op.baseBinary.value := by
  obtain ⟨_,he,h⟩ := BinaryRationalFoldOp.baseBinary_spec op
  rw [he]
  exact ratFitsBits_mono hW h

private theorem foldIter_bounds (op : BinaryRationalFoldOp) (s : FoldState) (w j A : ℕ)
    (hw : 1 ≤ w) (h₁ : ∀ a∈s.pending, RatFitsBits w a.value) (h₂ : RatFitsBits A s.accumulator.value) :
    let t := ((foldStep op)^[j]) s
    (∀ a∈t.pending, RatFitsBits w a.value) ∧ RatFitsBits (A+j*(w+1)) t.accumulator.value ∧
      (pendingTape t.pending).length≤(pendingTape s.pending).length := by
  induction j with
  | zero => simpa only [Function.iterate_zero,id,zero_mul,add_zero] using And.intro h₁ (And.intro h₂ le_rfl)
  | succ j ih =>
    let t := ((foldStep op)^[j]) s
    obtain ⟨ht,hv,hl⟩ := ih
    rw [Function.iterate_succ_apply']
    have hHead : RatFitsBits w (t.pending.headD op.baseBinary).value := by
      cases hP : t.pending with
      | nil => exact fallback_fits op w hw
      | cons a as =>
        apply ht a
        change a∈t.pending
        rw [hP]
        exact List.mem_cons_self ..
    have hA := (op.applyBinary_spec (foldHead_canonical op t) t.accumulatorCanonical).2
    refine ⟨fun a ha => ht a (List.mem_of_mem_tail ha),?_,(pendingTape_tail_length t.pending).trans hl⟩
    change RatFitsBits (A+(j+1)*(w+1)) (op.applyBinary _ _).1.value
    rw [hA]
    cases op
    · exact ratFitsBits_mono (by rw [Nat.succ_mul]; omega) (ratFitsBits_add hHead hv)
    · exact ratFitsBits_mono (by rw [Nat.succ_mul]; omega) (ratFitsBits_mul hHead hv)

private theorem foldIter_size (op : BinaryRationalFoldOp) (p : RationalFoldMachineInput) (j : ℕ)
    (hj : j ≤ p.operands.length) :
    (foldStateTape op ((foldStep op)^[j] (foldStart op p))).length≤
      (5*(Polynomial.X+1)^2 : Polynomial ℕ).eval (p.operands.length+(foldStateTape op (foldStart op p)).length) := by
  let s := foldStart op p
  let w := (foldStateTape op s).length
  let L := p.operands.length+w
  let t := ((foldStep op)^[j]) s
  have hw : 1 ≤ w := by
    simp only [w,foldStateTape,List.length_append,List.length_map,binaryRationalWord,List.length_cons]
    omega
  have hL : ∀ a∈s.pending, RatFitsBits w a.value := by
    intro a ha
    have hh := pendingTape_part_length s.pending a ha
    apply rationalWord_fits a (s.pendingCanonical a ha) w
    exact hh.trans (by simp only [w,foldStateTape,List.length_append,List.length_map]; omega)
  have he : RatFitsBits 1 s.accumulator.value := fallback_fits op 1 le_rfl
  obtain ⟨_,hB,hP⟩ := foldIter_bounds op s w j 1 hw hL he
  change (pendingTape t.pending).length ≤ (pendingTape s.pending).length at hP
  have hBits := BinaryRational.fits_of_canonical t.accumulatorCanonical hB
  have hTape : (foldStateTape op t).length ≤ 1+2*(1+j*(w+1))+w := by
    have hSum : (pendingTape s.pending).length+(fallbackTape op).length ≤ w := by
      simp only [w,foldStateTape,List.length_append,List.length_map]
      omega
    simp only [foldStateTape,List.length_append,List.length_map,binaryRationalWord,List.length_cons]
    omega
  have hProduct : j*(w+1) ≤ L*(L+1) := Nat.mul_le_mul (by dsimp only [L]; omega) (by dsimp only [L]; omega)
  have hW : w ≤ L := Nat.le_add_left _ _
  refine hTape.trans ?_
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,
    Polynomial.eval_ofNat]
  change 1+2*(1+j*(w+1))+w ≤ 5*(L+1)^2
  nlinarith

private theorem foldIter_exact (op : BinaryRationalFoldOp) (s : FoldState) :
    (((foldStep op)^[s.pending.length]) s).accumulator=
      s.pending.foldl (fun b a => (op.applyBinary a b).1) s.accumulator := by
  generalize he : s.pending=xs
  induction xs generalizing s with
  | nil => rfl
  | cons a as ih =>
    let y := foldStep op s
    have hy : y.pending=as := by simp only [y,foldStep,he,List.tail_cons]
    have hA : y.accumulator=(op.applyBinary a s.accumulator).1 := by simp only [y,foldStep,he,List.headD_cons]
    rw [List.length_cons,Function.iterate_succ_apply]
    have hh := ih y hy
    simpa only [hA,hy,List.foldl_cons] using hh

private theorem foldr_exact (op : BinaryRationalFoldOp) (xs : List BinaryRational) :
    xs.foldr (fun a b => (op.applyBinary a b).1) op.baseBinary=(binaryRationalFold op xs).1 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.foldr_cons,ih,binaryRationalFold]

private theorem foldStart_exact (op : BinaryRationalFoldOp) (p : RationalFoldMachineInput) :
    (((foldStep op)^[p.operands.length]) (foldStart op p)).accumulator=(binaryRationalFold op p.operands).1 := by
  have hh := foldIter_exact op (foldStart op p)
  simpa only [foldStart,List.length_reverse,List.foldl_reverse,foldr_exact] using hh

private def accLetter : FoldLetter → Option RationalWordLetter := Sum.elim some (fun _ => none)

private theorem foldAcc_exact (op : BinaryRationalFoldOp) (s : FoldState) :
    (foldStateTape op s).filterMap accLetter=binaryRationalWord s.accumulator := by
  simp [foldStateTape,pendingTape,fallbackTape,queueCell,neutralCell,accLetter,List.filterMap_append,List.filterMap_map]

def rationalFoldTapeInput (op : BinaryRationalFoldOp) (p : RationalFoldMachineInput) : List (Option FoldLetter) :=
  List.replicate p.operands.length none++(foldStateTape op (foldStart op p)).map some

/-- Process an arbitrary number of rational operands using one fixed
machine. The tape lists the operands in fold order, with unary fuel. -/
noncomputable def binaryRationalFold_polytime (op : BinaryRationalFoldOp) :
    TM2ComputableInPolyTime (rationalFoldTapeInput op) binaryRationalWord
      (fun p => (binaryRationalFold op p.operands).1) := by
  let M := machineEncodedIteration_polytime (foldStep_polytime op) (queueCell none)
    (fun p : RationalFoldMachineInput => p.operands.length) (foldStart op) (5*(Polynomial.X+1)^2) (foldIter_size op)
  let F := wordFilterMap_polytime accLetter (.inr false)
  let A : TM2ComputableInPolyTime (foldStateTape op) binaryRationalWord FoldState.accumulator := by
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro s
    simpa only [id,foldAcc_exact] using F.outputsFun (foldStateTape op s)
  let B := machineComposition_polytime M A (queueCell none)
  refine {toTM2ComputableAux:=B.toTM2ComputableAux,time:=B.time,outputsFun:=?_}
  intro p
  simpa only [rationalFoldTapeInput,Function.comp_def,foldStart_exact] using B.outputsFun p

private def reversedFoldOperands (p : RationalFoldMachineInput) : RationalFoldMachineInput :=
  ⟨p.operands.reverse,fun a ha => p.canonical a (List.mem_reverse.mp ha)⟩

private noncomputable def appendFixedWord_polytime {A : Type} [Fintype A] (blank : A) (ys : List A) :
    TM2ComputableInPolyTime (fun xs => xs) (fun zs => zs) (fun xs => xs++ys) := by
  induction ys with
  | nil =>
    let F := idComputableInPolyTime (fun xs : List A => xs)
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro xs
    simpa only [List.append_nil,id] using F.outputsFun xs
  | cons a ys ih =>
    let F := machineComposition_polytime (wordAppendOne_polytime a) ih blank
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro xs
    simpa only [Function.comp_def,id,List.append_assoc,List.singleton_append] using F.outputsFun xs

private noncomputable def prependFixedWord_polytime {A : Type} [Fintype A] (blank : A) (ys : List A) :
    TM2ComputableInPolyTime (fun xs => xs) (fun zs => zs) (fun xs => ys++xs) := by
  let R := wordReverse_polytime blank
  let F := machineComposition_polytime (machineComposition_polytime R (appendFixedWord_polytime blank ys.reverse) blank) R blank
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro xs
  simpa only [Function.comp_def,id,List.reverse_append,List.reverse_reverse] using F.outputsFun xs

private def foldFuelCell : Option RationalWordLetter → Option (Option FoldLetter)
  | none => some none
  | some _ => none

private theorem foldFuelRows (xs : List BinaryRational) :
    (encodedRows binaryRationalWord xs).filterMap foldFuelCell=List.replicate xs.length none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (((binaryRationalWord x).map some++[none])++encodedRows binaryRationalWord xs).filterMap foldFuelCell=_
    rw [List.filterMap_append,ih]
    simp only [List.filterMap_append,List.filterMap_map,Function.comp_def,foldFuelCell,List.filterMap_none,
      List.filterMap_cons,List.filterMap_nil,List.nil_append,List.singleton_append,List.length_cons,List.replicate_succ]

private noncomputable def foldRowInput_polytime (op : BinaryRationalFoldOp) :
    TM2ComputableInPolyTime (fun p : RationalFoldMachineInput => encodedRows binaryRationalWord p.operands)
      (rationalFoldTapeInput op) reversedFoldOperands := by
  let A := wordFilterMap_polytime foldFuelCell (none : Option FoldLetter)
  let d : Option FoldLetter := none
  let B := wordFilterMap_polytime (fun a : Option RationalWordLetter => some (some (queueCell a))) d
  let C := machineComposition_polytime B (prependFixedWord_polytime d
    ((binaryRationalWord op.baseBinary).map (fun a => some (Sum.inl a)))) d
  let D := machineComposition_polytime C (appendFixedWord_polytime d ((fallbackTape op).map some)) d
  let F := machineFanout_polytime A D none d d
  let E := wordFilterMap_polytime (fun a : Option FoldLetter ⊕ Option FoldLetter => some (Sum.elim id id a)) d
  let G := machineComposition_polytime F E (.inl d)
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,id,List.filterMap_append,List.filterMap_map,Sum.elim_inl,Sum.elim_inr,
    List.filterMap_some,List.filterMap_eq_map',List.map_append,List.map_map,foldFuelRows,List.reverse_reverse,
    List.length_reverse,rationalFoldTapeInput,foldStart,reversedFoldOperands,foldStateTape,pendingTape,List.append_assoc]
    using G.outputsFun (encodedRows binaryRationalWord p.operands)

/-- Consume canonical rational words in their tape order. The existing
right fold is applied to the reversed list, so no tape reversal is needed. -/
noncomputable def binaryRationalFoldRows_polytime (op : BinaryRationalFoldOp) :
    TM2ComputableInPolyTime (fun p : RationalFoldMachineInput => encodedRows binaryRationalWord p.operands)
      binaryRationalWord (fun p => (binaryRationalFold op p.operands.reverse).1) := by
  let G := machineComposition_polytime (foldRowInput_polytime op) (binaryRationalFold_polytime op) none
  exact G

end QMA1D

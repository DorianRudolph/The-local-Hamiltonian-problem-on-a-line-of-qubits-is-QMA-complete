import QMA1D.HNNGateScheduleMachine
import QMA1D.BinaryRationalEncoding
import QMA1D.BinaryRationalFoldMachine
import QMA1D.HNNClockTapeMachine
import QMA1D.BinaryDyadicRound

/-! Feed the unary outputs of finite clock and precision scans into the
binary rational arithmetic on tape. -/

namespace QMA1D

open Turing

def unaryRationalWord (n : ℕ) : List Unit := List.replicate n ()

private def oneConstantRow (_ : Unit) : BinaryRational := binaryEncodeRational 1

private noncomputable def oneConstantRow_polytime :
    TM2ComputableInPolyTime (fun _ : Unit => ([] : List Unit)) binaryRationalWord oneConstantRow := by
  let A := wordFilterMap_polytime (fun _ : Unit => (none : Option RationalWordLetter)) (.inr false)
  let B := machineComposition_polytime A (wordAppendOne_polytime (.inr false : RationalWordLetter)) (.inr false)
  let C := machineComposition_polytime B (wordAppendOne_polytime (.inl (.inl true) : RationalWordLetter)) (.inr false)
  let D := machineComposition_polytime C (wordAppendOne_polytime (.inl (.inr true) : RationalWordLetter)) (.inr false)
  refine {toTM2ComputableAux:=D.toTM2ComputableAux,time:=D.time,outputsFun:=?_}
  intro p
  exact D.outputsFun []

private def unaryFoldData (n : ℕ) : RationalFoldMachineInput :=
  ⟨List.replicate n (binaryEncodeRational 1),by
    intro x h
    obtain rfl := List.eq_of_mem_replicate h
    exact binaryEncodeRational_canonical _⟩

private theorem emptyRowTape_exact (n : ℕ) :
    encodedRows (fun _ : Unit => ([] : List Unit)) (List.replicate n ())=List.replicate n none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change none::encodedRows (fun _ : Unit => ([] : List Unit)) (List.replicate n ())=_
    rw [ih]
    rfl

private noncomputable def unaryAddInput_polytime :
    TM2ComputableInPolyTime (fun n => List.replicate n (none : Option Unit))
      (fun p : RationalFoldMachineInput => encodedRows binaryRationalWord p.operands) unaryFoldData := by
  let F := machineMapRows_polytime oneConstantRow_polytime ()
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro n
  have h := F.outputsFun (List.replicate n ())
  simpa only [emptyRowTape_exact,List.map_replicate,oneConstantRow,unaryFoldData] using h

/-- The rational read by the arithmetic machine after a unary count. -/
def unaryCountRational (n : ℕ) : BinaryRational :=
  (binaryRationalFold .sum (List.replicate n (binaryEncodeRational 1))).1

theorem unaryCountRational_exact (n : ℕ) :
    (unaryCountRational n).Canonical ∧ (unaryCountRational n).value=(n : ℚ) := by
  induction n with
  | zero =>
    have h := BinaryRationalFoldOp.baseBinary_spec .sum
    exact ⟨h.1,h.2.1⟩
  | succ n ih =>
    obtain ⟨hc,he⟩ := ih
    have h1 := binaryEncodeRational_canonical 1
    have hVal := (binaryEncodeRational 1).add_exact (unaryCountRational n) h1.2.2.1 hc.2.2.1
    rw [Nat.cast_succ]
    change ((binaryEncodeRational 1).add (unaryCountRational n)).1.Canonical ∧
      ((binaryEncodeRational 1).add (unaryCountRational n)).1.value=(n+1 : ℚ)
    refine ⟨BinaryRational.add_canonical h1 hc,?_⟩
    rw [hVal,binaryEncodeRational_exact,he,add_comm]

private theorem canonicalDigits_unique (xs ys : List Bool)
    (hx : binaryCanonicalWord xs=xs) (hy : binaryCanonicalWord ys=ys)
    (h : binaryValueLE xs=binaryValueLE ys) : xs=ys := by
  have ha : xs.length≤ys.length :=
    hx ▸ binaryCanonicalWord_fits (h.symm ▸ binaryValueLE_lt_radix ys : binaryValueLE xs<2^ys.length)
  have hb : ys.length≤xs.length :=
    hy ▸ binaryCanonicalWord_fits (h ▸ binaryValueLE_lt_radix xs : binaryValueLE ys<2^xs.length)
  exact binaryValueLE_injective_width xs ys (Nat.le_antisymm ha hb) h

private theorem rationalSign_of_pos {q : BinaryRational} (h : 0<q.value) : q.numerator.negative=false := by
  by_contra hn
  have hn' : q.numerator.negative=true := Bool.eq_true_of_not_eq_false hn
  have he : q.numerator.value≤0 := by
    simp [BinaryInteger.value,hn']
  have hf : q.value≤0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast he) (Nat.cast_nonneg _)
  exact (not_le_of_gt h) hf

/-- Two canonical rational words for the same positive value coincide, including the sign. -/
theorem binaryCanonicalRational_eq_of_pos {x y : BinaryRational} (hx : x.Canonical) (hy : y.Canonical)
    (h : x.value=y.value) (hp : 0<x.value) : x=y := by
  obtain ⟨hxn,hxd⟩ := BinaryRational.canonical_num_den hx
  obtain ⟨hyn,hyd⟩ := BinaryRational.canonical_num_den hy
  have hn : x.numerator.magnitude=y.numerator.magnitude :=
    canonicalDigits_unique _ _ hx.1 hy.1 (hxn.symm.trans (h ▸ hyn))
  have hd : x.denominator=y.denominator :=
    canonicalDigits_unique _ _ hx.2.1 hy.2.1 (hxd.symm.trans (h ▸ hyd))
  have hs : x.numerator.negative=y.numerator.negative :=
    (rationalSign_of_pos hp).trans (rationalSign_of_pos (h ▸ hp)).symm
  obtain ⟨⟨a,b⟩,c⟩ := x
  obtain ⟨⟨d,e⟩,f⟩ := y
  cases hs
  cases hn
  cases hd
  rfl

theorem unaryCountRational_encode (n : ℕ) (hn : 0<n) :
    unaryCountRational n=binaryEncodeRational (n : ℚ) := by
  obtain ⟨hc,he⟩ := unaryCountRational_exact n
  exact binaryCanonicalRational_eq_of_pos hc (binaryEncodeRational_canonical _) (he.trans (binaryEncodeRational_exact _).symm)
    (he.symm ▸ Nat.cast_pos.mpr hn)

/-- Convert a unary natural to the canonical rational value that the binary
arithmetic tape consumes. -/
noncomputable def unaryCountRational_polytime :
    TM2ComputableInPolyTime unaryRationalWord binaryRationalWord unaryCountRational := by
  let A := wordFilterMap_polytime (fun _ : Unit => some (none : Option Unit)) none
  let B : TM2ComputableInPolyTime unaryRationalWord (fun n => List.replicate n (none : Option Unit)) id := by
    refine {toTM2ComputableAux:=A.toTM2ComputableAux,time:=A.time,outputsFun:=?_}
    intro n
    have h : (unaryRationalWord n).filterMap (fun _ => some (none : Option Unit))=List.replicate n none := by
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [unaryRationalWord,List.replicate_succ,List.filterMap_cons] at ih ⊢
        rw [ih]
    simpa only [id,h] using A.outputsFun (unaryRationalWord n)
  let G := machineComposition_polytime (machineComposition_polytime B unaryAddInput_polytime none)
    (binaryRationalFoldRows_polytime .sum) none
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro n
  simpa only [Function.comp_def,id,unaryFoldData,List.reverse_replicate,unaryCountRational] using G.outputsFun n

/-- The HNN clock scan supplies the history-length rational to the arithmetic
stage, without converting the count outside the machine. -/
noncomputable def hnnCompiledClockRational_polytime :
    TM2ComputableInPolyTime hnnCompiledClockCountEncoding binaryRationalWord
      (fun p => unaryCountRational (hnnCompiledClockCountWithWork p.width p.rounds).1) := by
  let G := machineComposition_polytime hnnCompiledClockCount_polytime unaryCountRational_polytime ()
  exact G

/-- Convert a unary exponent directly to a dyadic power in binary. -/
noncomputable def binaryTwoPower_polytime :
    TM2ComputableInPolyTime unaryRationalWord binaryRationalWord binaryTwoPower := by
  let A := wordFilterMap_polytime (fun _ : Unit => some (.inl (.inl false))) (.inr false : RationalWordLetter)
  let B := machineComposition_polytime A (wordAppendOne_polytime (.inl (.inl true) : RationalWordLetter)) (.inr false)
  let C := machineComposition_polytime B (wordAppendOne_polytime (.inl (.inr true) : RationalWordLetter)) (.inr false)
  let R := wordReverse_polytime (.inr false : RationalWordLetter)
  let G := machineComposition_polytime (machineComposition_polytime C R (.inr false))
    (machineComposition_polytime (wordAppendOne_polytime (.inr false : RationalWordLetter)) R (.inr false)) (.inr false)
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro n
  simpa only [Function.comp_def,id,List.filterMap_eq_map',List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.reverse_reverse,List.nil_append,List.singleton_append,List.map_replicate,List.append_assoc,List.map_append,
    List.map_cons,List.map_nil,binaryRationalWord,binaryTwoPower,unaryRationalWord] using G.outputsFun (unaryRationalWord n)

/-- Produce the binary rational clock length from an arbitrary-wire circuit
tape, including the routing and clock scans. -/
noncomputable def hnnPairClockRational_polytime :
    TM2ComputableInPolyTime hnnPairScheduleEncoding binaryRationalWord
      (fun p => unaryCountRational
        (hnnCompiledClockCountWithWork p.width ((routeCircuitWithWork p.gates).1.length+1)).1) := by
  let F := machineComposition_polytime hnnPairClockCount_polytime unaryCountRational_polytime ()
  exact F

private def unarySkipCell (seen : Bool) (_ : Unit) : Bool × Option Unit :=
  (true,if seen then some () else none)

private theorem unarySkipCell_all (n : ℕ) :
    columnScan unarySkipCell (fun _ => []) true (unaryRationalWord n)=unaryRationalWord n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (()::·) ih

noncomputable def unaryPred_polytime :
    TM2ComputableInPolyTime unaryRationalWord unaryRationalWord Nat.pred := by
  let F := columnScanOptional_polytime false unarySkipCell (fun _ => none) ()
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  cases p with
  | zero => exact F.outputsFun []
  | succ n =>
    have h := F.outputsFun (unaryRationalWord (n+1))
    change TM2OutputsInTime F.tm _ (some ((columnScan unarySkipCell (fun _ => []) true
      (unaryRationalWord n)).reverse.map _)) _ at h
    rw [unarySkipCell_all] at h
    simpa only [unaryRationalWord,List.reverse_replicate,Nat.pred_succ] using h

end QMA1D

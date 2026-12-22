import QMA1D.UnaryProgramMachine
import QMA1D.TuringMachinePrefixes
import QMA1D.TuringMachineAdjacentRecords

/-! Attach a generated unary index to each variable-width payload. -/

namespace QMA1D

open Turing

set_option maxHeartbeats 1500000

private def lastPayloadScan {A : Type} (state : Bool × Bool) (x : Option A) :
    (Bool × Bool) × Option A :=
  if !state.1 then ((true,true),none)
  else if state.2 then ((true,x.isSome),x) else (state,none)

private theorem lastPayloadScan_done {A : Type} (word : List (Option A)) :
    columnScan lastPayloadScan (fun _ => []) (true,false) word=[] := by
  induction word with
  | nil => rfl
  | cons a word ih => exact ih

private theorem lastPayloadScan_body {A : Type} (head : List A) (tail : List (Option A))
    (h : tail=[] ∨ ∃ ts, tail=none::ts) :
    columnScan lastPayloadScan (fun _ => []) (true,true) (head.map some++tail)=head := by
  induction head with
  | nil =>
    rcases h with rfl|⟨ts,rfl⟩
    · rfl
    · exact lastPayloadScan_done ts
  | cons a head ih => exact congrArg (a::·) ih

private theorem reverseRows_snoc {A : Type} (rows : List (List A)) (x : List A) :
    (encodedRows id (rows++[x])).reverse=none::(x.reverse.map some++(encodedRows id rows).reverse) := by
  simp only [encodedRows,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.map_reverse,
    List.cons_append,id]

private theorem lastPayloadScan_exact {A : Type} (rows : List (List A)) :
    columnScan lastPayloadScan (fun _ => []) (false,false) (encodedRows id rows).reverse=
      ((rows.getLast?).getD []).reverse := by
  induction rows using List.reverseRecOn with
  | nil => rfl
  | append_singleton rows x _ =>
    rw [reverseRows_snoc]
    simp only [List.getLast?_concat,Option.getD_some]
    change columnScan lastPayloadScan (fun _ => []) (true,true) (x.reverse.map some++_)=_
    apply lastPayloadScan_body
    cases rows using List.reverseRecOn with
    | nil => exact Or.inl rfl
    | append_singleton ys y =>
      rw [reverseRows_snoc]
      exact Or.inr ⟨_,rfl⟩

private noncomputable def lastPayload_polytime {A : Type} [Fintype A] (a : A) :
    TM2ComputableInPolyTime (encodedRows (id : List A → _)) id (fun rows => (rows.getLast?).getD []) := by
  let R := wordReverse_polytime (none : Option A)
  let F : TM2ComputableInPolyTime (encodedRows (id : List A → _)) id
      (fun xs => (encodedRows id xs).reverse) :=
    {toTM2ComputableAux:=R.toTM2ComputableAux,time:=R.time,outputsFun:=fun xs => R.outputsFun _}
  let G := machineComposition_polytime F
    (columnScanOptional_polytime (false,false) lastPayloadScan (fun _ => none) a) none
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,Option.toList,lastPayloadScan_exact,List.reverse_reverse,id] using G.outputsFun p

private noncomputable def countPayloads {A : Type} [Fintype A] :
    UnaryTapeRoutine (encodedRows (id : List A → _)) :=
  .ofFilter List.length (fun c => if c.isNone then some () else none) (fun rows => by
    induction rows with
    | nil => rfl
    | cons row rows ih =>
      rw [List.length_cons,unaryRationalWord,List.replicate_succ]
      simpa only [encodedRows,id,List.flatMap_cons,List.filterMap_append,List.filterMap_map,Function.comp_def,
        Option.isNone_some,Option.isNone_none,Bool.false_eq_true,ite_false,ite_true,List.filterMap_none,
        List.filterMap_cons,List.filterMap_nil,List.nil_append,List.singleton_append,unaryRationalWord] using congrArg ([()]++·) ih)

private noncomputable def indexLastPayload_polytime {A : Type} [Fintype A] (a : A) :
    TM2ComputableInPolyTime (encodedRows (id : List A → _)) id
      (fun rows => framedRow ((rows.getLast?).getD []) (unaryRationalWord rows.length.pred)) := by
  let F := machineMapOutputLetters_polytime (countPayloads (A := A)).pred.machine
    (Sum.inl : Unit → Unit ⊕ A) () (.inl ())
  let G := machineMapOutputLetters_polytime (lastPayload_polytime a) (Sum.inr : A → Unit ⊕ A) a (.inl ())
  let H := machineCollect_polytime F G none (.inl ())
  exact H

private theorem indexPayloads_exact {A : Type} (xs : List (List A)) :
    ((recordPrefixes xs).tail.map (fun rows =>
      framedRow ((rows.getLast?).getD []) (unaryRationalWord rows.length.pred)))=
      (xs.zipIdx).map (fun r => framedRow r.1 (unaryRationalWord r.2)) := by
  unfold recordPrefixes
  rw [List.range_succ_eq_map]
  apply List.ext_getElem
  · simp only [List.map_cons,List.tail_cons,List.length_map,List.length_range,List.length_zipIdx]
  · intro j hl hr
    simp only [List.map_cons,List.tail_cons,List.map_map,Function.comp_def,List.getElem_map,List.getElem_range,
      List.getElem_zipIdx,Nat.zero_add]
    have hj : j<xs.length := by simpa only [List.length_map,List.length_zipIdx] using hr
    simp only [List.getLast?_take,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,List.getElem?_eq_getElem hj,
      Option.some_or,Option.getD_some,List.length_take,min_eq_left (Nat.succ_le_of_lt hj),Nat.pred_succ]

/-- Number a generated list of rows from zero, adding the index to the
same framed word as the corresponding original payload. -/
noncomputable def machineIndexPayloads_polytime {A : Type} [Fintype A] (a : A) :
    TM2ComputableInPolyTime (encodedRows (id : List A → _)) (encodedRows id)
      (fun xs => xs.zipIdx |>.map (fun r => framedRow r.1 (unaryRationalWord r.2))) := by
  let T := tailRecords_polytime (A := Option A)
  let S : TM2ComputableInPolyTime (encodedRows (encodedRows (id : List A → _)))
      (encodedRows (encodedRows id)) List.tail := by
    refine {toTM2ComputableAux:=T.toTM2ComputableAux,time:=T.time,outputsFun:=?_}
    intro xs
    simpa only [encodedRows,← List.map_tail,List.flatMap_map,id] using
      T.outputsFun (xs.map (encodedRows id))
  let G := machineComposition_polytime (machineRecordPrefixes_polytime (A := A)) S none
  let H := machineComposition_polytime G (machineMapRows_polytime (indexLastPayload_polytime a) none) none
  refine {toTM2ComputableAux:=H.toTM2ComputableAux,time:=H.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,indexPayloads_exact] using H.outputsFun p

end QMA1D

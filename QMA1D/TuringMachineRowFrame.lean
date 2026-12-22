import QMA1D.TuringMachineMapRows
import QMA1D.TuringMachineTaggedMap
import QMA1D.TuringMachineIteration

/-! Copy a common tape frame into every delimited input record. The frame
occurs once in the input and is reused by the same finite machine. -/

namespace QMA1D

open Turing

private inductive RowFrameLetter (A B : Type)
  | frame : B → RowFrameLetter A B
  | row : Option A → RowFrameLetter A B
  | emitted : Option (A ⊕ B) → RowFrameLetter A B

private def rowFrameEquiv (A B : Type) : RowFrameLetter A B ≃ B ⊕ (Option A ⊕ Option (A ⊕ B)) where
  toFun
    | .frame b => .inl b
    | .row a => .inr (.inl a)
    | .emitted a => .inr (.inr a)
  invFun
    | .inl b => .frame b
    | .inr (.inl a) => .row a
    | .inr (.inr a) => .emitted a
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (b|a|x) <;> rfl

private instance {A B : Type} [Fintype A] [Fintype B] : Fintype (RowFrameLetter A B) :=
  Fintype.ofEquiv _ (rowFrameEquiv A B).symm

private structure RowFrameState (A B : Type) where
  frame : List B
  pending : List (List A)
  emitted : List (Option (A ⊕ B))

def framedRow {A B : Type} (frame : List B) (row : List A) : List (A ⊕ B) :=
  row.map Sum.inl++frame.map Sum.inr

private def rowFrameStateWord {A B : Type} (s : RowFrameState A B) : List (RowFrameLetter A B) :=
  s.frame.map .frame++(encodedRows id s.pending).map .row++s.emitted.map .emitted

private def rowFrameNext {A B : Type} (s : RowFrameState A B) : RowFrameState A B :=
  ⟨s.frame,s.pending.tail,s.emitted++encodedRows (framedRow s.frame) [s.pending.headD []]⟩

private def retainLetters {A B : Type} (past : Bool) (x : RowFrameLetter A B) :
    Bool × Option (RowFrameLetter A B) :=
  match x with
  | .row none => (true,if past then some x else none)
  | .row (some _) => (past,if past then some x else none)
  | _ => (past,some x)

private def headLetters {A B : Type} (past : Bool) (x : RowFrameLetter A B) :
    Bool × Option (RowFrameLetter A B) :=
  match x with
  | .row none => (true,none)
  | .row (some a) => (past,if past then none else some (.emitted (some (.inl a))))
  | _ => (past,none)

private noncomputable def forwardScan_polytime {S A B : Type} [Fintype S] [Fintype A] [Fintype B]
    (start : S) (step : S → A → S × Option B) (last : S → Option B) (blank : B) :
    TM2ComputableInPolyTime (fun xs => xs) (fun ys => ys)
      (columnScan step (fun s => (last s).toList) start) := by
  let F := columnScanOptional_polytime start step last blank
  let G := machineComposition_polytime F (wordReverse_polytime blank) blank
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro xs
  simpa only [Function.comp_def,id,List.reverse_reverse] using G.outputsFun xs

private noncomputable def concatTransducers_polytime {A B : Type} [Fintype A] [Fintype B]
    {f g : List A → List B} (F : TM2ComputableInPolyTime (fun x => x) (fun x => x) f)
    (G : TM2ComputableInPolyTime (fun x => x) (fun x => x) g) (a : A) (b : B) :
    TM2ComputableInPolyTime (fun x => x) (fun x => x) (fun x => f x++g x) := by
  let C := machineFanout_polytime F G a b b
  let D := machineComposition_polytime C (wordFilterMap_polytime (fun x : B ⊕ B => some (Sum.elim id id x)) b) (.inl b)
  refine {toTM2ComputableAux:=D.toTM2ComputableAux,time:=D.time,outputsFun:=?_}
  intro xs
  simpa only [Function.comp_def,id,List.filterMap_append,List.filterMap_map,Sum.elim_inl,Sum.elim_inr,List.filterMap_some]
    using D.outputsFun xs

private def keepFrameLetters {A B : Type} (x : RowFrameLetter A B) : Option (RowFrameLetter A B) :=
  match x with
  | .frame b => some (.emitted (some (.inr b)))
  | _ => none

private def frameKeepScan {A B : Type} (x : List (RowFrameLetter A B)) : List (RowFrameLetter A B) :=
  columnScan retainLetters (fun _ => []) false x

private def frameEmitScan {A B : Type} (x : List (RowFrameLetter A B)) : List (RowFrameLetter A B) :=
  (x.filterMap keepFrameLetters)++[.emitted none]

private theorem frameBefore_scan {A B : Type} (frame : List B) (xs : List (RowFrameLetter A B)) :
    columnScan retainLetters (fun _ => []) false (frame.map .frame++xs)=
      frame.map .frame++columnScan retainLetters (fun _ => []) false xs := by
  induction frame with
  | nil => rfl
  | cons a as ih => exact congrArg (List.cons (.frame a)) ih

private theorem frameBefore_head {A B : Type} (frame : List B) (xs : List (RowFrameLetter A B)) :
    columnScan headLetters (fun _ => []) false (frame.map .frame++xs)=
      columnScan headLetters (fun _ => []) false xs := by
  induction frame with
  | nil => rfl
  | cons a as ih => exact ih

private theorem retainAfter_scan {A B : Type} (xs : List (RowFrameLetter A B)) :
    columnScan retainLetters (fun _ => []) true xs=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | frame b => exact congrArg (List.cons (.frame b)) ih
    | emitted b => exact congrArg (List.cons (.emitted b)) ih
    | row a => cases a <;> exact congrArg (List.cons _) ih

private theorem headAfter_scan {A B : Type} (xs : List (RowFrameLetter A B)) :
    columnScan headLetters (fun _ => []) true xs=[] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | frame b => exact ih
    | emitted b => exact ih
    | row a => cases a <;> exact ih

private theorem retainRow_scan {A B : Type} (r : List A) (xs : List (RowFrameLetter A B)) :
    columnScan retainLetters (fun _ => []) false
      (r.map (fun x => .row (some x))++(.row none::xs))=xs := by
  induction r with
  | nil => exact retainAfter_scan xs
  | cons a r ih => exact ih

private theorem headRow_scan {A B : Type} (r : List A) (xs : List (RowFrameLetter A B)) :
    columnScan headLetters (fun _ => []) false
      (r.map (fun x => .row (some x))++(.row none::xs))=
      r.map (fun a => .emitted (some (.inl a))) := by
  induction r with
  | nil => exact headAfter_scan xs
  | cons a r ih => exact congrArg (List.cons (.emitted (some (.inl a)))) ih

private theorem retainEmitted_scan {A B : Type} (xs : List (Option (A ⊕ B))) :
    columnScan retainLetters (fun _ => []) false (xs.map .emitted)=xs.map .emitted := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (List.cons (.emitted a)) ih

private theorem headEmitted_scan {A B : Type} (xs : List (Option (A ⊕ B))) :
    columnScan headLetters (fun _ => []) false (xs.map .emitted)=[] := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact ih

private theorem rowFrameLetters_exact {A B : Type} (s : RowFrameState A B) :
    (rowFrameStateWord s).filterMap keepFrameLetters=s.frame.map (fun b => .emitted (some (.inr b))) := by
  simp only [rowFrameStateWord,List.filterMap_append,List.filterMap_map,Function.comp_def,keepFrameLetters,
    List.filterMap_eq_map',List.filterMap_none,List.append_nil]

private theorem rowFrameNext_exact {A B : Type} (s : RowFrameState A B) :
    frameKeepScan (rowFrameStateWord s)++
      columnScan headLetters (fun _ => []) false (rowFrameStateWord s)++
      frameEmitScan (rowFrameStateWord s)=
        rowFrameStateWord (rowFrameNext s) := by
  obtain ⟨frame,rows,out⟩ := s
  rw [frameEmitScan,rowFrameLetters_exact,frameKeepScan]
  cases rows with
  | nil =>
    simp only [rowFrameStateWord,rowFrameNext,encodedRows,List.flatMap_nil,List.map_nil,List.nil_append,
      frameBefore_scan,frameBefore_head,retainEmitted_scan,headEmitted_scan,List.append_nil,
      List.tail_nil,List.headD_nil,framedRow,List.flatMap_cons,List.map_append,List.map_map,Function.comp_def,List.map_cons,List.append_assoc]
  | cons r rs =>
    have word_eq : rowFrameStateWord (⟨frame,r::rs,out⟩ : RowFrameState A B)=
        frame.map .frame++(r.map (fun x => .row (some x))++(.row none::((encodedRows id rs).map .row++out.map .emitted))) := by
      simp only [rowFrameStateWord,encodedRows,List.flatMap_cons,List.map_append,List.map_map,Function.comp_def,
        List.map_cons,List.append_assoc,List.cons_append,List.nil_append,id]
    rw [word_eq,frameBefore_scan,frameBefore_head,retainRow_scan,headRow_scan]
    simp only [rowFrameStateWord,rowFrameNext,List.tail_cons,List.headD_cons,encodedRows,framedRow,
      List.flatMap_cons,List.flatMap_nil,id,List.append_nil,List.map_append,List.map_map,Function.comp_def,
      List.append_assoc,List.map_cons,List.map_nil]

private noncomputable def rowFrameNext_polytime {A B : Type} [Fintype A] [Fintype B] :
    TM2ComputableInPolyTime (rowFrameStateWord (A := A) (B := B)) rowFrameStateWord rowFrameNext := by
  let z : RowFrameLetter A B := .emitted none
  let F := forwardScan_polytime false (retainLetters (A := A) (B := B)) (fun _ => none) z
  let G := forwardScan_polytime false (headLetters (A := A) (B := B)) (fun _ => none) z
  let I := machineComposition_polytime (wordFilterMap_polytime keepFrameLetters z) (wordAppendOne_polytime z) z
  let J := concatTransducers_polytime (concatTransducers_polytime F G z z) I z z
  refine {toTM2ComputableAux:=J.toTM2ComputableAux,time:=J.time,outputsFun:=?_}
  intro p
  have he := rowFrameNext_exact p
  simp only [frameEmitScan,frameKeepScan] at he
  simpa only [Function.comp_def,Option.toList,he,z] using J.outputsFun (rowFrameStateWord p)

private theorem rowFrameIterate {A B : Type} (s : RowFrameState A B) (j : ℕ) (h : j ≤ s.pending.length) :
    (rowFrameNext^[j]) s=⟨s.frame,s.pending.drop j,
      s.emitted++encodedRows (framedRow s.frame) (s.pending.take j)⟩ := by
  induction j generalizing s with
  | zero => simp [encodedRows]
  | succ j ih =>
    obtain ⟨frame,rows,out⟩ := s
    cases rows with
    | nil => simp at h
    | cons r rs =>
      rw [Function.iterate_succ_apply]
      have h' : j ≤ ((rowFrameNext (⟨frame,r::rs,out⟩ : RowFrameState A B)).pending).length := by simpa [rowFrameNext] using h
      rw [ih _ h']
      simp only [rowFrameNext,List.tail_cons,List.headD_cons,List.drop_succ_cons,List.take_succ_cons,
        encodedRows,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]

private def rowFrameStart {A B : Type} (p : List B × List (List A)) : RowFrameState A B :=
  ⟨p.1,p.2,[]⟩

private def emitFrameCell {A B : Type} : RowFrameLetter A B → Option (Option (A ⊕ B))
  | .emitted a => some a
  | _ => none

private theorem rowFrameOutput_length {A B : Type} (f : List B) (rows : List (List A)) :
    (encodedRows (framedRow f) rows).length=(encodedRows id rows).length+rows.length*f.length := by
  induction rows with
  | nil => simp [encodedRows]
  | cons r rs ih =>
    simp only [encodedRows,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,List.length_nil,
      framedRow,id,Nat.succ_mul] at ih ⊢
    omega

private theorem encodedRows_take_length_le {A : Type} (rs : List (List A)) (j : ℕ) :
    (encodedRows id (rs.take j)).length ≤ (encodedRows id rs).length := by
  have he : encodedRows id rs=encodedRows id (rs.take j)++encodedRows id (rs.drop j) := by
    conv_lhs => rw [← List.take_append_drop j rs]
    simp only [encodedRows,List.flatMap_append]
  rw [he,List.length_append]
  exact Nat.le_add_right .. 

private theorem encodedRows_drop_length_le {A : Type} (rs : List (List A)) (j : ℕ) :
    (encodedRows id (rs.drop j)).length ≤ (encodedRows id rs).length := by
  have he : encodedRows id rs=encodedRows id (rs.take j)++encodedRows id (rs.drop j) := by
    conv_lhs => rw [← List.take_append_drop j rs]
    simp only [encodedRows,List.flatMap_append]
  rw [he,List.length_append]
  exact Nat.le_add_left ..

private theorem rowFrameWidth {A B : Type} (p : List B × List (List A)) (j : ℕ) (h : j ≤ p.2.length) :
    (rowFrameStateWord ((rowFrameNext^[j]) (rowFrameStart p))).length ≤
      ((Polynomial.X+1)^2+2*(Polynomial.X+1) : Polynomial ℕ).eval
        (p.2.length+(rowFrameStateWord (rowFrameStart p)).length) := by
  rw [rowFrameIterate _ _ h]
  let L := p.2.length+p.1.length+(encodedRows id p.2).length
  have hb : (p.2.take j).length*p.1.length≤L*L :=
    Nat.mul_le_mul ((List.length_take_le ..).trans (by dsimp only [L]; omega)) (by dsimp only [L]; omega)
  have ht := encodedRows_take_length_le p.2 j
  have hd := encodedRows_drop_length_le p.2 j
  simp only [rowFrameStateWord,rowFrameStart,List.length_append,List.length_map,List.nil_append,List.map_nil,
    List.length_nil,Nat.add_zero,rowFrameOutput_length,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,pow_two]
  rw [show p.2.length+(p.1.length+(encodedRows id p.2).length)=L by dsimp only [L]; omega]
  have hL : L*L ≤ (L+1)*(L+1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  dsimp only [L] at *
  omega

def rowFrameEncoding {A B : Type} (p : List B × List (List A)) : List (Option (RowFrameLetter A B)) :=
  List.replicate p.2.length none++(rowFrameStateWord (rowFrameStart p)).map some

/-- Copy the same frame onto each input row, using polynomial time in the
single copy of the frame and the delimited input rows. -/
noncomputable def machineRowFrame_polytime {A B : Type} [Fintype A] [Fintype B] :
    TM2ComputableInPolyTime (rowFrameEncoding (A := A) (B := B)) (encodedRows id)
      (fun p => p.2.map (framedRow p.1)) := by
  let z : RowFrameLetter A B := .emitted none
  let F := machineEncodedIteration_polytime (rowFrameNext_polytime (A := A) (B := B)) z
    (fun p : List B × List (List A) => p.2.length) rowFrameStart ((Polynomial.X+1)^2+2*(Polynomial.X+1)) rowFrameWidth
  let C := wordFilterMap_polytime (emitFrameCell (A := A) (B := B)) none
  let D : TM2ComputableInPolyTime rowFrameStateWord (fun xs => xs)
      (fun p : RowFrameState A B => (rowFrameStateWord p).filterMap emitFrameCell) :=
    {toTM2ComputableAux:=C.toTM2ComputableAux,time:=C.time,outputsFun:=fun p => C.outputsFun (rowFrameStateWord p)}
  let G := machineComposition_polytime F D z
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  have h := G.outputsFun p
  have he : (rowFrameStateWord ((rowFrameNext^[p.2.length]) (rowFrameStart p))).filterMap emitFrameCell=
      encodedRows id (p.2.map (framedRow p.1)) := by
    rw [rowFrameIterate (rowFrameStart p) p.2.length (by exact le_rfl)]
    simp only [rowFrameStateWord,rowFrameStart,List.drop_length,List.take_length,List.nil_append,
      List.filterMap_append,List.filterMap_map,Function.comp_def,emitFrameCell,List.filterMap_none,List.filterMap_some,
      encodedRows,List.flatMap_map,id]
  simpa only [Function.comp_def,he,rowFrameEncoding] using h

def rowFrameTaggedEncoding {A B : Type} (p : List B × List (List A)) : List (B ⊕ Option A) :=
  p.1.map Sum.inl++(encodedRows id p.2).map Sum.inr

private def frameStateCell {A B : Type} : B ⊕ Option A → Option (RowFrameLetter A B)
  | .inl b => some (.frame b)
  | .inr a => some (.row a)

private def frameFuelCell {A B : Type} : B ⊕ Option A → Option (Option (RowFrameLetter A B))
  | .inr none => some none
  | _ => none

private theorem frameFuel_exact {A B : Type} (rows : List (List A)) :
    ((encodedRows id rows).map (Sum.inr : Option A → B ⊕ Option A)).filterMap frameFuelCell=
      List.replicate rows.length (none : Option (RowFrameLetter A B)) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have h : ((r.map some).map (Sum.inr : Option A → B ⊕ Option A)).filterMap frameFuelCell=
        ([] : List (Option (RowFrameLetter A B))) := by
      simp only [List.map_map,List.filterMap_map,Function.comp_def,frameFuelCell,List.filterMap_none]
    have he : encodedRows id (r::rs)=r.map some++[none]++encodedRows id rs := by
      simp only [encodedRows,List.flatMap_cons,id,List.append_assoc]
    rw [he,List.map_append,List.map_append,List.filterMap_append,List.filterMap_append,h,ih]
    simp only [List.nil_append,List.map_cons,List.map_nil,List.filterMap_cons,frameFuelCell,List.filterMap_nil,
      List.singleton_append,List.length_cons,List.replicate_succ]

private theorem rowFrameTagged_exact {A B : Type} (p : List B × List (List A)) :
   ((rowFrameTaggedEncoding p).filterMap frameFuelCell)++
     ((rowFrameTaggedEncoding p).map frameStateCell)=rowFrameEncoding p := by
  have he : (p.1.map (Sum.inl : B → B ⊕ Option A)).filterMap frameFuelCell=
      ([] : List (Option (RowFrameLetter A B))) := by
    simp only [List.filterMap_map,Function.comp_def,frameFuelCell,List.filterMap_none]
  simp only [rowFrameTaggedEncoding,rowFrameEncoding,List.filterMap_append,he,List.nil_append,frameFuel_exact,
    rowFrameStateWord,rowFrameStart,List.map_nil,List.append_nil,List.map_append,List.map_map,Function.comp_def,frameStateCell]

/-- Add unary loop fuel by counting row delimiters. -/
noncomputable def rowFramePrepare_polytime {A B : Type} [Fintype A] [Fintype B] (blank : B) :
    TM2ComputableInPolyTime (rowFrameTaggedEncoding (A := A) (B := B)) rowFrameEncoding id := by
  let F := wordFilterMap_polytime (frameFuelCell (A := A) (B := B)) none
  let G := wordFilterMap_polytime (fun x => some (frameStateCell (A := A) (B := B) x)) none
  let H := concatTransducers_polytime F G (.inl blank) none
  refine {toTM2ComputableAux:=H.toTM2ComputableAux,time:=H.time,outputsFun:=?_}
  intro p
  simpa only [List.filterMap_eq_map',id,rowFrameTagged_exact] using H.outputsFun (rowFrameTaggedEncoding p)

/-- Copy a shared header into each row without requiring loop fuel on input. -/
noncomputable def machineRowFrameTagged_polytime {A B : Type} [Fintype A] [Fintype B] (blank : B) :
    TM2ComputableInPolyTime (rowFrameTaggedEncoding (A := A) (B := B)) (encodedRows id)
      (fun p => p.2.map (framedRow p.1)) :=
  machineComposition_polytime (rowFramePrepare_polytime blank) machineRowFrame_polytime none

private abbrev OffsetLetter := Bool ⊕ Option Unit
private abbrev OffsetState := ℕ × ℕ × List (Option Unit)

private def offsetStateWord (s : OffsetState) : List OffsetLetter :=
  List.replicate s.1 (.inl true)++List.replicate s.2.1 (.inl false)++s.2.2.map Sum.inr

def unaryOffsetRows (w n : ℕ) : List (List Unit) :=
  (List.range n).map (fun i => List.replicate (i*w) ())

private def offsetNext (s : OffsetState) : OffsetState :=
  (s.1,s.2.1+s.1,s.2.2++List.replicate s.2.1 (some ())++[none])

private def offsetKeepField : OffsetLetter → Option OffsetLetter
  | .inl b => some (.inl b)
  | .inr _ => none

private def offsetAdvance : OffsetLetter → Option OffsetLetter
  | .inl true => some (.inl false)
  | _ => none

private def offsetKeepOutput : OffsetLetter → Option OffsetLetter
  | .inr a => some (.inr a)
  | _ => none

private def offsetEmit : OffsetLetter → Option OffsetLetter
  | .inl false => some (.inr (some ()))
  | _ => none

private theorem offsetFilter_replicate {A B : Type} (f : A → Option B) (a : A) (n : ℕ) :
    (List.replicate n a).filterMap f=
      match f a with | none => [] | some y => List.replicate n y := by
  induction n with
  | zero => cases f a <;> rfl
  | succ n ih => cases h : f a <;> simp [List.replicate_succ,List.filterMap_cons,ih,h]

private theorem offsetNext_exact (s : OffsetState) :
    ((offsetStateWord s).filterMap offsetKeepField++(offsetStateWord s).filterMap offsetAdvance)++
        ((offsetStateWord s).filterMap offsetKeepOutput++(offsetStateWord s).filterMap offsetEmit)++[.inr none]=
      offsetStateWord (offsetNext s) := by
  simp only [offsetStateWord,offsetNext,List.filterMap_append,List.filterMap_map,Function.comp_def,offsetFilter_replicate,
    offsetKeepField,offsetAdvance,offsetKeepOutput,offsetEmit,List.filterMap_none,List.filterMap_eq_map',
    List.nil_append,List.append_nil,List.append_assoc,List.map_append,List.map_replicate,List.map_cons,List.map_nil,
    List.replicate_add]

private noncomputable def offsetNext_polytime : TM2ComputableInPolyTime offsetStateWord offsetStateWord offsetNext := by
  let z : OffsetLetter := .inr none
  let F (f : OffsetLetter → Option OffsetLetter) := wordFilterMap_polytime f z
  let C := concatTransducers_polytime (concatTransducers_polytime (F offsetKeepField) (F offsetAdvance) z z)
    (concatTransducers_polytime (F offsetKeepOutput) (F offsetEmit) z z) z z
  let D := machineComposition_polytime C (wordAppendOne_polytime z) z
  refine {toTM2ComputableAux:=D.toTM2ComputableAux,time:=D.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,offsetNext_exact,z] using D.outputsFun (offsetStateWord p)

private def offsetStart (p : ℕ × ℕ) : OffsetState := (p.1,0,[])

private theorem offsetIterate (w n : ℕ) :
    (offsetNext^[n]) (offsetStart (w,0))=(w,n*w,encodedRows id (unaryOffsetRows w n)) := by
  induction n with
  | zero => simp [offsetStart,encodedRows,unaryOffsetRows]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    simp only [offsetNext,unaryOffsetRows,List.range_succ,List.map_append,List.map_cons,List.map_nil,
      encodedRows,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_replicate,id,Nat.succ_mul,List.append_assoc]

private theorem offsetRows_length_le (w n : ℕ) :
    (encodedRows id (unaryOffsetRows w n)).length≤n*(n*w+1) := by
  induction n with
  | zero => simp [encodedRows,unaryOffsetRows]
  | succ n ih =>
    simp only [unaryOffsetRows,List.range_succ,List.map_append,List.map_cons,List.map_nil,encodedRows,List.flatMap_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,id,List.length_append,List.length_map,List.length_replicate,
      List.length_cons,List.length_nil,Nat.succ_mul]
    change (encodedRows id (unaryOffsetRows w n)).length+(n*w+1)≤n*(n*w+w+1)+(n*w+w+1)
    have h : n*(n*w+1)≤n*(n*w+w+1) := Nat.mul_le_mul_left n (by omega)
    omega

private theorem offsetWidth (p : ℕ × ℕ) (j : ℕ) (h : j≤p.2) :
    (offsetStateWord ((offsetNext^[j]) (offsetStart p))).length≤
      ((Polynomial.X+2)^3+3*(Polynomial.X+2)^2 : Polynomial ℕ).eval (p.2+(offsetStateWord (offsetStart p)).length) := by
  have he : offsetStart p=offsetStart (p.1,0) := rfl
  rw [he,offsetIterate p.1 j]
  let L := p.2+p.1+2
  have ha : j≤L := h.trans (by dsimp only [L]; omega)
  have hb : p.1≤L := by dsimp only [L]; omega
  have hc : j*p.1≤L*L := Nat.mul_le_mul ha hb
  have hd : j*(j*p.1+1)≤L*(L*L+1) := Nat.mul_le_mul ha (Nat.add_le_add_right hc 1)
  have hf := offsetRows_length_le p.1 j
  simp only [offsetStateWord,offsetStart,List.length_append,List.length_replicate,List.length_map,List.length_nil,
    Nat.add_zero,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_ofNat]
  change p.1+j*p.1+(encodedRows id (unaryOffsetRows p.1 j)).length≤L^3+3*L^2
  have hg : L≤L*L := by
    conv_lhs => rw [← Nat.mul_one L]
    exact Nat.mul_le_mul_left L (by dsimp only [L]; omega)
  simp only [Nat.mul_add,Nat.mul_one] at hd hf
  rw [pow_succ,pow_two,Nat.mul_comm (L*L) L]
  omega

def unaryOffsetEncoding (p : ℕ × ℕ) : List (Option OffsetLetter) :=
  List.replicate p.2 none++List.replicate p.1 (some (.inl true))

/-- Compute the offsets `0, w, 2*w, ...` using one unary width and one unary
replica count. -/
noncomputable def unaryOffsetRows_polytime :
    TM2ComputableInPolyTime unaryOffsetEncoding (encodedRows id) (fun p => unaryOffsetRows p.1 p.2) := by
  let z : OffsetLetter := .inr none
  let F := machineEncodedIteration_polytime offsetNext_polytime z Prod.snd offsetStart
    ((Polynomial.X+2)^3+3*(Polynomial.X+2)^2) offsetWidth
  let cell : OffsetLetter → Option (Option Unit) := Sum.elim (fun _ => none) some
  let G := wordFilterMap_polytime cell none
  let H : TM2ComputableInPolyTime offsetStateWord (fun xs => xs)
      (fun p => (offsetStateWord p).filterMap cell) :=
    {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=fun p => G.outputsFun (offsetStateWord p)}
  let J := machineComposition_polytime F H z
  refine {toTM2ComputableAux:=J.toTM2ComputableAux,time:=J.time,outputsFun:=?_}
  intro p
  have he : (offsetStateWord ((offsetNext^[p.2]) (offsetStart p))).filterMap cell=
      encodedRows id (unaryOffsetRows p.1 p.2) := by
    rw [show offsetStart p=offsetStart (p.1,0) from rfl,offsetIterate]
    simp only [offsetStateWord,List.filterMap_append,List.filterMap_map,Function.comp_def,offsetFilter_replicate,
      cell,Sum.elim_inl,Sum.elim_inr,List.filterMap_some,List.nil_append]
  have hi : List.replicate p.2 (none : Option OffsetLetter)++(offsetStateWord (offsetStart p)).map some=unaryOffsetEncoding p := by
    simp only [offsetStart,offsetStateWord,unaryOffsetEncoding,List.replicate_zero,List.map_nil,List.append_nil,List.map_replicate]
  simpa only [Function.comp_def,he,hi] using J.outputsFun p

private def offsetProductCell : OffsetLetter → Option Unit
  | .inl false => some ()
  | _ => none

/-- Multiply unary numbers using unary iteration and return the product as a
unary word. The machine reads both factors from the input tape. -/
noncomputable def unaryMultiply_polytime :
    TM2ComputableInPolyTime unaryOffsetEncoding (fun n => List.replicate n ()) (fun p => p.2*p.1) := by
  let z : OffsetLetter := .inr none
  let F := machineEncodedIteration_polytime offsetNext_polytime z Prod.snd offsetStart
    ((Polynomial.X+2)^3+3*(Polynomial.X+2)^2) offsetWidth
  let G := wordFilterMap_polytime offsetProductCell ()
  let H : TM2ComputableInPolyTime offsetStateWord (fun xs => xs)
      (fun p => (offsetStateWord p).filterMap offsetProductCell) :=
    {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=fun p => G.outputsFun (offsetStateWord p)}
  let J := machineComposition_polytime F H z
  refine {toTM2ComputableAux:=J.toTM2ComputableAux,time:=J.time,outputsFun:=?_}
  intro p
  have he : (offsetStateWord ((offsetNext^[p.2]) (offsetStart p))).filterMap offsetProductCell=
      List.replicate (p.2*p.1) () := by
    rw [show offsetStart p=offsetStart (p.1,0) from rfl,offsetIterate]
    simp only [offsetStateWord,List.filterMap_append,List.filterMap_map,Function.comp_def,offsetFilter_replicate,
      offsetProductCell,List.filterMap_none,List.nil_append,List.append_nil]
  have hi : List.replicate p.2 (none : Option OffsetLetter)++(offsetStateWord (offsetStart p)).map some=unaryOffsetEncoding p := by
    simp only [offsetStart,offsetStateWord,unaryOffsetEncoding,List.replicate_zero,List.map_nil,List.append_nil,List.map_replicate]
  simpa only [Function.comp_def,he,hi] using J.outputsFun p

inductive UnaryArithmetic where
  | input
  | constant (n : ℕ)
  | add (a b : UnaryArithmetic)
  | mul (a b : UnaryArithmetic)

def UnaryArithmetic.eval (x : ℕ) : UnaryArithmetic → ℕ
  | .input => x
  | .constant n => n
  | .add a b => a.eval x+b.eval x
  | .mul a b => a.eval x*b.eval x

def unaryArithmeticWord (n : ℕ) : List Unit := List.replicate n ()

private noncomputable def constantWord_polytime (n : ℕ) :
    TM2ComputableInPolyTime (fun xs : List Unit => xs) (fun ys => ys) (fun _ => unaryArithmeticWord n) := by
  induction n with
  | zero =>
    let F := wordFilterMap_polytime (fun _ : Unit => (none : Option Unit)) ()
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro xs
    simpa only [unaryArithmeticWord,List.replicate_zero,List.filterMap_none] using F.outputsFun xs
  | succ n ih =>
    let G := machineComposition_polytime ih (wordAppendOne_polytime ()) ()
    refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
    intro xs
    simpa only [Function.comp_def,unaryArithmeticWord,List.replicate_succ',List.singleton_append] using G.outputsFun xs

/-- Each fixed unary arithmetic expression has a finite tape evaluator. -/
noncomputable def unaryArithmetic_polytime (e : UnaryArithmetic) :
    TM2ComputableInPolyTime unaryArithmeticWord unaryArithmeticWord (fun n => e.eval n) := by
  induction e with
  | input =>
    let F := wordFilterMap_polytime (some : Unit → Option Unit) ()
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro n
    simpa only [UnaryArithmetic.eval,List.filterMap_some] using F.outputsFun (unaryArithmeticWord n)
  | constant k =>
    let F := constantWord_polytime k
    exact {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=fun n => F.outputsFun (unaryArithmeticWord n)}
  | add a b ha hb =>
    let F := machineEncodedFanout_polytime ha hb () () ()
    let G := machineComposition_polytime F (wordFilterMap_polytime (fun _ : Unit ⊕ Unit => some ()) ()) (.inl ())
    refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
    intro n
    simpa only [Function.comp_def,UnaryArithmetic.eval,unaryArithmeticWord,List.replicate_add,List.map_replicate,
      List.filterMap_append,offsetFilter_replicate] using G.outputsFun n
  | mul a b ha hb =>
    let F := machineEncodedFanout_polytime ha hb () () ()
    let f : Unit ⊕ Unit → Option (Option OffsetLetter) := Sum.elim (fun _ => some none) (fun _ => some (some (.inl true)))
    let G := machineComposition_polytime F (wordFilterMap_polytime f none) (.inl ())
    let H : TM2ComputableInPolyTime unaryArithmeticWord unaryOffsetEncoding (fun n => (b.eval n,a.eval n)) := by
      refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
      intro n
      simpa only [Function.comp_def,f,Sum.elim_inl,Sum.elim_inr,unaryArithmeticWord,unaryOffsetEncoding,List.map_replicate,
        List.filterMap_append,offsetFilter_replicate] using G.outputsFun n
    let J := machineComposition_polytime H unaryMultiply_polytime none
    exact J

end QMA1D

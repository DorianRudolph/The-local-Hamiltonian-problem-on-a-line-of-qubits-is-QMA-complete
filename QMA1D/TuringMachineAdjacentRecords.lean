import QMA1D.TuringMachineRowFrame
import QMA1D.TuringMachineTaggedMap

/-! Pair consecutive equal-width records on a delimited tape. -/

namespace QMA1D

open Turing

private inductive EndpointScan
  | start | skip | keep
  deriving DecidableEq

private instance : Fintype EndpointScan :=
  ⟨{.start,.skip,.keep},by intro x; cases x <;> decide⟩

private def skipFrontRecord {A : Type} (s : EndpointScan) (x : Option A) :
    EndpointScan × Option (Option A) :=
  match s with
  | .keep => (.keep,some x)
  | _ => (if x.isNone then .keep else .skip,none)

private def skipBackRecord {A : Type} (s : EndpointScan) (x : Option A) :
    EndpointScan × Option (Option A) :=
  match s with
  | .start => (.skip,none)
  | .keep => (.keep,some x)
  | .skip => if x.isNone then (.keep,some x) else (.skip,none)

private theorem skipFrontRecord_keep {A : Type} (xs : List (Option A)) :
    columnScan skipFrontRecord (fun _ => []) .keep xs=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (x::·) ih

private theorem skipBackRecord_keep {A : Type} (xs : List (Option A)) :
    columnScan skipBackRecord (fun _ => []) .keep xs=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (x::·) ih

private theorem tailRecord_exact {A : Type} (rows : List (List A)) :
    columnScan skipFrontRecord (fun _ => []) .skip (encodedRows id rows)=encodedRows id rows.tail := by
  have hh (r : List A) (t : List (Option A)) :
      columnScan skipFrontRecord (fun _ => []) .skip (r.map some++none::t)=t := by
    induction r with
    | nil => exact skipFrontRecord_keep t
    | cons x xs ih => exact ih
  cases rows with
  | nil => rfl
  | cons x xs =>
    have h : encodedRows id (x::xs)=x.map some++(none::encodedRows id xs) := by
      simp only [encodedRows,List.flatMap_cons,id,List.append_assoc,List.singleton_append]
    rw [h]
    exact hh x _

private theorem firstRecords_exact {A : Type} (rows : List (List A)) :
    columnScan skipBackRecord (fun _ => []) .start (encodedRows id rows).reverse=
      (encodedRows id rows.dropLast).reverse := by
  have hFront (r : List A) (t : List (Option A))
      (h : t=[] ∨ ∃ ts, t=none::ts) :
      columnScan skipBackRecord (fun _ => []) .skip (r.map some++t)=t := by
    induction r with
    | nil =>
      rcases h with rfl|⟨ts,rfl⟩
      · rfl
      · exact congrArg (none::·) (skipBackRecord_keep ts)
    | cons a r ih => exact ih
  have hs (xs : List (List A)) :
      (encodedRows id xs).reverse=[] ∨ ∃ ts, (encodedRows id xs).reverse=none::ts := by
    induction xs using List.reverseRecOn with
    | nil => exact Or.inl rfl
    | append_singleton ys y _ =>
      refine Or.inr ⟨y.reverse.map some++(encodedRows id ys).reverse,?_⟩
      simp only [encodedRows,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,List.map_reverse,List.cons_append,id]
  induction rows using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x _ =>
    have he : (encodedRows id (xs++[x])).reverse=none::(x.reverse.map some++(encodedRows id xs).reverse) := by
      simp only [encodedRows,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.reverse_append,
        List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,List.cons_append,List.map_reverse,List.append_assoc,id]
    rw [he,List.dropLast_append_of_ne_nil (by simp),List.dropLast_singleton,List.append_nil]
    exact hFront _ _ (hs xs)

private noncomputable def headRecords_polytime {A : Type} [Fintype A] :
    TM2ComputableInPolyTime (encodedRows (id : List A → _)) (encodedRows id) List.dropLast := by
  let F := machineComposition_polytime (wordReverse_polytime (none : Option A))
    (columnScanOptional_polytime .start skipBackRecord (fun _ => none) none) none
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,Option.toList,firstRecords_exact,List.reverse_reverse] using F.outputsFun (encodedRows id p)

noncomputable def tailRecords_polytime {A : Type} [Fintype A] :
    TM2ComputableInPolyTime (encodedRows (id : List A → _)) (encodedRows id) List.tail := by
  let F := machineComposition_polytime (columnScanOptional_polytime .skip skipFrontRecord (fun _ => none) none)
    (wordReverse_polytime (none : Option A)) none
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,Option.toList,List.reverse_reverse,tailRecord_exact] using F.outputsFun (encodedRows id p)

private def pairRecordCells {A : Type} (p : Option A × Option A) : Option (A × A) :=
  match p with
  | (some a,some b) => some (a,b)
  | _ => none

private theorem zipRecordCells {A : Type} (n : ℕ) (xs ys : List (List A))
    (hx : ∀ s ∈ xs, s.length=n) (hy : ∀ s ∈ ys, s.length=n) :
    ((encodedRows id xs).zip (encodedRows id ys)).map pairRecordCells=
      encodedRows id (List.zipWith List.zip xs ys) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [List.zip_nil_right,List.map_nil,List.zipWith_nil_right,encodedRows,List.flatMap_nil]
    | cons y ys =>
      have hxy := (hx x (List.mem_cons_self ..)).trans (hy y (List.mem_cons_self ..)).symm
      have hh : (x.map some++[none]).length=(y.map some++[none]).length := by simp [hxy]
      have hp : (((x.map some++[none]).zip (y.map some++[none])).map pairRecordCells)=
          (x.zip y).map some++[none] := by
        rw [List.zip_append (by simp [hxy]),List.map_append]
        congr 1
        exact (by simp [List.zipWith_map,List.zip,List.map_zipWith,Function.comp_def,pairRecordCells])
      have h := ih ys (fun s hs => hx s (List.mem_cons_of_mem _ hs)) (fun s hs => hy s (List.mem_cons_of_mem _ hs))
      change (((x.map some++[none])++encodedRows id xs).zip
        ((y.map some++[none])++encodedRows id ys)).map _=(x.zip y).map some++[none]++encodedRows id (List.zipWith List.zip xs ys)
      rw [List.zip_append hh,List.map_append,hp,h]

structure EqualWidthRecords (A : Type) where
  rows : List (List A)
  width : ℕ
  exactWidth : ∀ s∈rows, s.length=width

def adjacentRecords {A : Type} (xs : List (List A)) : List (List (A × A)) :=
  List.zipWith List.zip xs.dropLast xs.tail

private theorem encodedEqualLength {A : Type} (xs : List (List A)) (n : ℕ) (h : ∀ s∈xs, s.length=n) :
    (encodedRows id xs).length=xs.length*(n+1) := by
  induction xs with
  | nil => simp [encodedRows]
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have h' := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    simp only [encodedRows,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,List.length_nil,id,hx]
    change n+1+(encodedRows id xs).length=(xs.length+1)*(n+1)
    rw [h',Nat.succ_mul,Nat.add_comm]

/-- For every pair of consecutive fixed-width rows, emit their aligned
cell pairs as a new delimited record. The width is absent from the tape. -/
noncomputable def adjacentRecords_polytime {A : Type} [Fintype A] :
    TM2ComputableInPolyTime (fun xs : EqualWidthRecords A => encodedRows id xs.rows)
      (encodedRows id) (fun xs => adjacentRecords xs.rows) := by
  let F := machineEncodedFanout_polytime (headRecords_polytime (A := A)) tailRecords_polytime none none none
  let G := machineComposition_polytime F (taggedZip_polytime (none : Option A) (none : Option A)) (.inl none)
  let H := machineMapOutputLetters_polytime G pairRecordCells (none,none) none
  refine {toTM2ComputableAux:=H.toTM2ComputableAux,time:=H.time,outputsFun:=?_}
  intro p
  let hd := encodedRows id p.rows.dropLast
  let tl := encodedRows id p.rows.tail
  have hD (s : List A) (hs : s∈p.rows.dropLast) : s.length=p.width := p.exactWidth s (List.dropLast_subset _ hs)
  have hT (s : List A) (hs : s∈p.rows.tail) : s.length=p.width := p.exactWidth s (List.tail_subset _ hs)
  have hL : hd.length=tl.length := by
    simp only [hd,tl,encodedEqualLength _ _ hD,encodedEqualLength _ _ hT,List.length_dropLast,List.length_tail]
  have hZ : taggedZip (hd.map Sum.inl++tl.map Sum.inr)=hd.zip tl := by
    rw [taggedZip,taggedLeft_concat,taggedRight_concat]
    change (List.zipWith Prod.mk hd.reverse tl.reverse).reverse=_
    rw [← List.reverse_zipWith hL,List.reverse_reverse]
    rfl
  have h := H.outputsFun p.rows
  simp only [Function.comp_def] at h
  change TM2OutputsInTime H.tm _ (some (((taggedZip (hd.map Sum.inl++tl.map Sum.inr)).map pairRecordCells).map _)) _ at h
  rw [hZ,zipRecordCells p.width _ _ hD hT] at h
  exact h

end QMA1D

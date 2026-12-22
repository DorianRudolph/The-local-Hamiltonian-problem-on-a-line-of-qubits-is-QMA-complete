import QMA1D.UnaryTapeArithmetic
import QMA1D.CircuitTemplateAddressMachine

/-! Generate addressed instructions and indexed rows from unary fields. -/

namespace QMA1D

open Turing

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

noncomputable def machineLiteralWord_polytime {X A B : Type} [Fintype A] [Fintype B]
    {encoding : X → List A} (_a : A) (b : B) (word : List B) :
    TM2ComputableInPolyTime encoding id (fun _ => word) := by
  induction word with
  | nil =>
    let F := wordFilterMap_polytime (fun _ : A => none) b
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    simpa only [List.filterMap_none,id] using F.outputsFun (encoding p)
  | cons x xs ih =>
    let F := machineComposition_polytime ih (wordReverse_polytime b) b
    let G := machineComposition_polytime F (wordAppendOne_polytime x) b
    let H := machineComposition_polytime G (wordReverse_polytime b) b
    refine {toTM2ComputableAux:=H.toTM2ComputableAux,time:=H.time,outputsFun:=?_}
    intro p
    simpa only [Function.comp_def,id,List.reverse_append,List.reverse_singleton,List.reverse_reverse,
      List.singleton_append] using H.outputsFun p

/-- Attach the computed shared fields to each unary index in range. -/
noncomputable def unaryIndexedRows_polytime {X A B : Type} [Fintype A] [Fintype B]
    {encoding : X → List A} {header : X → List B} (a : A) (b : B)
    (H : TM2ComputableInPolyTime encoding id header) (count : UnaryTapeRoutine encoding) :
    TM2ComputableInPolyTime encoding (encodedRows id)
      (fun p => (List.range (count.value p)).map
        (fun i => framedRow (header p) (unaryRationalWord i))) := by
  let C := unaryAddressInputOn a (UnaryTapeRoutine.constant (encoding := encoding) 1).machine count.machine
  let F := machineComposition_polytime C unaryOffsetRows_polytime none
  let G := machineEncodedFanout_polytime H F a b none
  let E : TM2ComputableInPolyTime encoding rowFrameTaggedEncoding
      (fun p => (header p,unaryOffsetRows 1 (count.value p))) :=
    {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=G.outputsFun}
  let R := machineComposition_polytime E (machineRowFrameTagged_polytime b) (.inl b)
  refine {toTM2ComputableAux:=R.toTM2ComputableAux,time:=R.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,unaryOffsetRows,Nat.mul_one,unaryRationalWord,List.map_map]
    using R.outputsFun p

private theorem flattenWordRows {B : Type} (rows : List (List B)) :
    (encodedRows id rows).filterMap id=rows.flatten := by
  induction rows with
  | nil => rfl
  | cons ys rows ih =>
    simp only [encodedRows,List.flatMap_cons,List.filterMap_append,List.filterMap_map,Function.comp_def,
      id,List.filterMap_some,List.filterMap_cons,List.filterMap_nil,List.append_nil,List.flatten_cons] at ih ⊢
    rw [ih]

/-- Remove the outer row delimiters and concatenate the payload words. -/
noncomputable def machineFlattenWordRows_polytime {B : Type} [Fintype B] (blank : B) :
    TM2ComputableInPolyTime (encodedRows (id : List B → _)) id (List.flatten : List (List B) → _) := by
  let F := wordFilterMap_polytime (id : Option B → _) blank
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have h := F.outputsFun (encodedRows id p)
  rw [flattenWordRows] at h
  exact h

private noncomputable def unaryLaneOn {X A Tag : Type} [Fintype A] [Fintype Tag] {encoding : X → List A}
    (T : UnaryTapeRoutine encoding) (lane : Option (Fin 4)) :
    TM2ComputableInPolyTime encoding id
      (fun p => List.replicate (T.value p) (.inr lane : Tag ⊕ Option (Fin 4))) := by
  let F := machineMapOutputLetters_polytime T.machine (fun _ => (.inr lane : Tag ⊕ Option (Fin 4))) () (.inr none)
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  simpa only [unaryRationalWord,List.map_replicate,id] using F.outputsFun p

private theorem templateWord_min {Tag : Type} (w : ℕ) (tag : Tag) (r : Fin 4 → ℕ) :
    circuitTemplateWord w tag (fun j => min (r j) w)=circuitTemplateWord w tag r := by
  unfold circuitTemplateWord
  congr 2
  apply congrArg List.reverse
  apply List.map_congr_left
  intro i hi
  have h : i<w := List.mem_range.mp hi
  congr 1
  funext j
  simp only [lt_min_iff,h,and_true]

/-- Compute the aligned template columns from unary address routines.
Addresses above the width have the same columns as the width itself. -/
noncomputable def circuitTemplateWordOn_polytime {X A Tag : Type} [Fintype A] [Fintype Tag]
    {encoding : X → List A} (a : A) (tag : Tag) (width : UnaryTapeRoutine encoding)
    (roles : Fin 4 → UnaryTapeRoutine encoding) :
    TM2ComputableInPolyTime encoding id
      (fun p => circuitTemplateWord (width.value p) tag (fun j => (roles j).value p)) := by
  let z : Tag ⊕ Option (Fin 4) := .inr none
  let safe (j : Fin 4) := (roles j).sub a ((roles j).sub a width)
  have he (j : Fin 4) (p : X) : (safe j).value p=min ((roles j).value p) (width.value p) := by
    simp only [safe,UnaryTapeRoutine.sub_value]
    omega
  let P (p : X) : CircuitTemplateInput Tag :=
    ⟨tag,width.value p,fun j => (safe j).value p,fun j => (he j p).trans_le (min_le_right _ _)⟩
  let T := machineLiteralWord_polytime (encoding := encoding) a z [.inl tag]
  let R3 := unaryLaneOn (Tag := Tag) (safe 3) (some 3)
  let R2 := machineCollect_polytime (unaryLaneOn (safe 2) (some 2)) R3 a z
  let R1 := machineCollect_polytime (unaryLaneOn (safe 1) (some 1)) R2 a z
  let R0 := machineCollect_polytime (unaryLaneOn (safe 0) (some 0)) R1 a z
  let S := machineCollect_polytime (unaryLaneOn width none) R0 a z
  let F := machineCollect_polytime T S a z
  let G : TM2ComputableInPolyTime encoding circuitTemplateAddressTape P := by
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    have h1 : (0 : Fin 3).succ=(1 : Fin 4) := rfl
    have h2 : (0 : Fin 2).succ.succ=(2 : Fin 4) := rfl
    have h3 : (0 : Fin 1).succ.succ.succ=(3 : Fin 4) := rfl
    simpa only [id,P,circuitTemplateAddressTape,h1,h2,h3,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,
      List.flatten_nil,List.append_nil,List.singleton_append,List.cons_append,List.nil_append] using F.outputsFun p
  let H := machineComposition_polytime G circuitTemplateAddress_polytime z
  refine {toTM2ComputableAux:=H.toTM2ComputableAux,time:=H.time,outputsFun:=?_}
  intro p
  have h := H.outputsFun p
  have hp : circuitTemplateInputWord (P p)=
      circuitTemplateWord (width.value p) tag (fun j => (roles j).value p) := by
    change circuitTemplateWord (width.value p) tag (fun j => (safe j).value p)=_
    simp only [he,templateWord_min]
  simpa only [Function.comp_def,id,hp] using h

/-- Compute one delimited instruction record from its width and address fields. -/
noncomputable def circuitTemplateRowOn_polytime {X A Tag : Type} [Fintype A] [Fintype Tag]
    {enc : X → List A} (a : A) (tag : Tag) (w : UnaryTapeRoutine enc) (roles : Fin 4 → UnaryTapeRoutine enc) :
    TM2ComputableInPolyTime enc id
      (fun p => (circuitTemplateWord (w.value p) tag (fun j => (roles j).value p)).map some ++ [none]) := by
  let F := machineMapOutputLetters_polytime (circuitTemplateWordOn_polytime a tag w roles)
    some (.inr none) none
  let G := wordAppendOne_polytime (none : Option (CircuitTemplateLetter Tag))
  let H : TM2ComputableInPolyTime (fun xs : List (CircuitTemplateLetter Tag) => xs.map some) id
      (fun xs => xs.map some++[none]) :=
    {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=fun xs => G.outputsFun (xs.map some)}
  let K := machineComposition_polytime F H (none : Option (CircuitTemplateLetter Tag))
  exact K

end QMA1D

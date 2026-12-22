import QMA1D.TuringMachineRowFrame

/-! Extract a fixed-index payload from a delimited record word. -/

namespace QMA1D

open Turing

private def recordSelectStep {A : Type} {k : ℕ} (state : Fin (k+2)) (x : Option A) :
    Fin (k+2) × Option A :=
  match x with
  | none => (⟨min (state.val+1) (k+1),by omega⟩,none)
  | some a => (state,if state.val=k then some a else none)

private theorem recordSelectScan_row {A : Type} {k : ℕ} (s : Fin (k+2)) (row : List A) (tail : List (Option A)) :
    columnScan (recordSelectStep (k := k)) (fun _ => []) s (row.map some++none::tail)=
      (if s.val=k then row else [])++
        columnScan (recordSelectStep (k := k)) (fun _ => []) ⟨min (s.val+1) (k+1),by omega⟩ tail := by
  induction row with
  | nil => simp only [List.map_nil,List.nil_append,ite_self,columnScan,recordSelectStep,Option.toList]
  | cons a xs ih =>
    change (if s.val=k then some a else none).toList++
      columnScan (recordSelectStep (k := k)) (fun _ => []) s (xs.map some++none::tail)=_
    rw [ih]
    by_cases h : s.val=k <;> simp only [h,ite_true,ite_false,Option.toList,List.nil_append,List.singleton_append,List.cons_append]

private theorem recordSelectScan_exact {A : Type} (k : ℕ) (s : Fin (k+2)) (rows : List (List A)) :
    columnScan (recordSelectStep (k := k)) (fun _ => []) s (encodedRows id rows)=
      if s.val≤k then (rows[k-s.val]?).getD [] else [] := by
  induction rows generalizing s with
  | nil => simp [encodedRows,columnScan]
  | cons x xs ih =>
    have he : encodedRows id (x::xs)=x.map some++(none::encodedRows id xs) := by
      simp only [encodedRows,List.flatMap_cons,id,List.append_assoc,List.singleton_append]
    rw [he]
    rw [recordSelectScan_row,ih]
    by_cases hs : s.val≤k
    · by_cases he : s.val=k
      · have hv : min (s.val+1) (k+1)=k+1 := by omega
        simp only [he,Nat.min_self,Nat.le_refl,ite_true,show ¬k+1≤k by omega,ite_false,List.append_nil,Nat.sub_self]
        rfl
      · have hv : min (s.val+1) (k+1)=s.val+1 := by omega
        have hle : s.val+1≤k := by omega
        have hk : k-s.val=k-(s.val+1)+1 := by omega
        simp only [hs,he,hv,hle,ite_true,ite_false,List.nil_append,hk,List.getElem?_cons_succ]
    · have hv : min (s.val+1) (k+1)=k+1 := by omega
      simp only [hs,show s.val≠k by omega,hv,show ¬k+1≤k by omega,ite_false,List.nil_append]

/-- At a fixed index, read the record payload. A tape with too few
records produces the empty word. -/
noncomputable def machineSelectRecord_polytime {X A : Type} [Fintype A]
    (word : X → List A) (k : ℕ) (blank : A) :
    TM2ComputableInPolyTime (encodedRows word) id (fun xs => (xs[k]?.map word).getD []) := by
  let F := columnScanOptional_polytime (0 : Fin (k+2)) recordSelectStep (fun _ => none) blank
  let G := machineComposition_polytime F (wordReverse_polytime blank) blank
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  have he : encodedRows id (p.map word)=encodedRows word p := by
    simp only [encodedRows,List.flatMap_map,id]
  have h := recordSelectScan_exact k (0 : Fin (k+2)) (p.map word)
  simp only [he,Fin.val_zero,Nat.zero_le,ite_true,Nat.sub_zero,List.getElem?_map] at h
  have w := G.outputsFun (encodedRows word p)
  simpa only [Function.comp_def,Option.toList,List.reverse_reverse,h,id] using w

end QMA1D

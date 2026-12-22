import QMA1D.RationalPartIIXYZ
import QMA1D.ReferenceLongitudinalFields
import QMA1D.BinaryCanonicalMachine

/-! Emit the fixed exchange background and the eligible longitudinal sites
with finite control cycling through one reference cell. -/

namespace QMA1D

open Turing

private def referencePhase (j : ℕ) : Fin 13 :=
  ⟨j%13,Nat.mod_lt _ (by decide)⟩

private theorem referencePhase_succ (j : ℕ) : referencePhase j+1=referencePhase (j+1) := by
  apply Fin.ext
  change (j%13+1)%13=(j+1)%13
  exact Nat.mod_add_mod j 13 1

private def phaseScan (s : Fin 13) (_ : Unit) : Fin 13 × Option (Fin 13) := (s+1,some s)

private theorem phaseScan_exact (m n : ℕ) :
    columnScan phaseScan (fun _ => []) (referencePhase m) (List.replicate n ())=
      (List.range n).map (fun i => referencePhase (m+i)) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.range_succ_eq_map]
    simp only [columnScan,phaseScan,Option.toList,referencePhase_succ,ih,List.map_cons,List.map_map,
      Function.comp_def,Nat.add_zero]
    apply congrArg (List.cons (referencePhase m))
    apply List.map_congr_left
    intro i _
    exact congrArg referencePhase (show m+1+i=m+i.succ by omega)

private noncomputable def referencePhaseList_polytime :
    TM2ComputableInPolyTime (fun n => List.replicate n ()) (fun xs : List (Fin 13) => xs)
      (fun n => (List.range n).map referencePhase) := by
  let A := columnScanOptional_polytime (referencePhase 0) phaseScan (fun _ => none) (0 : Fin 13)
  let G := machineComposition_polytime A (wordReverse_polytime (0 : Fin 13)) 0
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,id,Option.toList,List.reverse_reverse,phaseScan_exact,Nat.zero_add]
    using G.outputsFun (List.replicate p ())

abbrev ReferenceExchangeMask := PauliAxis → Bool

private def exchangeMask (s : Fin 13) : ReferenceExchangeMask :=
  fun a => decide (a∈fixedAxes s)

private def exchangeMasks (m : ℕ) : List ReferenceExchangeMask :=
  (List.range (referenceChainLength m-1)).map (fun j => exchangeMask (referencePhase j))

theorem referenceExchangeMask_exact (j : ℕ) (a : PauliAxis) :
    (if exchangeMask (referencePhase j) a then -1 else 0 : ℚ)=fixedPhysicalExchangeRat j a := by
  have h : (decide (a ∈ fixedAxes (referencePhase j)) = true) ↔ a ∈ fixedAxes (referencePhase j) := by simp
  simp only [exchangeMask,fixedPhysicalExchangeRat,← show referencePhase j=⟨j%13,Nat.mod_lt _ (by decide)⟩ from rfl,h]

/-- Emit one mask per bond, with an active axis denoting exchange `-1`. -/
noncomputable def referenceExchangeMasks_polytime :
    TM2ComputableInPolyTime (fun m => List.replicate (referenceChainLength m-1) ())
      (fun xs : List ReferenceExchangeMask => xs) exchangeMasks := by
  let F := wordFilterMap_polytime (some ∘ exchangeMask) (fun _ => false)
  let G := machineComposition_polytime referencePhaseList_polytime F 0
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro m
  simpa only [exchangeMasks,Function.comp_def,id,List.filterMap_map,List.filterMap_eq_map',List.map_map]
    using G.outputsFun (referenceChainLength m-1)

private def longitudinalMask (m : ℕ) : List Bool :=
  (List.range (referenceChainLength m)).map (fun j => decide (j%13=0))

theorem referenceLongitudinalMask_exact {m : ℕ} (q : Fin (referenceChainLength m)) :
    q.val%13=0 ↔ ∃ e : Fin (m+1), referenceLongitudinalSite e=q := by
  constructor
  · intro hm
    have hq := q.isLt
    simp only [referenceChainLength] at hq
    have he : q.val/13 < m+1 := by omega
    refine ⟨⟨q.val/13,he⟩,Fin.ext ?_⟩
    change 13*(q.val/13)+0=q.val
    have h := Nat.mod_add_div q.val 13
    omega
  · rintro ⟨e,he⟩
    rw [← he]
    change (13*e.val+0)%13=0
    simp

/-- Identify the first spin of each core, the sites eligible for an
instance-dependent single-qubit Z field. -/
noncomputable def referenceLongitudinalMask_polytime :
    TM2ComputableInPolyTime (fun m => List.replicate (referenceChainLength m) ())
      (fun xs : List Bool => xs) longitudinalMask := by
  let F := wordFilterMap_polytime (fun x : Fin 13 => some (decide (x.val=0))) false
  let G := machineComposition_polytime referencePhaseList_polytime F 0
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro m
  let xs := (List.range (referenceChainLength m)).map referencePhase
  have he : xs.filterMap (fun a : Fin 13 => some (decide (a.val=0)))=longitudinalMask m := by
    simp [xs,longitudinalMask,referencePhase,List.filterMap_map,Function.comp_def]
  have h := G.outputsFun (referenceChainLength m)
  change TM2OutputsInTime G.tm _ (some
    ((xs.filterMap (fun a : Fin 13 => some (decide (a.val=0)))).map G.outputAlphabet.invFun)) _ at h
  rw [he] at h
  exact h

end QMA1D

import QMA1D.RawPartIBondFrameMachine
import QMA1D.BinaryPartITables
import QMA1D.UnaryProgramMachine

/-! Address the HNN matrix entries in the odd and even site coordinates of Part I. -/

namespace QMA1D

open Turing Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def swapSiteCode (i : Fin 64) : Fin 64 :=
  finProdFinEquiv ((finProdFinEquiv (m := 8) (n := 8)).symm i).swap

private def swapSiteEntry (x : Fin 64 × Fin 64 × Bool) : Fin 64 × Fin 64 × Bool :=
  (swapSiteCode x.1,swapSiteCode x.2.1,x.2.2)

private theorem localEntry_mem (x : Fin 64 × Fin 64 × Bool) :
    x∈localHNNEntryIndices := by
  obtain ⟨i,j,b⟩ := x
  apply List.mem_flatten.mpr
  refine ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,?_⟩⟩
  cases b <;> simp

private def evenBondPositions : List ℕ :=
  localHNNEntryIndices.map (fun x => localHNNEntryIndices.idxOf (swapSiteEntry x))

private def reindexedRationalRecords (positions : List ℕ) (xs : List BinaryRational) : List (List RationalWordLetter) :=
  positions.map (fun k => (xs[k]?.map binaryRationalWord).getD [])

private noncomputable def reindexedRationalRecords_polytime (positions : List ℕ) :
    TM2ComputableInPolyTime (encodedRows binaryRationalWord) (encodedRows id)
      (reindexedRationalRecords positions) := by
  let a := (.inr false : RationalWordLetter)
  induction positions with
  | nil =>
    let F := machineLiteralWord_polytime (encoding := encodedRows binaryRationalWord) none
      (none : Option RationalWordLetter) []
    exact {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=F.outputsFun}
  | cons k ks ih =>
    let A := machineSelectRecord_polytime binaryRationalWord k a
    let B := machineMapOutputLetters_polytime A some a none
    let C := wordAppendOne_polytime (none : Option RationalWordLetter)
    let D : TM2ComputableInPolyTime (fun xs : List RationalWordLetter => xs.map some) id
        (fun xs => xs.map some ++ [none]) :=
      {toTM2ComputableAux:=C.toTM2ComputableAux,time:=C.time,outputsFun:=fun xs => C.outputsFun (xs.map some)}
    let E := machineComposition_polytime B D none
    let F := machineCollect_polytime E ih none none
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    simpa only [Function.comp_def,reindexedRationalRecords,List.map_cons,encodedRows,List.flatMap_cons,id,
      List.append_assoc] using F.outputsFun p

private def entryWord (H : Matrix (Fin 64) (Fin 64) BinaryGaussianRat) (k : Fin 64 × Fin 64 × Bool) :
    BinaryRational :=
  if k.2.2 then (H k.1 k.2.1).im else (H k.1 k.2.1).re

private theorem reindexedRationalRecords_exact (H : Matrix (Fin 64) (Fin 64) BinaryGaussianRat) :
    reindexedRationalRecords evenBondPositions (localHNNEntryIndices.map (entryWord H))=
      localHNNEntryIndices.map (fun k => binaryRationalWord (entryWord H (swapSiteEntry k))) := by
  simp only [reindexedRationalRecords,evenBondPositions,List.map_map,Function.comp_def,List.getElem?_map]
  apply List.map_congr_left
  intro x _
  rw [List.getElem?_idxOf (localEntry_mem (swapSiteEntry x))]
  rfl

private def partIReindex (oddLeft : Bool) (xs : List BinaryRational) : List (List RationalWordLetter) :=
  if oddLeft then xs.map binaryRationalWord else reindexedRationalRecords evenBondPositions xs

private abbrev PartIBondFrame := BinaryPartISetup × Bool × List BinaryRational

private def partIBondFrameWord (p : PartIBondFrame) :
    List ((Bool × Option RationalWordLetter) ⊕ RawPartISetupLetter) :=
  framedRow (rawPartISetupWord p.1) ((encodedRows binaryRationalWord p.2.2).map (fun c => (p.2.1,c)))

private def matrixCell : ((Bool × Option RationalWordLetter) ⊕ RawPartISetupLetter) → Option (Option RationalWordLetter)
  | .inl (_,r) => some r
  | .inr _ => none

private noncomputable def bondMatrixOnFrame_polytime :
    TM2ComputableInPolyTime partIBondFrameWord (encodedRows binaryRationalWord) (fun p => p.2.2) := by
  let F := wordFilterMap_polytime matrixCell none
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  simpa only [partIBondFrameWord,framedRow,List.filterMap_append,List.map_map,List.filterMap_map,
    Function.comp_def,matrixCell,List.filterMap_some,List.filterMap_none,List.append_nil]
    using F.outputsFun (partIBondFrameWord p)

private def parityCell (s : Bool) (c : ((Bool × Option RationalWordLetter) ⊕ RawPartISetupLetter)) :
    Bool × Option Bool :=
  match c with
  | .inl (b,_) => (s || b,none)
  | .inr _ => (s,none)

private theorem parityCell_scan (p : PartIBondFrame) :
    columnScan parityCell (fun b => [b]) false (partIBondFrameWord p)=
      [p.2.1 && !(encodedRows binaryRationalWord p.2.2).isEmpty] := by
  have ht (s : Bool) (xs : List RawPartISetupLetter) :
      columnScan parityCell (fun b => [b]) s (xs.map Sum.inr)=[s] := by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact ih
  have h (s b : Bool) (xs : List (Option RationalWordLetter)) :
      columnScan parityCell (fun b => [b]) s
        (xs.map (fun r => .inl (b,r)) ++ (rawPartISetupWord p.1).map Sum.inr)=
      [s || (b && !xs.isEmpty)] := by
    induction xs generalizing s with
    | nil => simpa only [List.map_nil,List.nil_append,List.isEmpty_nil,Bool.not_true,Bool.and_false,Bool.or_false]
      using ht s (rawPartISetupWord p.1)
    | cons x xs ih =>
      change columnScan parityCell (fun b => [b]) (s || b)
        (xs.map (fun r => .inl (b,r)) ++ (rawPartISetupWord p.1).map Sum.inr)=_
      have H := ih (s || b)
      cases b <;> cases s <;> simpa using H
  simpa only [partIBondFrameWord,framedRow,List.map_map,Function.comp_def,Bool.false_or] using
    h false p.2.1 (encodedRows binaryRationalWord p.2.2)

private noncomputable def bondParityOnFrame_polytime :
    TM2ComputableInPolyTime partIBondFrameWord (fun b => [b])
      (fun p => p.2.1 && !(encodedRows binaryRationalWord p.2.2).isEmpty) := by
  let F := columnScanOptional_polytime false parityCell some false
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have h := F.outputsFun (partIBondFrameWord p)
  change TM2OutputsInTime F.tm _ (some ((columnScan parityCell (fun b => [b]) false
    (partIBondFrameWord p)).reverse.map _)) _ at h
  rw [parityCell_scan,List.reverse_singleton] at h
  exact h

private def partIBondReindexedWord (p : PartIBondFrame) : List (Option RationalWordLetter) :=
  encodedRows id (partIReindex (p.2.1 && !(encodedRows binaryRationalWord p.2.2).isEmpty) p.2.2)

private noncomputable def partIBondReindex_polytime :
    TM2ComputableInPolyTime partIBondFrameWord id partIBondReindexedWord := by
  let L : TM2ComputableInPolyTime partIBondFrameWord id (fun p => encodedRows binaryRationalWord p.2.2) :=
    {toTM2ComputableAux:=bondMatrixOnFrame_polytime.toTM2ComputableAux,
      time:=bondMatrixOnFrame_polytime.time,outputsFun:=bondMatrixOnFrame_polytime.outputsFun}
  let H := machineComposition_polytime bondMatrixOnFrame_polytime
    (reindexedRationalRecords_polytime evenBondPositions) none
  let R : TM2ComputableInPolyTime partIBondFrameWord id (fun p =>
      encodedRows id (reindexedRationalRecords evenBondPositions p.2.2)) :=
    {toTM2ComputableAux:=H.toTM2ComputableAux,time:=H.time,outputsFun:=H.outputsFun}
  let F := machineChooseWord_polytime (.inl (false,none)) none bondParityOnFrame_polytime L R
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have h := F.outputsFun p
  cases hb : (p.2.1 && !(encodedRows binaryRationalWord p.2.2).isEmpty) <;>
    simp only [partIBondReindexedWord,partIReindex,hb,Bool.false_eq_true,ite_true,ite_false,id] at h ⊢ <;>
    simpa only [encodedRows,List.flatMap_map,id] using h

private noncomputable def rawPartIBondTargetInputs (params : PartIRationalParameters)
    (p : RawHNNHardnessInput) : List PartIBondFrame :=
  let q := rawHNNPartISetupInput p
  let setup := (binaryPartISetup params q.length q.gap).1
  (rawHNNGroupedEntryWords p).zipIdx |>.map (fun r => (setup,decide (r.2%2=0),r.1))

private noncomputable def rawPartIBondTargetInputs_polytime (params : PartIRationalParameters) :
    TM2ComputableInPolyTime rawHNNHardnessTape (encodedRows partIBondFrameWord)
      (rawPartIBondTargetInputs params) := by
  let F := rawPartIBondFrames_polytime params
  let G : TM2ComputableInPolyTime rawHNNHardnessTape (encodedRows partIBondFrameWord)
      (rawPartIBondTargetInputs params) := by
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    rw [show encodedRows partIBondFrameWord (rawPartIBondTargetInputs params p)=encodedRows id (rawPartIBondFrames params p) by
      rw [rawPartIBondFrames_exact]
      simp only [rawPartIBondTargetInputs,partIBondFrameWord,encodedRows,List.flatMap_map,id]]
    exact F.outputsFun p
  exact G

/-- Reindex the original HNN entries into the coordinates used by the
Part I site-table expressions, using the parity on each generated bond frame. -/
noncomputable def rawPartIBondTargets_polytime (params : PartIRationalParameters) :
    TM2ComputableInPolyTime rawHNNHardnessTape (encodedRows id)
      (fun p => (rawPartIBondTargetInputs params p).map partIBondReindexedWord) := by
  exact machineComposition_polytime (rawPartIBondTargetInputs_polytime params)
    (machineMapRows_polytime partIBondReindex_polytime (.inl (false,none))) none

private theorem partIBondReindexedWord_exact {n : ℕ} (H : Fin (n-1) → Matrix (Fin 64) (Fin 64) BinaryGaussianRat)
    (e : Fin (n-1)) (setup : BinaryPartISetup) :
    partIBondReindexedWord (setup,pathSiteIsOdd (bondLeft e),localHNNEntryIndices.map (entryWord (H e)))=
      encodedRows id (localHNNEntryIndices.map (fun k =>
        let y := (finProdFinEquiv (m := 8) (n := 8)).symm k.1
        let x := (finProdFinEquiv (m := 8) (n := 8)).symm k.2.1
        let a := binaryPathBondTarget H e y x
        binaryRationalWord (if k.2.2 then a.im else a.re))) := by
  have he : ¬(encodedRows binaryRationalWord (localHNNEntryIndices.map (entryWord (H e)))).isEmpty := by
    have hm := localEntry_mem (0,0,false)
    cases h : localHNNEntryIndices with
    | nil => simp [h] at hm
    | cons a r =>
      simp only [List.map_cons,encodedRows,List.flatMap_cons,List.isEmpty_append,List.isEmpty_cons,
        Bool.and_false,Bool.false_and,Bool.false_eq_true,not_false_eq_true]
  unfold partIBondReindexedWord partIReindex binaryPathBondTarget
  cases h : pathSiteIsOdd (bondLeft e)
  · simp only [Bool.false_and,Bool.false_eq_true,ite_false,reindexedRationalRecords_exact]
    rfl
  · simp only [Bool.true_and,show (encodedRows binaryRationalWord
      (localHNNEntryIndices.map (entryWord (H e)))).isEmpty=false from Bool.eq_false_iff.mpr he,
      Bool.not_false,ite_true,List.map_map,Function.comp_def,entryWord,Matrix.reindex_apply,
      Equiv.symm_symm,Matrix.submatrix_apply,Equiv.apply_symm_apply]

/-- At every original bond the selected matrix records are exactly the
odd/even reindexing used by the Part I site solve. -/
theorem rawPartIBondTargetWords_exact (params : PartIRationalParameters) (p : RawHNNHardnessInput)
    (e : Fin (rawHNNPhysicalLength p-1)) :
    let castIndex : Fin (rawHNNPhysicalLength p-1) → Fin ((rawHNNPhysicalLength p-2)+1) :=
      Fin.cast (by have h := (rawHNNPartISetupInput p).lengthValid
                   change 2≤rawHNNPhysicalLength p at h
                   omega)
    let H := fun j => rawHNNGroupedMatrix p (castIndex j)
    let words := (rawPartIBondTargetInputs params p).map partIBondReindexedWord
    words[e.val]? = some (encodedRows id (localHNNEntryIndices.map (fun k =>
      let y := (finProdFinEquiv (m := 8) (n := 8)).symm k.1
      let x := (finProdFinEquiv (m := 8) (n := 8)).symm k.2.1
      let a := binaryPathBondTarget H e y x
      binaryRationalWord (if k.2.2 then a.im else a.re)))) := by
  intro castIndex H words
  have he : e.val<((rawHNNPhysicalLength p-2)+1) := (castIndex e).isLt
  have hw : rawHNNGroupedEntryWords p = List.ofFn (fun j : Fin ((rawHNNPhysicalLength p-2)+1) =>
      localHNNEntryIndices.map (entryWord (rawHNNGroupedMatrix p j))) := rawHNNGroupedEntryWords_exact p
  dsimp only [words,rawPartIBondTargetInputs]
  rw [hw]
  rw [List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem (by simpa only
    [List.length_zipIdx,List.length_ofFn] using he),List.getElem_zipIdx,List.getElem_ofFn]
  simp only [Option.map_some,Nat.zero_add]
  change some (partIBondReindexedWord (_,pathSiteIsOdd (bondLeft e),localHNNEntryIndices.map (entryWord (H e))))=_
  rw [partIBondReindexedWord_exact]

private def partITableFrameWord (p : PartIBondFrame) :
    List (Option RationalWordLetter ⊕ RawPartISetupLetter) :=
  framedRow (rawPartISetupWord p.1) (partIBondReindexedWord p)

private noncomputable def partITableFrame_polytime :
    TM2ComputableInPolyTime partIBondFrameWord partITableFrameWord id := by
  let pick : ((Bool × Option RationalWordLetter) ⊕ RawPartISetupLetter) →
      Option (Option RationalWordLetter ⊕ RawPartISetupLetter) :=
    Sum.elim (fun _ => none) (fun s => some (.inr s))
  let F := wordFilterMap_polytime pick (.inl none)
  let H : TM2ComputableInPolyTime partIBondFrameWord id
      (fun p => (rawPartISetupWord p.1).map (Sum.inr : RawPartISetupLetter → _)) := by
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    simpa only [partIBondFrameWord,framedRow,List.map_map,List.filterMap_append,List.filterMap_map,
      Function.comp_def,pick,Sum.elim_inl,Sum.elim_inr,List.filterMap_none,List.nil_append,List.filterMap_eq_map',id]
      using F.outputsFun (partIBondFrameWord p)
  let G := machineMapOutputLetters_polytime partIBondReindex_polytime
    (Sum.inl : Option RationalWordLetter → Option RationalWordLetter ⊕ RawPartISetupLetter) none (.inl none)
  let R := machineCollect_polytime G H (.inl (false,none)) (.inl none)
  refine {toTM2ComputableAux:=R.toTM2ComputableAux,time:=R.time,outputsFun:=?_}
  intro p
  simpa only [partITableFrameWord,framedRow,id] using R.outputsFun p

/-- Keep each reordered matrix with the Part I setup the local site solve
will use. Both fields come from the original circuit through the HNN handoff. -/
noncomputable def rawPartITableFrames_polytime (params : PartIRationalParameters) :
    TM2ComputableInPolyTime rawHNNHardnessTape (encodedRows partITableFrameWord)
      (rawPartIBondTargetInputs params) := by
  let L := rawPartIBondTargetInputs_polytime params
  let R := machineComposition_polytime L (machineMapRows_polytime partITableFrame_polytime (.inl (false,none))) none
  refine {toTM2ComputableAux:=R.toTM2ComputableAux,time:=R.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,List.map_id_fun,id] using R.outputsFun p

end QMA1D

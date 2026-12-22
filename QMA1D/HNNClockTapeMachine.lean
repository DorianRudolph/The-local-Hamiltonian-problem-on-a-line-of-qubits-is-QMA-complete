import QMA1D.HNNClockLocalWindow
import QMA1D.BinaryHNNClockCount
import QMA1D.TuringMachineIteration
import QMA1D.TuringMachineTaggedMap
import QMA1D.TuringMachineRowFrame
import QMA1D.TuringMachineWordExpand

/-! Scan an annotated HNN clock tape, execute the first admissible local
rewrite, and keep a unary count of the executed rewrites. -/

namespace QMA1D

open Turing

set_option maxHeartbeats 1500000

def hnnWindowRule (left : Option HNNClockCell) (x y : HNNClockCell) (right : Option HNNClockCell) :
    Option HNNRule :=
  HNNRule.all.find? (hnnWindowAdmissible left x y right)

def hnnClockRewriteTape (left : Option HNNClockCell) : List HNNClockCell → List HNNClockCell × Bool
  | x::y::xs =>
    match hnnWindowRule left x y xs.head? with
    | some r => ((x.1,r.rewrite.toPair.1)::(y.1,r.rewrite.toPair.2)::xs,true)
    | none =>
      let next := hnnClockRewriteTape (some x) (y::xs)
      (x::next.1,next.2)
  | xs => (xs,false)

theorem hnnClockRewriteTape_length (left : Option HNNClockCell) (xs : List HNNClockCell) :
    (hnnClockRewriteTape left xs).1.length=xs.length := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | x::y::xs =>
    unfold hnnClockRewriteTape
    split
    · rfl
    · simp only [List.length_cons,hnnClockRewriteTape_length (some x) (y::xs)]

abbrev HNNClockLetter := HNNClockCell ⊕ Bool

private abbrev ClockScanState := Option HNNClockCell × Option HNNClockCell × Option HNNClockCell × Bool
private def clockInitial : ClockScanState := (none,none,none,false)

private def tick : HNNClockLetter := .inr true
private def flush : HNNClockLetter := .inr false

private def clockPush (s : ClockScanState) (a : Option HNNClockCell) :
    ClockScanState × Option HNNClockLetter :=
  match s.2.1,s.2.2.1 with
  | none,_ => ((s.1,a,none,s.2.2.2),none)
  | some x,none =>
    match a with
    | none => ((some x,none,none,s.2.2.2),some (.inl x))
    | some y => ((s.1,some x,some y,s.2.2.2),none)
  | some x,some y =>
    match (if s.2.2.2 then none else hnnWindowRule s.1 x y a) with
    | none => ((some x,some y,a,s.2.2.2),some (.inl x))
    | some r =>
      let x' := (x.1,r.rewrite.toPair.1)
      let y' := (y.1,r.rewrite.toPair.2)
      ((some x',some y',a,true),some (.inl x'))

private def clockScanStep (s : ClockScanState) : HNNClockLetter → ClockScanState × Option HNNClockLetter
  | .inl a => clockPush s (some a)
  | .inr false => clockPush s none
  | .inr true => (s,some tick)

private def clockScanEnd (s : ClockScanState) : Option HNNClockLetter :=
  if s.2.2.2 then some tick else none

private def clockFlushWord (xs : List HNNClockCell) : List HNNClockLetter :=
  xs.map Sum.inl++[flush,flush]

private theorem clockScan_done (p : Option HNNClockCell) (x y : HNNClockCell) (xs : List HNNClockCell) :
    columnScan clockScanStep (fun s => (clockScanEnd s).toList) (p,some x,some y,true)
      (clockFlushWord xs)=(x::y::xs).map Sum.inl++[tick] := by
  induction xs generalizing p x y with
  | nil => rfl
  | cons a xs ih =>
    change Sum.inl x::columnScan clockScanStep (fun s => (clockScanEnd s).toList)
        (some x,some y,some a,true) (clockFlushWord xs)=_
    rw [ih]
    rfl

private theorem clockScan_live (p : Option HNNClockCell) (x y : HNNClockCell) (xs : List HNNClockCell) :
    let R := hnnClockRewriteTape p (x::y::xs)
    columnScan clockScanStep (fun s => (clockScanEnd s).toList) (p,some x,some y,false)
      (clockFlushWord xs)=R.1.map Sum.inl++(if R.2 then [tick] else []) := by
  induction xs generalizing p x y with
  | nil =>
    cases h : hnnWindowRule p x y none <;>
      simp [hnnClockRewriteTape,clockFlushWord,columnScan,clockScanStep,clockPush,clockScanEnd,flush,h]
  | cons a xs ih =>
    dsimp only
    rw [hnnClockRewriteTape]
    cases h : hnnWindowRule p x y (some a) with
    | none =>
      simp only [clockFlushWord,List.map_cons,List.cons_append,columnScan,
        clockScanStep,clockPush,Bool.false_eq_true,ite_false,List.head?,h,Option.toList,List.nil_append]
      exact congrArg (List.cons (Sum.inl x)) (ih (some x) y a)
    | some r =>
      let x' := (x.1,r.rewrite.toPair.1)
      let y' := (y.1,r.rewrite.toPair.2)
      simp only [clockFlushWord,List.map_cons,List.cons_append,columnScan,clockScanStep,
        clockPush,Bool.false_eq_true,ite_false,List.head?,h,Option.toList,List.nil_append]
      exact congrArg (List.cons (Sum.inl x')) (clockScan_done (some x') y' a xs)

private theorem clockScan_body (xs : List HNNClockCell) :
    let R := hnnClockRewriteTape none xs
    columnScan clockScanStep (fun s => (clockScanEnd s).toList) clockInitial (clockFlushWord xs)=
      R.1.map Sum.inl++(if R.2 then [tick] else []) := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | x::y::xs => exact clockScan_live none x y xs

structure HNNClockTapeState where
  cells : List HNNClockCell
  count : ℕ

def hnnClockTapeWord (p : HNNClockTapeState) : List HNNClockLetter :=
  List.replicate p.count tick++clockFlushWord p.cells

def hnnClockTapeStep (p : HNNClockTapeState) : HNNClockTapeState :=
  let R := hnnClockRewriteTape none p.cells
  ⟨R.1,p.count+R.2.toNat⟩

private theorem clockScan_ticks (n : ℕ) (xs : List HNNClockLetter) :
    columnScan clockScanStep (fun s => (clockScanEnd s).toList) clockInitial (List.replicate n tick++xs)=
      List.replicate n tick++columnScan clockScanStep (fun s => (clockScanEnd s).toList) clockInitial xs := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,columnScan,clockScanStep,tick,Option.toList,
      List.nil_append] at *
    rw [ih]

private def keepTick : HNNClockLetter → Option HNNClockLetter
  | .inr true => some tick
  | _ => none

private def keepClockCell : HNNClockLetter → Option HNNClockLetter
  | .inl a => some (.inl a)
  | _ => none

private theorem keepTick_cells (xs : List HNNClockCell) : (xs.map Sum.inl).filterMap keepTick=[] := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,List.filterMap_cons,keepTick,ih]

private theorem keepCell_cells (xs : List HNNClockCell) :
    (xs.map Sum.inl).filterMap keepClockCell=xs.map Sum.inl := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,List.filterMap_cons,keepClockCell,ih]

private theorem keepTick_ticks (n : ℕ) : (List.replicate n tick).filterMap keepTick=List.replicate n tick := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.filterMap_cons,tick,keepTick] at *
    rw [ih]

private theorem keepCell_ticks (n : ℕ) : (List.replicate n tick).filterMap keepClockCell=[] := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ,List.filterMap_cons,tick,keepClockCell] using ih

private def clockReframe (xs : List HNNClockLetter) : List HNNClockLetter :=
  xs.filterMap keepTick++xs.filterMap keepClockCell++[flush,flush]

private noncomputable def clockReframe_polytime :
    TM2ComputableInPolyTime (fun xs => xs) (fun ys => ys) clockReframe := by
  let A := machineFanout_polytime (wordFilterMap_polytime keepTick tick)
    (wordFilterMap_polytime keepClockCell flush) flush tick flush
  let B := machineComposition_polytime A
    (wordFilterMap_polytime (fun a : HNNClockLetter ⊕ HNNClockLetter => some (Sum.elim id id a)) flush) (.inl tick)
  let C := machineComposition_polytime (machineComposition_polytime B (wordAppendOne_polytime flush) flush)
    (wordAppendOne_polytime flush) flush
  refine {toTM2ComputableAux:=C.toTM2ComputableAux,time:=C.time,outputsFun:=?_}
  intro xs
  simpa only [clockReframe,Function.comp_def,List.filterMap_append,List.filterMap_map,Sum.elim_inl,Sum.elim_inr,
    id,List.filterMap_some,List.append_assoc,List.singleton_append] using C.outputsFun xs

private theorem clockReframe_exact (p : HNNClockTapeState) :
    clockReframe (columnScan clockScanStep (fun s => (clockScanEnd s).toList) clockInitial (hnnClockTapeWord p))=
      hnnClockTapeWord (hnnClockTapeStep p) := by
  rw [hnnClockTapeWord,clockScan_ticks,clockScan_body]
  let R := hnnClockRewriteTape none p.cells
  change clockReframe (List.replicate p.count tick++(R.1.map Sum.inl++(if R.2 then [tick] else [])))=_
  change _=List.replicate (p.count+R.2.toNat) tick++(R.1.map Sum.inl++[flush,flush])
  have ht : [tick].filterMap keepTick=[tick] := rfl
  have hc : [tick].filterMap keepClockCell=[] := rfl
  cases h : R.2 <;>
    simp only [clockReframe,List.filterMap_append,keepTick_ticks,keepCell_ticks,keepTick_cells,keepCell_cells,
      Bool.false_eq_true,ite_false,ite_true,Bool.toNat_false,Bool.toNat_true,Nat.add_zero,
      List.replicate_succ',ht,hc,List.nil_append,List.append_nil,List.append_assoc]

/-- A single actual tape pass with finite rule evaluation, followed by
reformatting the state for the next scan. -/
noncomputable def hnnClockTapeStep_polytime :
    TM2ComputableInPolyTime hnnClockTapeWord hnnClockTapeWord hnnClockTapeStep := by
  let A := columnScanOptional_polytime clockInitial clockScanStep clockScanEnd flush
  let B := machineComposition_polytime A (wordReverse_polytime flush) flush
  let G := machineComposition_polytime B clockReframe_polytime flush
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,id,List.reverse_reverse,clockReframe_exact] using G.outputsFun (hnnClockTapeWord p)

private def clockCellSuffix (w : ℕ) (c : ℕ → HNNLabel) (i k : ℕ) : List HNNClockCell :=
  (List.range' i k).map (hnnTaggedClockCell w c)

private def viableClockRule (w L : ℕ) (c : ℕ → HNNLabel) (p : ℕ × HNNRule) : Bool :=
  hnnForwardCheck w L c p.1 p.2 &&
    hnnClockLocalCheck w L (hnnRewriteAt c p.1 p.2.rewrite.toPair)

private def clockFindAtOrAfter (w L : ℕ) (c : ℕ → HNNLabel) (i k : ℕ) : Option (ℕ × HNNRule) :=
  ((List.range' i k).flatMap (fun j => HNNRule.all.map (fun r => (j,r)))).find? (viableClockRule w L c)

private theorem clockFindStart (w L : ℕ) (c : ℕ → HNNLabel) :
    clockFindAtOrAfter w L c 0 (L-1)=(hnnClockViableOptions w L c).head? := by
  simp only [clockFindAtOrAfter,hnnClockViableOptions,hnnForwardOptions,List.filter_filter,List.head?_filter]
  rw [← List.range_eq_range']
  congr 1
  funext p
  exact Bool.and_comm ..

private theorem clockWindowChoose (w L : ℕ) (c : ℕ → HNNLabel) (i : ℕ)
    (hi : i+1 < L) (hBefore : HNNLocallyAllowed w L c) :
    ((HNNRule.all.map (fun r => (i,r))).find? (viableClockRule w L c)) =
      (hnnWindowRule (hnnClockWindowLeft w c i) (hnnTaggedClockCell w c i)
        (hnnTaggedClockCell w c (i+1)) (hnnClockWindowRight w L c i)).map (fun r => (i,r)) := by
  rw [List.find?_map,hnnWindowRule]
  congr 2
  funext r
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_def,viableClockRule,Bool.and_eq_true,hnnForwardCheck_spec,hnnClockLocalCheck_spec]
  exact (hnnWindowAdmissible_exact w L c i r hi hBefore).symm

private theorem clockFind_lower (w L : ℕ) (c : ℕ → HNNLabel) (i k j : ℕ) (r : HNNRule)
    (h : clockFindAtOrAfter w L c i k=some (j,r)) : i≤ j := by
  obtain ⟨l,hl,hr⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some h)
  obtain ⟨t,_,he⟩ := List.mem_map.mp hr
  have he' : l=j := congrArg Prod.fst he
  subst l
  exact (List.mem_range'_1.mp hl).1

private theorem clockSuffix_after (w : ℕ) (c : ℕ → HNNLabel) (i k j : ℕ) (z : HNNPair)
    (h : j+1 < i) : clockCellSuffix w (hnnRewriteAt c j z) i k=clockCellSuffix w c i k := by
  unfold clockCellSuffix
  apply List.map_congr_left
  intro l hl
  have hh := (List.mem_range'_1.mp hl).1
  unfold hnnTaggedClockCell
  rw [hnnRewriteAt_other _ _ _ (by omega) (by omega)]

private theorem clockRewriteTape_suffix (w L : ℕ) (c : ℕ → HNNLabel) (i k : ℕ)
    (hLen : i+k=L) (hBefore : HNNLocallyAllowed w L c) :
    hnnClockRewriteTape (hnnClockWindowLeft w c i) (clockCellSuffix w c i k)=
      match clockFindAtOrAfter w L c i (k-1) with
      | none => (clockCellSuffix w c i k,false)
      | some (j,r) => (clockCellSuffix w (hnnRewriteAt c j r.rewrite.toPair) i k,true) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have hB : i+1 < L := by omega
      have hLeft : hnnClockWindowLeft w c (i+1)=some (hnnTaggedClockCell w c i) := by
        simp [hnnClockWindowLeft]
      have hRight : (clockCellSuffix w c (i+1+1) k).head?=hnnClockWindowRight w L c i := by
        cases k with
        | zero =>
          simp [clockCellSuffix,hnnClockWindowRight,show ¬i+2<L by omega]
        | succ k =>
          simp [clockCellSuffix,hnnClockWindowRight,show i+2<L by omega,List.range'_succ]
      have hSplit (d : ℕ → HNNLabel) :
          clockCellSuffix w d i (k+1+1)=hnnTaggedClockCell w d i::clockCellSuffix w d (i+1) (k+1) := by
        simp only [clockCellSuffix,List.range'_succ,List.map_cons]
      have hSplit₂ (d : ℕ → HNNLabel) :
          clockCellSuffix w d (i+1) (k+1)=
            hnnTaggedClockCell w d (i+1)::clockCellSuffix w d (i+1+1) k := by
        simp only [clockCellSuffix,List.range'_succ,List.map_cons]
      have hFind :
          clockFindAtOrAfter w L c i (k+1) =
            ((hnnWindowRule (hnnClockWindowLeft w c i) (hnnTaggedClockCell w c i)
              (hnnTaggedClockCell w c (i+1)) (hnnClockWindowRight w L c i)).map (fun r => (i,r))).or
              (clockFindAtOrAfter w L c (i+1) k) := by
        simp only [clockFindAtOrAfter,List.range'_succ,List.flatMap_cons,List.find?_append,
          clockWindowChoose w L c i hB hBefore]
      let p := hnnWindowRule (hnnClockWindowLeft w c i) (hnnTaggedClockCell w c i)
              (hnnTaggedClockCell w c (i+1)) (hnnClockWindowRight w L c i)
      have hEq : k+1+1-1=k+1 := by omega
      rw [hEq,hFind]
      rw [hSplit c,hSplit₂ c,hnnClockRewriteTape,hRight]
      change (match p with
        | some r => _
        | none => _) = (match (p.map fun r => (i,r)).or _ with | none => _ | some (j,r) => _)
      cases hP : p with
      | some r =>
        simp only [Option.map_some,Option.some_or,hnnTaggedClockCell]
        rw [hSplit,hSplit₂,clockSuffix_after w c (i+1+1) k i _ (by omega)]
        simp only [hnnTaggedClockCell,hnnRewriteAt_left,hnnRewriteAt_right]
      | none =>
        have hI := ih (i+1) (by omega)
        rw [hLeft,show k+1-1=k by omega,hSplit₂ c] at hI
        simp only [Option.map_none,Option.none_or,hI]
        cases hN : clockFindAtOrAfter w L c (i+1) k with
        | none => rfl
        | some jp =>
          rcases jp with ⟨j,r⟩
          have hLo := clockFind_lower w L c (i+1) k j r hN
          simp only [hSplit,hnnTaggedClockCell,
            hnnRewriteAt_other c j r.rewrite.toPair (by omega : i≠j) (by omega : i≠j+1)]

private def finiteClockTape (w : ℕ) {L : ℕ} (u : Vector HNNLabel L) (n : ℕ) : HNNClockTapeState :=
  ⟨clockCellSuffix w (hnnClockWordRead u) 0 L,n⟩

private theorem finiteClockRewrite_word {L : ℕ} (u : Vector HNNLabel L) (i : ℕ)
    (z : HNNPair) (h : i+1 < L) :
    hnnClockWordRead (hnnClockWordEncode L (hnnRewriteAt (hnnClockWordRead u) i z))=
      hnnRewriteAt (hnnClockWordRead u) i z := by
  apply hnnClockWord_roundTrip
  intro j hj
  rw [hnnRewriteAt_other _ _ _ (by omega) (by omega)]
  simp [hnnClockWordRead,show ¬j < L by omega]

private theorem finiteClockStep_preserves {w L : ℕ} (u v : Vector HNNLabel L) (p : ℕ × HNNRule)
    (h : hnnFiniteClockStep w u=some (p,v)) :
    HNNLocallyAllowed w L (hnnClockWordRead v) := by
  let c := hnnClockWordRead u
  change ((hnnClockViableOptions w L c).head?.map _) = _ at h
  cases hH : (hnnClockViableOptions w L c).head? with
  | none => simp [hH] at h
  | some q =>
    rcases q with ⟨i,r⟩
    have hm := (hnnClockViableOptions_spec w L c i r).mp (List.mem_of_head? hH)
    rw [hH] at h
    obtain rfl : hnnClockWordEncode L (hnnRewriteAt c i r.rewrite.toPair)=v := congrArg Prod.snd (Option.some.inj h)
    rw [finiteClockRewrite_word u i r.rewrite.toPair hm.1.1]
    exact hm.2

private theorem finiteClockTapeStep_exact {w L : ℕ} (u : Vector HNNLabel L) (n : ℕ)
    (h : HNNLocallyAllowed w L (hnnClockWordRead u)) :
    hnnClockTapeStep (finiteClockTape w u n)=
      match hnnFiniteClockStep w u with | none => finiteClockTape w u n | some (_,v) => finiteClockTape w v (n+1) := by
  let c := hnnClockWordRead u
  have he := clockRewriteTape_suffix w L c 0 L (Nat.zero_add _) h
  rw [clockFindStart] at he
  change hnnClockRewriteTape none _=_ at he
  let out (p : ℕ × HNNRule) := (p,hnnClockWordEncode L (hnnRewriteAt c p.1 p.2.rewrite.toPair))
  change (let R := hnnClockRewriteTape none (clockCellSuffix w c 0 L);
      (⟨R.1,n+R.2.toNat⟩ : HNNClockTapeState)) =
    (match (hnnClockViableOptions w L c).head?.map out with
      | none => finiteClockTape w u n | some (_,v) => finiteClockTape w v (n+1))
  rw [he]
  cases hH : (hnnClockViableOptions w L c).head? with
  | none => rfl
  | some q =>
    rcases q with ⟨i,r⟩
    have hm := (hnnClockViableOptions_spec w L c i r).mp (List.mem_of_head? hH)
    have hw : hnnClockWordRead (hnnClockWordEncode L (hnnRewriteAt c i r.rewrite.toPair))=
        hnnRewriteAt c i r.rewrite.toPair := finiteClockRewrite_word u i r.rewrite.toPair hm.1.1
    simp only [Option.map_some,out,finiteClockTape,hw,Bool.toNat_true]

private theorem clockIterate_count {w L : ℕ} (u : Vector HNNLabel L) (k n : ℕ)
    (hu : HNNLocallyAllowed w L (hnnClockWordRead u)) :
    ((hnnClockTapeStep^[k]) (finiteClockTape w u n)).count=
      n+(hnnFiniteClockTrace w k u).length := by
  induction k generalizing u n with
  | zero => simp [finiteClockTape,hnnFiniteClockTrace]
  | succ k ih =>
    rw [Function.iterate_succ_apply,finiteClockTapeStep_exact u n hu,hnnFiniteClockTrace]
    cases h : hnnFiniteClockStep w u with
    | none =>
      have hf : hnnClockTapeStep (finiteClockTape w u n)=finiteClockTape w u n := by
        rw [finiteClockTapeStep_exact u n hu,h]
      change ((hnnClockTapeStep^[k]) (finiteClockTape w u n)).count=n
      rw [Function.iterate_fixed hf k]
      rfl
    | some p =>
      rcases p with ⟨p,v⟩
      have hv := finiteClockStep_preserves u v p h
      rw [ih v (n+1) hv,List.length_cons]
      omega

private theorem tapeWord_length (u : HNNClockTapeState) : (hnnClockTapeWord u).length=u.count+u.cells.length+2 := by
  simp [hnnClockTapeWord,clockFlushWord,Nat.add_assoc]

private theorem clockTapeStep_length (u : HNNClockTapeState) :
    (hnnClockTapeWord (hnnClockTapeStep u)).length≤(hnnClockTapeWord u).length+1 := by
  rw [tapeWord_length,tapeWord_length]
  unfold hnnClockTapeStep
  simp only [hnnClockRewriteTape_length]
  have h : (hnnClockRewriteTape none u.cells).2.toNat≤1 := Bool.toNat_le _
  omega

private theorem clockTapeIter_length (u : HNNClockTapeState) (k : ℕ) :
    (hnnClockTapeWord ((hnnClockTapeStep^[k]) u)).length≤(hnnClockTapeWord u).length+k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (clockTapeStep_length _).trans (Nat.add_le_add_right ih 1)

structure HNNClockCountMachineInput where
  width : ℕ
  length : ℕ
  config : Vector HNNLabel length
  fuel : ℕ
  legal : HNNLocallyAllowed width length (hnnClockWordRead config)

private def countStart (p : HNNClockCountMachineInput) : HNNClockTapeState :=
  finiteClockTape p.width p.config 1

def hnnClockCountTapeInput (p : HNNClockCountMachineInput) : List (Option HNNClockLetter) :=
  List.replicate p.fuel none++(hnnClockTapeWord (countStart p)).map some

private def countTick : HNNClockLetter → Option Unit
  | .inr true => some ()
  | _ => none

private theorem readCount_exact (p : HNNClockTapeState) :
    (hnnClockTapeWord p).filterMap countTick=List.replicate p.count () := by
  have hT (n : ℕ) : (List.replicate n tick).filterMap countTick=List.replicate n () := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change ()::(List.replicate n tick).filterMap countTick=()::List.replicate n ()
      rw [ih]
  have hC (xs : List HNNClockCell) : (xs.map Sum.inl).filterMap countTick=[] := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [List.map_cons,List.filterMap_cons,countTick,ih]
  have hF : [flush,flush].filterMap countTick=[] := rfl
  simp only [hnnClockTapeWord,clockFlushWord,List.filterMap_append,hT,hC,hF,List.append_nil]

/-- Count the clock history by running the first locally admissible rewrite
at each scan, with unary fuel and unary output. -/
noncomputable def hnnFiniteClockCount_polytime :
    TM2ComputableInPolyTime hnnClockCountTapeInput (fun n => List.replicate n ())
      (fun p => (hnnFiniteClockTrace p.width p.fuel p.config).length+1) := by
  have hw (p : HNNClockCountMachineInput) (j : ℕ) (hj : j≤ p.fuel) :
      (hnnClockTapeWord ((hnnClockTapeStep^[j]) (countStart p))).length≤
        (Polynomial.X : Polynomial ℕ).eval (p.fuel+(hnnClockTapeWord (countStart p)).length) := by
    rw [Polynomial.eval_X]
    exact (clockTapeIter_length (countStart p) j).trans (by omega)
  let A := machineEncodedIteration_polytime hnnClockTapeStep_polytime flush
    HNNClockCountMachineInput.fuel countStart Polynomial.X hw
  let F := wordFilterMap_polytime countTick ()
  let B : TM2ComputableInPolyTime hnnClockTapeWord (fun n => List.replicate n ()) HNNClockTapeState.count := by
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro s
    simpa only [id,readCount_exact] using F.outputsFun (hnnClockTapeWord s)
  let G := machineComposition_polytime A B flush
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  have h := G.outputsFun p
  have he := clockIterate_count p.config p.fuel 1 p.legal
  change ((hnnClockTapeStep^[p.fuel]) (countStart p)).count=_ at he
  simpa only [Function.comp_def,he,Nat.add_comm 1,hnnClockCountTapeInput] using h

structure HNNCompiledClockMachineInput where
  width : ℕ
  rounds : ℕ
  widthValid : 2≤ width
  roundsPositive : 0 < rounds

private def hnnCompiledClockCountInput (p : HNNCompiledClockMachineInput) : HNNClockCountMachineInput := by
  let L := 2*p.width*p.rounds
  let config := hnnClockWordEncode L (hnnInitialConfiguration p.width)
  refine ⟨p.width,L,config,hnnClockScanLimit L,?_⟩
  have hLen : 2*p.width≤ L := Nat.le_mul_of_pos_right _ p.roundsPositive
  have hTail (j : ℕ) (hj : L≤ j) : hnnInitialConfiguration p.width j=.unborn := by
    have hp := p.widthValid
    simp [hnnInitialConfiguration,show j≠0 by omega,show 2*p.width≤ j+1 by omega]
  rw [show hnnClockWordRead config=hnnInitialConfiguration p.width from hnnClockWord_roundTrip _ hTail]
  have hInit := hnnGateSweepConfiguration_allowed p.width 0 L 0 p.widthValid (by have := p.widthValid; omega)
    (by simpa only [zero_add,Nat.mul_one] using hLen)
  simpa only [Nat.mul_zero,hnnGateSweep_initial] using hInit

def hnnCompiledClockCountEncoding (p : HNNCompiledClockMachineInput) : List (Option HNNClockLetter) :=
  hnnClockCountTapeInput (hnnCompiledClockCountInput p)

/-- The clock length used in the HNN thresholds is computed by a polynomial-time
machine from the finite initial geometry and a unary scan bound. -/
noncomputable def hnnCompiledClockCount_polytime :
    TM2ComputableInPolyTime hnnCompiledClockCountEncoding (fun n => List.replicate n ())
      (fun p => (hnnCompiledClockCountWithWork p.width p.rounds).1) := by
  let G := hnnFiniteClockCount_polytime
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  have h := G.outputsFun (hnnCompiledClockCountInput p)
  have he := (hnnCompiledClockCountWithWork_spec p.width p.rounds).1
  change (hnnCompiledClockCountWithWork p.width p.rounds).1 =
    (hnnFiniteClockTrace (hnnCompiledClockCountInput p).width (hnnCompiledClockCountInput p).fuel
      (hnnCompiledClockCountInput p).config).length+1 at he
  rw [← he] at h
  exact h

private def hnnClockFuelExpression : UnaryArithmetic :=
  let L := UnaryArithmetic.input
  .add (.add (.mul (.add (.mul (.constant 4) L) (.constant 3)) (.mul L L)) (.mul (.constant 4) L))
    (.constant 2)

private theorem hnnClockFuelExpression_exact (L : ℕ) :
    hnnClockFuelExpression.eval L=hnnClockScanLimit L := by
  simp only [hnnClockFuelExpression,UnaryArithmetic.eval,hnnClockScanLimit,pow_two]

def hnnCompiledClockRawEncoding (p : HNNCompiledClockMachineInput) : List HNNClockLetter :=
  hnnClockTapeWord (countStart (hnnCompiledClockCountInput p))

private def clockCellUnit : HNNClockLetter → Option Unit
  | .inl _ => some ()
  | .inr _ => none

private theorem clockCellUnit_count (s : HNNClockTapeState) :
    (hnnClockTapeWord s).filterMap clockCellUnit=List.replicate s.cells.length () := by
  simp only [hnnClockTapeWord,clockFlushWord,List.filterMap_append,List.filterMap_map,Function.comp_def,clockCellUnit,
    List.filterMap_eq_map',List.map_const',List.filterMap_replicate,tick,flush,List.filterMap_cons,List.filterMap_nil,
    List.nil_append,List.append_nil]

/-- Count the physical cells in the clock tape before generating the fuel. -/
noncomputable def hnnClockRawLength_polytime :
    TM2ComputableInPolyTime hnnCompiledClockRawEncoding (fun n => List.replicate n ())
      (fun p => 2*p.width*p.rounds) := by
  let F := wordFilterMap_polytime clockCellUnit ()
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have hc : (countStart (hnnCompiledClockCountInput p)).cells.length=2*p.width*p.rounds := by
    simp only [countStart,hnnCompiledClockCountInput,finiteClockTape,clockCellSuffix,List.length_map,List.length_range']
  simpa only [hnnCompiledClockRawEncoding,clockCellUnit_count,hc] using
    F.outputsFun (hnnCompiledClockRawEncoding p)

private noncomputable def hnnClockFuel_polytime :
    TM2ComputableInPolyTime hnnCompiledClockRawEncoding (fun n => List.replicate n ())
      (fun p => hnnClockScanLimit (2*p.width*p.rounds)) := by
  let G := machineComposition_polytime hnnClockRawLength_polytime (unaryArithmetic_polytime hnnClockFuelExpression) ()
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,hnnClockFuelExpression_exact,unaryArithmeticWord] using G.outputsFun p

/-- Produce the scan fuel by counting the annotated initial clock cells and
evaluating the cubic bound on tape. -/
noncomputable def hnnCompiledClockPrepare_polytime :
    TM2ComputableInPolyTime hnnCompiledClockRawEncoding hnnCompiledClockCountEncoding id := by
  let I := wordFilterMap_polytime (fun a : HNNClockLetter => some a) flush
  let B : TM2ComputableInPolyTime hnnCompiledClockRawEncoding hnnCompiledClockRawEncoding id := by
    refine {toTM2ComputableAux:=I.toTM2ComputableAux,time:=I.time,outputsFun:=?_}
    intro p
    simpa only [List.filterMap_some,id] using I.outputsFun (hnnCompiledClockRawEncoding p)
  let F := machineEncodedFanout_polytime hnnClockFuel_polytime B flush () flush
  let letter : Unit ⊕ HNNClockLetter → Option (Option HNNClockLetter) :=
    Sum.elim (fun _ => some none) (fun a => some (some a))
  let G := machineComposition_polytime F (wordFilterMap_polytime letter none) (.inl ())
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  have he : hnnCompiledClockCountEncoding p=
      List.replicate (hnnClockScanLimit (2*p.width*p.rounds)) none++(hnnCompiledClockRawEncoding p).map some := rfl
  have hf (n : ℕ) : (List.replicate n (.inl () : Unit ⊕ HNNClockLetter)).filterMap letter=
      List.replicate n none :=
    List.filterMap_replicate_of_some (show letter (.inl ())=some none from rfl)
  simpa only [Function.comp_def,id,List.map_replicate,List.filterMap_append,hf,List.filterMap_map,letter,
    Sum.elim_inr,List.filterMap_eq_map',he] using G.outputsFun p

/-- Count the compiled HNN history from the annotated initial geometry,
with the clock fuel computed on tape. -/
noncomputable def hnnCompiledClockRawCount_polytime :
    TM2ComputableInPolyTime hnnCompiledClockRawEncoding (fun n => List.replicate n ())
      (fun p => (hnnCompiledClockCountWithWork p.width p.rounds).1) := by
  let F := machineComposition_polytime hnnCompiledClockPrepare_polytime hnnCompiledClockCount_polytime none
  exact F

private def hnnClockBlockFirst (initial : Bool) : HNNClockCell × HNNClockCell :=
  ((.firstPair,if initial then .active else .unborn),(.interiorDivider,if initial then .idle else .unborn))

private def hnnClockBlockInterior (initial : Bool) : HNNClockCell × HNNClockCell :=
  ((.interiorPair,if initial then .data else .unborn),(.interiorDivider,if initial then .idle else .unborn))

private def hnnClockBlockLast (initial : Bool) : HNNClockCell × HNNClockCell :=
  ((.lastPair,if initial then .data else .unborn),(.blockDivider,.unborn))

private def clockCellPair {A : Type} (p : A × A) : List A := [p.1,p.2]

private def hnnClockBlock (w : ℕ) (initial : Bool) : List HNNClockCell :=
  (hnnClockBlockFirst initial::List.replicate (w-2) (hnnClockBlockInterior initial)++[hnnClockBlockLast initial]).flatMap
    clockCellPair

private theorem clockCellSuffix_append (w : ℕ) (c : ℕ → HNNLabel) (i a b : ℕ) :
    clockCellSuffix w c i (a+b)=clockCellSuffix w c i a++clockCellSuffix w c (i+a) b := by
  simp only [clockCellSuffix,← List.range'_append_1,List.map_append]

private theorem clockCellSuffix_pairs (w : ℕ) (c : ℕ → HNNLabel) (i n : ℕ) :
    clockCellSuffix w c (2*i) (2*n)=
      (List.range' i n).flatMap (fun j => [hnnTaggedClockCell w c (2*j),hnnTaggedClockCell w c (2*j+1)]) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2+2*n by omega,clockCellSuffix_append,show 2*i+2=2*(i+1) by omega,ih]
    simp only [List.range'_succ,List.flatMap_cons]
    rfl

private theorem hnnClockPosition_mod (w k j : ℕ) :
    hnnBondPosition w ((2*w)*k+j)=hnnBondPosition w j := by
  have hc : (2*w*k)%2=0 := by
    rw [Nat.mul_assoc]
    simp
  have h₂ : (2*w*k+j)%2=j%2 := by rw [Nat.add_mod,hc,Nat.zero_add,Nat.mod_mod]
  have h (x : ℕ) : (2*w*k+x)%(2*w)=x%(2*w) := by
    rw [Nat.add_mod,Nat.mul_mod_right,Nat.zero_add,Nat.mod_mod]
  simp only [hnnBondPosition,h₂,h,Nat.add_assoc]

private theorem hnnClockLabel_block (w k j : ℕ) (hw : 2 ≤ w) :
    hnnInitialConfiguration w ((2*w)*k+j)=if k=0 then hnnInitialConfiguration w j else .unborn := by
  by_cases hk : k=0
  · simp [hk]
  · have hh : 2*w ≤ 2*w*k := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hk)
    simp [hnnInitialConfiguration,hk,show w≠0 by omega,show 2*w ≤ 2*w*k+j+1 by omega]

private theorem hnnClockPair_inBlock (w k i : ℕ) (hw : 2 ≤ w) (hi : i < w) :
    (hnnTaggedClockCell w (hnnInitialConfiguration w) (2*(k*w+i)),
      hnnTaggedClockCell w (hnnInitialConfiguration w) (2*(k*w+i)+1))=
      if i=0 then hnnClockBlockFirst (k==0)
      else if i+1=w then hnnClockBlockLast (k==0) else hnnClockBlockInterior (k==0) := by
  rw [show 2*(k*w+i)=2*w*k+2*i by ring,show 2*w*k+2*i+1=2*w*k+(2*i+1) by omega]
  simp only [hnnTaggedClockCell,hnnClockPosition_mod,hnnClockLabel_block _ _ _ hw]
  by_cases h0 : i=0
  · subst i
    have h1 : 1%(2*w)=1 := Nat.mod_eq_of_lt (by omega)
    have h2 : 2%(2*w)=2 := Nat.mod_eq_of_lt (by omega)
    by_cases hk : k=0 <;> simp [h1,h2,hnnBondPosition,hnnInitialConfiguration,hnnClockBlockFirst,hk,
      show ¬2*w≤2 by omega,show ¬2*w≤1 by omega]
  · have he : (2*i)%2=0 := by omega
    have ho : (2*i+1)%2≠0 := by omega
    have hm : (2*i)%(2*w)=2*i := Nat.mod_eq_of_lt (by omega)
    have hn : 2*i≠0 := by omega
    have hN : 2*i+1≠0 := by omega
    have hLe : ¬2*w ≤ 2*i+1 := by omega
    by_cases hLast : i+1=w
    · have hM : (2*i+2)%(2*w)=0 := by rw [show 2*i+2=2*w by omega,Nat.mod_self]
      by_cases hk : k=0 <;> simp [hnnBondPosition,hnnInitialConfiguration,hnnClockBlockLast,
        h0,hLast,he,ho,hm,hn,hN,hLe,hM,show 2*w≤2*i+1+1 by omega,hk]
    · have hM : (2*i+2)%(2*w)=2*i+2 := Nat.mod_eq_of_lt (by omega)
      by_cases hk : k=0 <;> simp [hnnBondPosition,hnnInitialConfiguration,hnnClockBlockInterior,
        h0,hLast,he,ho,hm,hn,hN,hLe,hM,show 2*i+2≠0 by omega,show ¬2*w≤2*i+1+1 by omega,hk]

private theorem clockBlock_exact (w k : ℕ) (hw : 2 ≤ w) :
    clockCellSuffix w (hnnInitialConfiguration w) (2*w*k) (2*w)=hnnClockBlock w (k==0) := by
  rw [show 2*w*k=2*(k*w) by ring,clockCellSuffix_pairs]
  have hR : List.range' (k*w) w=(List.range w).map (fun i => k*w+i) := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp [List.getElem_range']
  rw [hR,List.flatMap_map]
  let f (i : ℕ) :=
    if i=0 then hnnClockBlockFirst (k==0)
    else if i+1=w then hnnClockBlockLast (k==0) else hnnClockBlockInterior (k==0)
  have he : (List.range w).flatMap (fun i => [hnnTaggedClockCell w (hnnInitialConfiguration w) (2*(k*w+i)),
        hnnTaggedClockCell w (hnnInitialConfiguration w) (2*(k*w+i)+1)])=
      (List.range w).flatMap (clockCellPair ∘ f) := by
    apply List.flatMap_congr
    intro i hi
    have h := hnnClockPair_inBlock w k i hw (List.mem_range.mp hi)
    exact congrArg clockCellPair h
  have hh : ((List.range w).map f).flatMap clockCellPair=(List.range w).flatMap (clockCellPair ∘ f) :=
    List.flatMap_map f clockCellPair (List.range w)
  rw [he,← hh,hnnClockBlock]
  apply congrArg (List.flatMap clockCellPair)
  have heR : List.range w=(0::(List.range (w-2)).map Nat.succ)++[w-2+1] := by
    conv_lhs => rw [show w=(w-2+1)+1 by omega,List.range_succ,List.range_succ_eq_map]
  rw [heR]
  simp only [List.map_append,List.map_cons,List.map_nil,List.map_map,Function.comp_def,f,ite_true,
    show (w-2+1:ℕ)≠0 by omega,show w-2+1+1=w by omega,List.cons_append]
  apply congrArg (List.cons _)
  apply congrArg (·++[hnnClockBlockLast (k==0)])
  have hmap := List.map_const' (l := List.range (w-2)) (b := hnnClockBlockInterior (k==0))
  rw [List.length_range] at hmap
  rw [← hmap]
  apply List.map_congr_left
  intro i hi
  have hb := List.mem_range.mp hi
  simp [show i+1+1≠w by omega]

private theorem clockBlocks_exact (w rounds k : ℕ) (hw : 2 ≤ w) :
    clockCellSuffix w (hnnInitialConfiguration w) (2*w*k) (2*w*rounds)=
      (List.range' k rounds).flatMap (fun i => hnnClockBlock w (i==0)) := by
  induction rounds generalizing k with
  | zero => simp [clockCellSuffix]
  | succ rounds ih =>
    rw [show 2*w*(rounds+1)=2*w+2*w*rounds by ring,clockCellSuffix_append,clockBlock_exact w k hw,
      show 2*w*k+2*w=2*w*(k+1) by ring,ih]
    simp only [List.range'_succ,List.flatMap_cons]

private def hnnBlockScanStep (initial : Bool) : Bool ⊕ Unit → Bool × Option (HNNClockCell × HNNClockCell)
  | .inl b => (b,some (hnnClockBlockFirst b))
  | .inr _ => (initial,some (hnnClockBlockInterior initial))

private def hnnBlockScanEnd (initial : Bool) : Option (HNNClockCell × HNNClockCell) :=
  some (hnnClockBlockLast initial)

private def hnnBlockEncoding (p : ℕ × Bool) : List (Bool ⊕ Unit) :=
  framedRow (List.replicate (p.1-2) ()) [p.2]

private theorem hnnBlockScan_exact (p : ℕ × Bool) :
    columnScan hnnBlockScanStep (fun b => (hnnBlockScanEnd b).toList) false (hnnBlockEncoding p)=
      hnnClockBlockFirst p.2::List.replicate (p.1-2) (hnnClockBlockInterior p.2)++[hnnClockBlockLast p.2] := by
  have hc (n : ℕ) :
      columnScan hnnBlockScanStep (fun b => (hnnBlockScanEnd b).toList) p.2 (List.replicate n (.inr ()))=
        List.replicate n (hnnClockBlockInterior p.2)++[hnnClockBlockLast p.2] := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (List.cons (hnnClockBlockInterior p.2)) ih
  have he : hnnBlockEncoding p=.inl p.2::List.replicate (p.1-2) (.inr ()) := by
    simp only [hnnBlockEncoding,framedRow,List.map_cons,List.map_nil,List.singleton_append,List.map_replicate]
  rw [he]
  change hnnClockBlockFirst p.2::columnScan hnnBlockScanStep (fun b => (hnnBlockScanEnd b).toList) p.2
    (List.replicate (p.1-2) (.inr ()))=_
  rw [hc]
  rfl

private noncomputable def hnnClockBlock_polytime :
    TM2ComputableInPolyTime hnnBlockEncoding (fun xs => xs) (fun p => hnnClockBlock p.1 p.2) := by
  let z := hnnClockBlockLast false
  let A := columnScanOptional_polytime false hnnBlockScanStep hnnBlockScanEnd z
  let B := machineComposition_polytime A (wordReverse_polytime z) z
  let C := machineComposition_polytime B (wordExpandTwo_polytime (fun x : HNNClockCell × HNNClockCell =>
    (some x.1,some x.2)) z.1) z
  refine {toTM2ComputableAux:=C.toTM2ComputableAux,time:=C.time,outputsFun:=?_}
  intro p
  have he : (columnScan hnnBlockScanStep (fun b => (hnnBlockScanEnd b).toList) false (hnnBlockEncoding p)).flatMap
      (fun x => (some x.1,some x.2).1.toList++(some x.1,some x.2).2.toList)=hnnClockBlock p.1 p.2 := by
    rw [hnnBlockScan_exact p]
    rfl
  simpa only [Function.comp_def,List.reverse_reverse,he] using C.outputsFun (hnnBlockEncoding p)

private def hnnClockBlockRows (p : HNNCompiledClockMachineInput) : List (List Bool) :=
  [true]::List.replicate (p.rounds-1) [false]

private def hnnClockBlockFrame (p : HNNCompiledClockMachineInput) : List Unit × List (List Bool) :=
  (List.replicate (p.width-2) (),hnnClockBlockRows p)

def hnnClockGeometryEncoding (p : HNNCompiledClockMachineInput) : List (Unit ⊕ Option Bool) :=
  rowFrameTaggedEncoding (hnnClockBlockFrame p)

theorem hnnClockGeometryEncoding_exact (p : HNNCompiledClockMachineInput) :
    hnnClockGeometryEncoding p=List.replicate (p.width-2) (.inl ())++
      [.inr (some true),.inr none]++
      (List.replicate (p.rounds-1) ([.inr (some false),.inr none] : List (Unit ⊕ Option Bool))).flatten := by
  simp only [hnnClockGeometryEncoding,rowFrameTaggedEncoding,hnnClockBlockFrame,hnnClockBlockRows,
    List.map_replicate,encodedRows,List.flatMap_cons,List.map_append,List.map_cons,List.map_nil,List.flatMap_replicate,
    List.nil_append,List.cons_append,List.append_assoc,List.map_flatten,List.map_replicate,id]

private def hnnClockBlockInputs (p : HNNCompiledClockMachineInput) : List (ℕ × Bool) :=
  (p.width,true)::List.replicate (p.rounds-1) (p.width,false)

private theorem hnnClockBlockRows_encoding (p : HNNCompiledClockMachineInput) :
    encodedRows id ((hnnClockBlockFrame p).2.map (framedRow (hnnClockBlockFrame p).1))=
      encodedRows hnnBlockEncoding (hnnClockBlockInputs p) := by
  simp only [hnnClockBlockFrame,hnnClockBlockRows,hnnClockBlockInputs,hnnBlockEncoding,
    List.map_cons,List.map_replicate,encodedRows,List.flatMap_cons,List.flatMap_replicate,id]

private theorem hnnClockBlockInputs_exact (p : HNNCompiledClockMachineInput) :
    hnnClockBlockInputs p=(List.range p.rounds).map (fun j => (p.width,j==0)) := by
  have h : p.rounds=p.rounds-1+1 := by have := p.roundsPositive; omega
  conv_rhs => rw [h,List.range_succ_eq_map,List.map_cons,List.map_map]
  have hb (i : ℕ) : (i.succ==0)=false := rfl
  simp only [hnnClockBlockInputs,beq_self_eq_true,Function.comp_def,hb,List.map_const',List.length_range]

private theorem hnnClockInitialCells_exact (p : HNNCompiledClockMachineInput) :
    ((hnnClockBlockInputs p).map (fun q => hnnClockBlock q.1 q.2)).flatten=
      (countStart (hnnCompiledClockCountInput p)).cells := by
  let L := 2*p.width*p.rounds
  have hLen : 2*p.width≤L := Nat.le_mul_of_pos_right _ p.roundsPositive
  have hTail (j : ℕ) (hj : L≤j) : hnnInitialConfiguration p.width j=.unborn := by
    have := p.widthValid
    simp [hnnInitialConfiguration,show j≠0 by omega,show 2*p.width≤j+1 by omega]
  have hR := hnnClockWord_roundTrip (length := L) (hnnInitialConfiguration p.width) hTail
  change _=clockCellSuffix p.width (hnnClockWordRead (hnnClockWordEncode L (hnnInitialConfiguration p.width))) 0 L
  rw [hR]
  have hC := clockBlocks_exact p.width p.rounds 0 p.widthValid
  simp only [Nat.mul_zero,← List.range_eq_range'] at hC
  rw [hC,hnnClockBlockInputs_exact,List.map_map,List.flatten_eq_flatMap,List.flatMap_map]
  rfl

private noncomputable def clockGeometryFinish_polytime :
    TM2ComputableInPolyTime (encodedRows (id : List HNNClockCell → List HNNClockCell)) (fun xs => xs)
      (fun xs => hnnClockTapeWord ⟨xs.flatten,1⟩) := by
  let F := wordFilterMap_polytime (fun x : Option HNNClockCell => x.map (Sum.inl : HNNClockCell → HNNClockLetter)) flush
  let A := machineComposition_polytime F (wordAppendOne_polytime flush) flush
  let B := machineComposition_polytime A (wordAppendOne_polytime flush) flush
  let R := wordReverse_polytime flush
  let C := machineComposition_polytime (machineComposition_polytime B R flush)
    (machineComposition_polytime (wordAppendOne_polytime tick) R flush) flush
  refine {toTM2ComputableAux:=C.toTM2ComputableAux,time:=C.time,outputsFun:=?_}
  intro xs
  have hf : (encodedRows id xs).filterMap (fun x => x.map (Sum.inl : HNNClockCell → HNNClockLetter))=
      xs.flatten.map Sum.inl := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change ((x.map some++[none])++encodedRows id xs).filterMap _=(x++xs.flatten).map Sum.inl
      rw [List.filterMap_append,ih]
      simp [List.filterMap_eq_map']
  simp only [Function.comp_def,List.reverse_append,List.reverse_cons,List.reverse_nil,List.reverse_reverse,
    List.nil_append,List.singleton_append,List.append_assoc,List.cons_append] at *
  have h := C.outputsFun (encodedRows id xs)
  simpa only [Function.comp_def,hf,hnnClockTapeWord,List.replicate_one,clockFlushWord,List.reverse_append,List.reverse_cons,
    List.reverse_nil,List.reverse_reverse,List.nil_append,List.singleton_append,List.append_assoc,List.cons_append]
    using h

/-- Construct the entire annotated clock from one unary width and one unary
round count, generating each initial label and bond position on the tape. -/
noncomputable def hnnClockGeometry_polytime :
    TM2ComputableInPolyTime hnnClockGeometryEncoding hnnCompiledClockRawEncoding id := by
  let F := machineRowFrameTagged_polytime (A := Bool) ()
  let A : TM2ComputableInPolyTime hnnClockGeometryEncoding (encodedRows hnnBlockEncoding) hnnClockBlockInputs := by
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    have h := F.outputsFun (hnnClockBlockFrame p)
    rw [hnnClockBlockRows_encoding] at h
    exact h
  let B := machineMapRows_polytime hnnClockBlock_polytime (.inr ())
  let C := machineComposition_polytime (machineComposition_polytime A B none) clockGeometryFinish_polytime none
  refine {toTM2ComputableAux:=C.toTM2ComputableAux,time:=C.time,outputsFun:=?_}
  intro p
  have h := C.outputsFun p
  have he : hnnClockTapeWord ⟨((hnnClockBlockInputs p).map (fun q => hnnClockBlock q.1 q.2)).flatten,1⟩=
      hnnCompiledClockRawEncoding p := by
    rw [hnnClockInitialCells_exact]
    rfl
  simpa only [Function.comp_def,he,id] using h

/-- The uniform HNN clock counter, including generation of the initial clock
geometry and the scan fuel. -/
noncomputable def hnnCompiledClockFromSize_polytime :
    TM2ComputableInPolyTime hnnClockGeometryEncoding (fun n => List.replicate n ())
      (fun p => (hnnCompiledClockCountWithWork p.width p.rounds).1) := by
  let F := machineComposition_polytime hnnClockGeometry_polytime hnnCompiledClockRawCount_polytime flush
  exact F

private def positionCell : HNNClockLetter → Option HNNBondPosition
  | .inl a => some a.1
  | .inr _ => none

def hnnClockPositions (p : HNNCompiledClockMachineInput) : List HNNBondPosition :=
  (List.range (2*p.width*p.rounds)).map (hnnBondPosition p.width)

theorem hnnClockPositions_exact (p : HNNCompiledClockMachineInput) :
    (hnnCompiledClockRawEncoding p).filterMap positionCell=hnnClockPositions p := by
  simp only [hnnCompiledClockRawEncoding,hnnClockTapeWord,countStart,finiteClockTape,
    clockFlushWord,List.replicate_one,List.singleton_append,List.filterMap_cons,List.filterMap_append,
    positionCell,tick,flush,List.filterMap_map,Function.comp_def,List.filterMap_none,List.filterMap_nil,
    List.nil_append,List.append_nil,List.filterMap_eq_map',List.map_map,clockCellSuffix,hnnTaggedClockCell,
    hnnClockPositions,hnnCompiledClockCountInput,← List.range_eq_range']

/-- Read the geometric position class of each cell from the generated
clock tape, in physical chain order. -/
noncomputable def hnnClockPositions_polytime :
    TM2ComputableInPolyTime hnnCompiledClockRawEncoding id hnnClockPositions := by
  let F := wordFilterMap_polytime positionCell .firstPair
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  simpa only [hnnClockPositions_exact,id] using F.outputsFun (hnnCompiledClockRawEncoding p)

end QMA1D

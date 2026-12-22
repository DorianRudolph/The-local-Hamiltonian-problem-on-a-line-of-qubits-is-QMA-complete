import QMA1D.HNNDyadicSchedule
import QMA1D.BinaryCircuitRoutingMachine
import QMA1D.TuringMachineWordExpand
import QMA1D.TuringMachineRowFrame
import QMA1D.HNNClockTapeMachine

/-! Emit the HNN schedule in blocks of odd bond positions. Even positions
always carry the identity, so they need no entry on the tape. -/

namespace QMA1D

open Turing

private abbrev ScheduleLetter := Bool ⊕ Option CircuitAdjacentGate

private structure ScheduleRow where
  width : ℕ
  bond : ℕ
  gate : Option CircuitAdjacentGate
  inRange : bond < width

private def scheduleRowEncoding (r : ScheduleRow) : List ScheduleLetter :=
  .inr r.gate::((List.replicate r.bond true++List.replicate (r.width-r.bond) false).map Sum.inl)

private def scheduleRowOutput (r : ScheduleRow) : List (Option CircuitAdjacentGate) :=
  List.replicate r.bond none++(r.gate::List.replicate (r.width-r.bond-1) none)

private def scheduleStep (s : Option CircuitAdjacentGate) (c : ScheduleLetter) :
    Option CircuitAdjacentGate × Option (Option CircuitAdjacentGate) :=
  match c with
  | .inr g => (g,none)
  | .inl true => (s,some none)
  | .inl false => (none,some s)

private theorem scheduleNilColumns (n : ℕ) :
    columnScan scheduleStep (fun _ => []) none (List.replicate n (Sum.inl false))=List.replicate n none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change none::columnScan scheduleStep (fun _ => []) none (List.replicate n (Sum.inl false))=_
    rw [ih]
    rfl

private theorem scheduleMarkedColumns (n m : ℕ) (g : Option CircuitAdjacentGate) :
    columnScan scheduleStep (fun _ => []) g
      (List.replicate n (Sum.inl true)++List.replicate (m+1) (Sum.inl false))=
      List.replicate n none++g::List.replicate m none := by
  induction n with
  | zero =>
    change g::columnScan scheduleStep (fun _ => []) none (List.replicate m (Sum.inl false))=_
    rw [scheduleNilColumns]
    rfl
  | succ n ih =>
    change none::columnScan scheduleStep (fun _ => []) g
      (List.replicate n (Sum.inl true)++List.replicate (m+1) (Sum.inl false))=_
    rw [ih]
    rfl

private theorem scheduleRow_exact (r : ScheduleRow) :
    columnScan scheduleStep (fun _ => []) none (scheduleRowEncoding r)=scheduleRowOutput r := by
  have he : r.width-r.bond=r.width-r.bond-1+1 := by have := r.inRange; omega
  unfold scheduleRowEncoding scheduleRowOutput
  simp only [columnScan,scheduleStep,Option.toList,List.nil_append,List.map_append,List.map_replicate]
  conv_lhs => rw [he]
  exact scheduleMarkedColumns r.bond (r.width-r.bond-1) r.gate

private noncomputable def scheduleRow_polytime :
    TM2ComputableInPolyTime scheduleRowEncoding (fun x : List (Option CircuitAdjacentGate) => x) scheduleRowOutput := by
  let F := columnScanOptional_polytime none scheduleStep (fun _ => none) (none : Option CircuitAdjacentGate)
  let G := machineComposition_polytime F (wordReverse_polytime (none : Option CircuitAdjacentGate)) none
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,id,Option.toList,List.reverse_reverse,scheduleRow_exact] using G.outputsFun (scheduleRowEncoding p)

structure HNNGateScheduleInput where
  width : ℕ
  widthValid : 2 ≤ width
  gates : FiniteAdjacentCircuit width

private def scheduleRows (p : HNNGateScheduleInput) : List ScheduleRow :=
  ⟨p.width,0,none,by have := p.widthValid; omega⟩::
    p.gates.map (fun a => ⟨p.width,a.1.val,some a.2,by have := a.1.isLt; omega⟩)

def hnnGateScheduleEncoding (p : HNNGateScheduleInput) : List (Option ScheduleLetter) :=
  encodedRows scheduleRowEncoding (scheduleRows p)

def hnnGateScheduleBlocks (p : HNNGateScheduleInput) : List (List (Option CircuitAdjacentGate)) :=
  (scheduleRows p).map scheduleRowOutput

/-- Compute one schedule block for each sweep. Each block contains the odd
bond positions, in order, and `none` denotes the identity. -/
noncomputable def hnnGateSchedule_polytime :
    TM2ComputableInPolyTime hnnGateScheduleEncoding (encodedRows (id : List (Option CircuitAdjacentGate) → _))
      hnnGateScheduleBlocks :=
  let G := machineMapRows_polytime scheduleRow_polytime (.inr none)
  {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=fun p => G.outputsFun (scheduleRows p)}

private theorem scheduleRow_length (r : ScheduleRow) : (scheduleRowOutput r).length=r.width := by
  have h := r.inRange
  simp only [scheduleRowOutput,List.length_append,List.length_replicate,List.length_cons]
  omega

private theorem replicateTail_at {A : Type} (x y : A) (n i : ℕ) (h : 0 < i)
    (hi : i < (x::List.replicate n y).length) :
    (x::List.replicate n y)[i]'hi=y := by
  cases i with
  | zero => omega
  | succ i => simp only [List.getElem_cons_succ,List.getElem_replicate]

private theorem scheduleRow_at (r : ScheduleRow) (j : ℕ) (h : j < r.width) :
    (scheduleRowOutput r)[j]'(by simpa only [scheduleRow_length] using h)=if j=r.bond then r.gate else none := by
  by_cases hb : j < r.bond
  · have hn : j≠r.bond := by omega
    simp only [hn,ite_false]
    unfold scheduleRowOutput
    rw [List.getElem_append_left (by simpa only [List.length_replicate] using hb),
      List.getElem_replicate]
  · have hb' : (List.replicate r.bond (none : Option CircuitAdjacentGate)).length ≤ j := by simpa using hb
    unfold scheduleRowOutput
    rw [List.getElem_append_right hb']
    simp only [List.length_replicate]
    by_cases he : j=r.bond
    · simp [he]
    · simp only [he,ite_false]
      exact replicateTail_at _ _ _ _ (by omega) _

/-- Every stored odd slot after the initialization sweep agrees with the
paper's physical schedule. -/
theorem hnnGateScheduleBlocks_at (p : HNNGateScheduleInput) (r : Fin p.gates.length) (j : Fin p.width) :
    ((hnnGateScheduleBlocks p)[r.val+1]?).bind (fun block => block[j.val]?)=
      some (hnnWireGateSlot p.width p.gates (2*p.width*(r.val+1)+(2*j.val+1))) := by
  let row : ScheduleRow := ⟨p.width,p.gates[r.val].1.val,some p.gates[r.val].2,by have := p.gates[r.val].1.isLt; omega⟩
  have hJ : 2*j.val+1 < 2*p.width := by have := j.isLt; omega
  have hrow : (hnnGateScheduleBlocks p)[r.val+1]?=some (scheduleRowOutput row) := by
    simp only [hnnGateScheduleBlocks,scheduleRows,List.map_cons,List.getElem?_cons_succ,List.getElem?_map,
      List.getElem?_eq_getElem r.isLt,Option.map_some,row]
  rw [hrow,Option.bind_some,List.getElem?_eq_getElem (by simpa only [scheduleRow_length] using j.isLt),
    scheduleRow_at row j.val j.isLt,hnnWireGateSlot_later p.width p.widthValid p.gates r _ hJ]
  have he : (2*j.val+1=2*p.gates[r.val].1.val+1) ↔ j.val=p.gates[r.val].1.val := by omega
  simp only [row,he]

/-- The first block is the identity sweep used to apply the initial checks. -/
theorem hnnGateScheduleBlocks_first (p : HNNGateScheduleInput) :
    (hnnGateScheduleBlocks p).head?=some (List.replicate p.width none) := by
  have h : p.width=1+(p.width-1) := by have := p.widthValid; omega
  simp only [hnnGateScheduleBlocks,scheduleRows,List.map_cons,List.head?,scheduleRowOutput,Nat.sub_zero,
    List.replicate_zero,List.nil_append]
  conv_rhs => rw [h,Nat.add_comm,List.replicate_succ]

theorem hnnGateSchedule_even {α : Type} (w : ℕ) (g : List (Fin (w-1) × α)) (i : ℕ) :
    hnnWireGateSlot w g (2*i)=none := by
  simp only [hnnWireGateSlot]
  split
  · rfl
  · cases h : g[2*i/(2*w)-1]? with
    | none => rfl
    | some a =>
      have he : (2*i)%(2*w)=(i%w)*2 := by rw [Nat.mul_comm 2 i,Nat.mul_comm 2 w,Nat.mul_mod_mul_right]
      simp only [Option.bind_some,he]
      exact ite_eq_right (by omega)

private abbrev ScheduleAddress := Unit ⊕ Option CircuitAdjacentGate
private abbrev ScheduleRawLetter := ScheduleAddress ⊕ Unit
private abbrev ScheduleFramedLetter := Unit ⊕ Option ScheduleAddress

private def scheduleAddressRow (r : ScheduleRow) : List ScheduleAddress :=
  List.replicate r.bond (.inl ())++[.inr r.gate]

private def scheduleAddressFrame (p : HNNGateScheduleInput) : List Unit × List (List ScheduleAddress) :=
  (List.replicate p.width (),(scheduleRows p).map scheduleAddressRow)

def hnnAdjacentScheduleEncoding (p : HNNGateScheduleInput) : List (Unit ⊕ AdjacentGateLetter) :=
  (List.replicate p.width ()).map Sum.inl++(adjacentCircuitWord p.gates).map Sum.inr

private def scheduleWireExpand : AdjacentGateLetter → Option ScheduleFramedLetter × Option ScheduleFramedLetter
  | .inl _ => (some (.inr (some (.inl ()))),none)
  | .inr g => (some (.inr (some (.inr (some g)))),some (.inr none))

private theorem scheduleWireExpand_exact {w : ℕ} (gs : FiniteAdjacentCircuit w) :
    (adjacentCircuitWord gs).flatMap (fun x => (scheduleWireExpand x).1.toList++(scheduleWireExpand x).2.toList)=
      (encodedRows (fun g : Fin (w-1) × CircuitAdjacentGate =>
        List.replicate g.1.val (Sum.inl () : ScheduleAddress)++[.inr (some g.2)]) gs).map Sum.inr := by
  simp only [adjacentCircuitWord,List.flatMap_assoc,encodedRows,List.map_flatMap]
  apply List.flatMap_congr
  intro g _
  have h (n : ℕ) :
      (List.replicate n ([.inr (some (.inl ()))] : List ScheduleFramedLetter)).flatten=
        List.replicate n (.inr (some (.inl ()))) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [List.replicate_succ,List.flatten_cons,List.singleton_append,ih]
  simp only [adjacentGateWord,List.flatMap_append,List.flatMap_replicate,List.flatMap_cons,List.flatMap_nil,
    scheduleWireExpand,Option.toList,List.map_append,List.map_replicate,List.map_cons,List.map_nil,List.nil_append,
    List.append_nil,List.append_assoc,List.cons_append,List.singleton_append,h]

private noncomputable def scheduleFramePrepare_polytime :
    TM2ComputableInPolyTime hnnAdjacentScheduleEncoding rowFrameTaggedEncoding scheduleAddressFrame := by
  let z : ScheduleFramedLetter := .inl ()
  let F := wordFilterMap_polytime (fun a : Unit => some (Sum.inl a : ScheduleFramedLetter)) z
  let G := machineComposition_polytime F (wordAppendOne_polytime (.inr (some (.inr none)) : ScheduleFramedLetter)) z
  let H := machineComposition_polytime G (wordAppendOne_polytime (.inr none : ScheduleFramedLetter)) z
  let A : TM2ComputableInPolyTime (fun n => List.replicate n ()) (fun xs => xs)
      (fun n => List.replicate n z++[.inr (some (.inr none)),.inr none]) := by
    refine {toTM2ComputableAux:=H.toTM2ComputableAux,time:=H.time,outputsFun:=?_}
    intro n
    simpa only [Function.comp_def,List.filterMap_eq_map',List.map_replicate,List.append_assoc,List.singleton_append,z]
      using H.outputsFun (List.replicate n ())
  let B := wordExpandTwo_polytime scheduleWireExpand z
  let C : TM2ComputableInPolyTime (fun p : HNNGateScheduleInput => List.replicate p.width ()) (fun xs => xs)
      (fun p => List.replicate p.width z++[.inr (some (.inr none)),.inr none]) :=
    {toTM2ComputableAux:=A.toTM2ComputableAux,time:=A.time,outputsFun:=fun p => A.outputsFun p.width}
  let D : TM2ComputableInPolyTime (fun p : HNNGateScheduleInput => adjacentCircuitWord p.gates) (fun xs => xs)
      (fun p => (adjacentCircuitWord p.gates).flatMap
        (fun x => (scheduleWireExpand x).1.toList++(scheduleWireExpand x).2.toList)) :=
    {toTM2ComputableAux:=B.toTM2ComputableAux,time:=B.time,outputsFun:=fun p => B.outputsFun (adjacentCircuitWord p.gates)}
  let J := machineEncodedAppend_polytime C D () (.inl ()) z
  refine {toTM2ComputableAux:=J.toTM2ComputableAux,time:=J.time,outputsFun:=?_}
  intro p
  have he : rowFrameTaggedEncoding (scheduleAddressFrame p)=
      (List.replicate p.width z++[.inr (some (.inr none)),.inr none])++
        (encodedRows (fun g : Fin (p.width-1) × CircuitAdjacentGate =>
          List.replicate g.1.val (Sum.inl () : ScheduleAddress)++[.inr (some g.2)]) p.gates).map Sum.inr := by
    simp only [scheduleAddressFrame,rowFrameTaggedEncoding,scheduleRows,scheduleAddressRow,encodedRows,List.map_cons,
      List.flatMap_cons,List.flatMap_map,List.map_append,List.map_replicate,List.map_map,Function.comp_def,id,z,
      List.replicate_zero,List.nil_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append]
  simpa only [scheduleWireExpand_exact,hnnAdjacentScheduleEncoding,he,id] using J.outputsFun p

private def scheduleGateLetter : ScheduleRawLetter → Option ScheduleLetter
  | .inl (.inr g) => some (.inr g)
  | _ => none

private def scheduleAddressLetter : ScheduleRawLetter → Option (Bool ⊕ Bool)
  | .inl (.inl _) => some (.inl true)
  | .inr _ => some (.inr true)
  | .inl (.inr _) => none

private theorem scheduleZippedColumns (b w : ℕ) (h : b ≤ w) :
    (zipWithDefaults false false (List.replicate b true) (List.replicate w true)).map
      (fun x => (Sum.inl x.1 : ScheduleLetter))=
      List.replicate b (.inl true)++List.replicate (w-b) (.inl false) := by
  induction b generalizing w with
  | zero =>
    cases w <;> simp [zipWithDefaults,List.replicate_succ,Function.comp_def,List.map_replicate]
  | succ b ih =>
    cases w with
    | zero => omega
    | succ w =>
      simpa only [List.replicate_succ,zipWithDefaults,List.map_cons,List.cons_append,Nat.succ_sub_succ_eq_sub]
        using congrArg (List.cons (Sum.inl true : ScheduleLetter)) (ih w (by omega))

private theorem scheduleLayout_exact (r : ScheduleRow) :
    let x := framedRow (List.replicate r.width ()) (scheduleAddressRow r)
    x.filterMap scheduleGateLetter++
      ((taggedPadZip false false (x.filterMap scheduleAddressLetter)).map (fun c => .inl c.1))=
      scheduleRowEncoding r := by
  intro x
  have h₀ : x.filterMap scheduleGateLetter=[.inr r.gate] := by
    simp only [x,framedRow,scheduleAddressRow,List.map_append,List.map_replicate,List.map_cons,List.map_nil,
      List.filterMap_append,List.filterMap_cons,List.filterMap_nil,List.filterMap_replicate,scheduleGateLetter,
      List.nil_append,List.append_nil]
  have h₁ : x.filterMap scheduleAddressLetter=
      (List.replicate r.bond true).map Sum.inl++(List.replicate r.width true).map Sum.inr := by
    simp only [x,framedRow,scheduleAddressRow,List.map_append,List.map_replicate,List.map_cons,List.map_nil,
      List.filterMap_append,List.filterMap_cons,List.filterMap_nil,List.filterMap_replicate,scheduleAddressLetter,
      List.append_nil]
  rw [h₀,h₁,taggedPadZip,taggedLeft_concat,taggedRight_concat,scheduleZippedColumns r.bond r.width r.inRange.le]
  simp only [scheduleRowEncoding,List.map_append,List.map_replicate,List.singleton_append]

private noncomputable def scheduleLayout_polytime :
    TM2ComputableInPolyTime (fun r : ScheduleRow => framedRow (List.replicate r.width ()) (scheduleAddressRow r))
      scheduleRowEncoding id := by
  let z : ScheduleRawLetter := .inr ()
  let v : ScheduleLetter := .inr none
  let A := wordFilterMap_polytime scheduleGateLetter v
  let B := wordFilterMap_polytime scheduleAddressLetter (.inl false)
  let C := machineComposition_polytime B (taggedPadZip_polytime false false) (.inl false)
  let D := machineComposition_polytime C (wordFilterMap_polytime (fun p : Bool × Bool => some (.inl p.1 : ScheduleLetter)) v)
    (false,false)
  let A' : TM2ComputableInPolyTime (fun r : ScheduleRow => framedRow (List.replicate r.width ()) (scheduleAddressRow r))
      (fun xs => xs) (fun r => (framedRow (List.replicate r.width ()) (scheduleAddressRow r)).filterMap scheduleGateLetter) :=
    {toTM2ComputableAux:=A.toTM2ComputableAux,time:=A.time,
      outputsFun:=fun r => A.outputsFun (framedRow (List.replicate r.width ()) (scheduleAddressRow r))}
  let D' : TM2ComputableInPolyTime (fun r : ScheduleRow => framedRow (List.replicate r.width ()) (scheduleAddressRow r))
      (fun xs => xs) (fun r => (taggedPadZip false false
        ((framedRow (List.replicate r.width ()) (scheduleAddressRow r)).filterMap scheduleAddressLetter)).map (fun p => (Sum.inl p.1 : ScheduleLetter))) := by
    refine {toTM2ComputableAux:=D.toTM2ComputableAux,time:=D.time,outputsFun:=?_}
    intro r
    simpa only [Function.comp_def,List.filterMap_eq_map'] using
      D.outputsFun (framedRow (List.replicate r.width ()) (scheduleAddressRow r))
  let C' := machineEncodedFanout_polytime A' D' z v v
  let F := wordFilterMap_polytime (fun s : ScheduleLetter ⊕ ScheduleLetter => some (Sum.elim id id s)) v
  let G := machineComposition_polytime C' F (.inl v)
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro r
  let x := framedRow (List.replicate r.width ()) (scheduleAddressRow r)
  let A := x.filterMap scheduleGateLetter
  let B : List ScheduleLetter := (taggedPadZip false false (x.filterMap scheduleAddressLetter)).map (fun c => .inl c.1)
  let y := (A.map Sum.inl++B.map Sum.inr).filterMap
    (fun s : ScheduleLetter ⊕ ScheduleLetter => some (Sum.elim id id s))
  have he : y=scheduleRowEncoding r := by
    have hl := scheduleLayout_exact r
    simp only [y,List.filterMap_append,List.filterMap_map,Function.comp_def,Sum.elim_inl,Sum.elim_inr,
      id,List.filterMap_some,A,B,x]
    rw [List.filterMap_eq_map']
    exact hl
  have h := G.outputsFun r
  change TM2OutputsInTime G.tm _ (some (y.map G.outputAlphabet.invFun)) _ at h
  rw [he] at h
  exact h


/-- Generate the HNN schedule from one unary chain width and the raw adjacent
gate tape, including the initial identity sweep. -/
noncomputable def hnnAdjacentGateSchedule_polytime :
    TM2ComputableInPolyTime hnnAdjacentScheduleEncoding (encodedRows (id : List (Option CircuitAdjacentGate) → _))
      hnnGateScheduleBlocks := by
  let F := machineComposition_polytime scheduleFramePrepare_polytime (machineRowFrameTagged_polytime ()) (.inl ())
  let A : TM2ComputableInPolyTime hnnAdjacentScheduleEncoding
      (encodedRows (fun r : ScheduleRow => framedRow (List.replicate r.width ()) (scheduleAddressRow r))) scheduleRows := by
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    have hW (r : ScheduleRow) (h : r ∈ scheduleRows p) : r.width=p.width := by
      simp only [scheduleRows,List.mem_cons,List.mem_map] at h
      rcases h with rfl | ⟨g,_,rfl⟩ <;> rfl
    have he : encodedRows id ((scheduleAddressFrame p).2.map (framedRow (scheduleAddressFrame p).1))=
        encodedRows (fun r : ScheduleRow => framedRow (List.replicate r.width ()) (scheduleAddressRow r)) (scheduleRows p) := by
      simp only [scheduleAddressFrame,encodedRows,List.map_map,List.flatMap_map,Function.comp_def,id]
      exact List.flatMap_congr (fun r hr => by rw [hW r hr])
    simpa only [Function.comp_def,he] using F.outputsFun p
  let B := machineMapRows_polytime scheduleLayout_polytime (.inr ())
  let C : TM2ComputableInPolyTime (encodedRows scheduleRowEncoding) (encodedRows id)
      (List.map scheduleRowOutput) :=
    machineMapRows_polytime scheduleRow_polytime (.inr none)
  let G := machineComposition_polytime (machineComposition_polytime A B none) C none
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,List.map_id_fun,id,hnnGateScheduleBlocks] using G.outputsFun p

structure HNNPairScheduleInput where
  width : ℕ
  widthValid : 2 ≤ width
  gates : List (CircuitPairInstruction width)

private def hnnAdjacentScheduleInput (p : HNNPairScheduleInput) : HNNGateScheduleInput :=
  ⟨p.width,p.widthValid,(routeCircuitWithWork p.gates).1⟩

def hnnPairScheduleEncoding (p : HNNPairScheduleInput) : List (Unit ⊕ Option CircuitPairLetter) :=
  (List.replicate p.width ()).map Sum.inl++(circuitPairTape p.gates).map Sum.inr

private noncomputable def hnnRouteWithWidth_polytime :
    TM2ComputableInPolyTime hnnPairScheduleEncoding hnnAdjacentScheduleEncoding hnnAdjacentScheduleInput := by
  let L := wordFilterMap_polytime (fun a : Unit => some (Sum.inl a : Unit ⊕ AdjacentGateLetter)) (.inl ())
  let A : TM2ComputableInPolyTime (fun p : HNNPairScheduleInput => List.replicate p.width ()) (fun xs => xs)
      (fun p => (List.replicate p.width ()).map (Sum.inl : Unit → Unit ⊕ AdjacentGateLetter)) := by
    refine {toTM2ComputableAux:=L.toTM2ComputableAux,time:=L.time,outputsFun:=?_}
    intro p
    simpa only [List.filterMap_eq_map'] using L.outputsFun (List.replicate p.width ())
  let R := machineMapOutputLetters_polytime routeCircuitUniform_polytime
    (Sum.inr : AdjacentGateLetter → Unit ⊕ AdjacentGateLetter) (.inl ()) (.inl ())
  let B : TM2ComputableInPolyTime (fun p : HNNPairScheduleInput => circuitPairTape p.gates)
      (fun p : HNNGateScheduleInput => (adjacentCircuitWord p.gates).map Sum.inr) hnnAdjacentScheduleInput :=
    {toTM2ComputableAux:=R.toTM2ComputableAux,time:=R.time,outputsFun:=fun p => R.outputsFun ⟨p.width,p.gates⟩}
  let F := machineEncodedAppend_polytime A B () none (.inl ())
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  exact F.outputsFun p

/-- Route arbitrary wire pairs and generate the corresponding HNN schedule on
one finite machine with the width included once on the input tape. -/
noncomputable def hnnPairGateSchedule_polytime :
    TM2ComputableInPolyTime hnnPairScheduleEncoding (encodedRows (id : List (Option CircuitAdjacentGate) → _))
      (hnnGateScheduleBlocks ∘ hnnAdjacentScheduleInput) := by
  let F := machineComposition_polytime hnnRouteWithWidth_polytime hnnAdjacentGateSchedule_polytime (.inl ())
  exact F

private def hnnScheduledClockInput (p : HNNGateScheduleInput) : HNNCompiledClockMachineInput :=
  ⟨p.width,p.gates.length+1,p.widthValid,by omega⟩

private abbrev ClockSizeLetter := Unit ⊕ Option Bool

private def clockWidthTailStep (seen : Bool × Bool) (_ : Unit) : (Bool × Bool) × Option ClockSizeLetter :=
  if seen.2 then (seen,some (.inl ())) else ((true,seen.1),none)

private theorem clockWidthTail_exact (w : ℕ) (h : 2 ≤ w) :
    columnScan clockWidthTailStep (fun _ => []) (false,false) (List.replicate w ())=
      List.replicate (w-2) (.inl ()) := by
  have he (n : ℕ) :
      columnScan clockWidthTailStep (fun _ => []) (true,true) (List.replicate n ())=
        List.replicate n (.inl ()) := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (List.cons (Sum.inl ())) ih
  conv_lhs => rw [show w=(w-2+1)+1 by omega,List.replicate_succ,List.replicate_succ]
  exact he (w-2)

private def clockRoundExpand : AdjacentGateLetter → Option ClockSizeLetter × Option ClockSizeLetter
  | .inl _ => (none,none)
  | .inr _ => (some (.inr (some false)),some (.inr none))

private theorem clockRoundExpand_exact {w : ℕ} (g : FiniteAdjacentCircuit w) :
    (adjacentCircuitWord g).flatMap (fun x => (clockRoundExpand x).1.toList++(clockRoundExpand x).2.toList)=
      (List.replicate g.length ([.inr (some false),.inr none] : List ClockSizeLetter)).flatten := by
  induction g with
  | nil => rfl
  | cons a g ih =>
    simp only [adjacentCircuitWord,List.flatMap_cons,adjacentGateWord,List.flatMap_append,List.flatMap_replicate,
      clockRoundExpand,Option.toList,List.nil_append,List.flatten_replicate_nil,List.flatMap_nil,List.append_nil,
      List.singleton_append,List.length_cons,List.replicate_succ,List.flatten_cons] at ih ⊢
    rw [ih]

private noncomputable def hnnScheduleClockSize_polytime :
    TM2ComputableInPolyTime hnnAdjacentScheduleEncoding hnnClockGeometryEncoding hnnScheduledClockInput := by
  let z : ClockSizeLetter := .inl ()
  let F := columnScanOptional_polytime (false,false) clockWidthTailStep (fun _ => none) z
  let R := machineComposition_polytime F (wordReverse_polytime z) z
  let A := machineComposition_polytime (machineComposition_polytime R
    (wordAppendOne_polytime (.inr (some true) : ClockSizeLetter)) z) (wordAppendOne_polytime (.inr none : ClockSizeLetter)) z
  let L : TM2ComputableInPolyTime (fun p : HNNGateScheduleInput => List.replicate p.width ()) (fun xs => xs)
      (fun p => List.replicate (p.width-2) z++[.inr (some true),.inr none]) := by
    refine {toTM2ComputableAux:=A.toTM2ComputableAux,time:=A.time,outputsFun:=?_}
    intro p
    have hc := clockWidthTail_exact p.width p.widthValid
    simpa only [Function.comp_def,Option.toList,List.reverse_reverse,hc,z,List.append_assoc,List.singleton_append]
      using A.outputsFun (List.replicate p.width ())
  let B := wordExpandTwo_polytime clockRoundExpand z
  let D : TM2ComputableInPolyTime (fun p : HNNGateScheduleInput => adjacentCircuitWord p.gates) (fun xs => xs)
      (fun p => (List.replicate p.gates.length ([.inr (some false),.inr none] : List ClockSizeLetter)).flatten) := by
    refine {toTM2ComputableAux:=B.toTM2ComputableAux,time:=B.time,outputsFun:=?_}
    intro p
    simpa only [clockRoundExpand_exact] using B.outputsFun (adjacentCircuitWord p.gates)
  let J := machineEncodedAppend_polytime L D () (.inl ()) z
  refine {toTM2ComputableAux:=J.toTM2ComputableAux,time:=J.time,outputsFun:=?_}
  intro p
  simpa only [hnnAdjacentScheduleEncoding,hnnClockGeometryEncoding_exact,hnnScheduledClockInput,
    Nat.add_sub_cancel,id,z] using J.outputsFun p

/-- Count the HNN history directly from the raw adjacent gate tape,
computing its round count from gate delimiters. -/
noncomputable def hnnAdjacentClockCount_polytime :
    TM2ComputableInPolyTime hnnAdjacentScheduleEncoding (fun n => List.replicate n ())
      (fun p => (hnnCompiledClockCountWithWork p.width (p.gates.length+1)).1) := by
  let F := machineComposition_polytime hnnScheduleClockSize_polytime hnnCompiledClockFromSize_polytime (.inl ())
  exact F

/-- From a single arbitrary-wire gate tape, route once and compute both the
HNN schedule and the clock count used by the reduction. -/
noncomputable def hnnPairScheduleClock_polytime :
    TM2ComputableInPolyTime hnnPairScheduleEncoding (fun xs => xs)
      (fun p =>
        let q := hnnAdjacentScheduleInput p
        ((encodedRows id (hnnGateScheduleBlocks q)).map
          (Sum.inl : Option (Option CircuitAdjacentGate) → Option (Option CircuitAdjacentGate) ⊕ Unit))++
          (List.replicate (hnnCompiledClockCountWithWork q.width (q.gates.length+1)).1 ()).map Sum.inr) := by
  let F := machineEncodedFanout_polytime hnnAdjacentGateSchedule_polytime hnnAdjacentClockCount_polytime (.inl ()) none ()
  exact machineComposition_polytime hnnRouteWithWidth_polytime F (.inl ())

/-- Route an arbitrary-wire input and compute the exact clock length of the
resulting adjacent circuit. -/
noncomputable def hnnPairClockCount_polytime :
    TM2ComputableInPolyTime hnnPairScheduleEncoding (fun n => List.replicate n ())
      (fun p => (hnnCompiledClockCountWithWork p.width ((routeCircuitWithWork p.gates).1.length+1)).1) := by
  let F := machineComposition_polytime hnnRouteWithWidth_polytime hnnAdjacentClockCount_polytime (.inl ())
  exact F

/-- Compute the number of cells and the history length from the routed
gate tape. The two output words are unary and separately tagged. -/
noncomputable def hnnAdjacentClockParameters_polytime :
    TM2ComputableInPolyTime hnnAdjacentScheduleEncoding (fun xs : List (Unit ⊕ Unit) => xs)
      (fun p =>
        List.replicate (2*p.width*(p.gates.length+1)) (.inl ())++
        List.replicate (hnnCompiledClockCountWithWork p.width (p.gates.length+1)).1 (.inr ())) := by
  let F := machineComposition_polytime hnnScheduleClockSize_polytime hnnClockGeometry_polytime (.inl ())
  let G := machineEncodedFanout_polytime hnnClockRawLength_polytime hnnCompiledClockRawCount_polytime (.inr false) () ()
  let H := machineComposition_polytime F G (.inr false)
  refine {toTM2ComputableAux:=H.toTM2ComputableAux,time:=H.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,hnnScheduledClockInput,List.map_replicate,id] using H.outputsFun p

/-- Route the arbitrary-wire input and emit the two clock parameters used by
the HNN arithmetic compiler. -/
noncomputable def hnnPairClockParameters_polytime :
    TM2ComputableInPolyTime hnnPairScheduleEncoding (fun xs : List (Unit ⊕ Unit) => xs)
      (fun p =>
        let q := (routeCircuitWithWork p.gates).1
        List.replicate (2*p.width*(q.length+1)) (.inl ())++
        List.replicate (hnnCompiledClockCountWithWork p.width (q.length+1)).1 (.inr ())) := by
  let F := machineComposition_polytime hnnRouteWithWidth_polytime hnnAdjacentClockParameters_polytime (.inl ())
  exact F

private theorem sameLengthRows_flatten_length {A : Type} (rows : List (List A)) (w : ℕ)
    (h : ∀ row∈rows, row.length=w) : rows.flatten.length=rows.length*w := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    rw [List.flatten_cons,List.length_append,h r (List.mem_cons_self ..),ih (fun u hu => h u (List.mem_cons_of_mem _ hu)),
      List.length_cons,Nat.succ_mul,Nat.add_comm]

private theorem sameLengthRows_getElem? {A : Type} (rows : List (List A)) (w i j : ℕ) (hj : j < w)
    (h : ∀ row∈rows, row.length=w) :
    rows.flatten[w*i+j]?=rows[i]?.bind (fun r => r[j]?) := by
  induction rows generalizing i with
  | nil => simp
  | cons r rs ih =>
    have hr := h r (List.mem_cons_self ..)
    cases i with
    | zero =>
      simp only [List.flatten_cons,Nat.mul_zero,Nat.zero_add,List.getElem?_cons_zero,Option.bind_some]
      exact List.getElem?_append_left (hr.symm ▸ hj)
    | succ i =>
      have hi : r.length ≤ w*(i+1)+j := by rw [hr,Nat.mul_succ]; omega
      rw [List.flatten_cons,List.getElem?_append_right hi,List.getElem?_cons_succ]
      rw [show w*(i+1)+j-r.length=w*i+j by rw [hr,Nat.mul_succ]; omega]
      exact ih i (fun u hu => h u (List.mem_cons_of_mem _ hu))

private def rawSlotPair (g : Option CircuitAdjacentGate) : List (Option CircuitAdjacentGate) := [none,g]

private theorem rawSlotPair_length (gs : List (Option CircuitAdjacentGate)) :
    (gs.flatMap rawSlotPair).length=2*gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [List.flatMap_cons,rawSlotPair,List.length_append,List.length_cons,List.length_nil,ih,Nat.mul_succ]; omega

private theorem rawSlotPair_evenAt (gs : List (Option CircuitAdjacentGate)) (n : ℕ) (hn : n < gs.length) :
    (gs.flatMap rawSlotPair)[2*n]?=some none := by
  induction gs generalizing n with
  | nil => simp at hn
  | cons g gs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have he : 2*(n+1)=2*n+2 := by omega
      simp only [he,List.flatMap_cons,rawSlotPair,List.cons_append,List.nil_append]
      exact ih n (by simpa using hn)

private theorem rawSlotPair_oddAt (gs : List (Option CircuitAdjacentGate)) (n : ℕ) :
    (gs.flatMap rawSlotPair)[2*n+1]?=gs[n]? := by
  induction gs generalizing n with
  | nil => simp
  | cons g gs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have he : 2*(n+1)+1=(2*n+1)+2 := by omega
      simp only [he,List.flatMap_cons,rawSlotPair,List.cons_append,List.nil_append]
      exact ih n

private theorem hnnGateScheduleBlockwidth (p : HNNGateScheduleInput) (row : List (Option CircuitAdjacentGate))
    (h : row∈hnnGateScheduleBlocks p) : row.length=p.width := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  have he : r.width=p.width := by
    simp only [scheduleRows,List.mem_cons,List.mem_map] at hr
    rcases hr with rfl | ⟨a,_,rfl⟩ <;> rfl
  rw [scheduleRow_length,he]

private def fullGateSlotTape (p : HNNGateScheduleInput) : List (Option CircuitAdjacentGate) :=
  ((hnnGateScheduleBlocks p).map (fun row => row.flatMap rawSlotPair)).flatten

private theorem fullGateSlotTape_length (p : HNNGateScheduleInput) :
    (fullGateSlotTape p).length=2*p.width*(p.gates.length+1) := by
  have h := sameLengthRows_flatten_length ((hnnGateScheduleBlocks p).map (fun row => row.flatMap rawSlotPair)) (2*p.width)
    (by intro row hm; obtain ⟨r,hb,rfl⟩ := List.mem_map.mp hm; rw [rawSlotPair_length,hnnGateScheduleBlockwidth p r hb])
  simpa only [fullGateSlotTape,hnnGateScheduleBlocks,scheduleRows,List.length_map,List.length_cons,Nat.mul_comm] using h

private theorem fullGateSlotTape_exact (p : HNNGateScheduleInput) (i : ℕ)
    (hi : i < 2*p.width*(p.gates.length+1)) :
    (fullGateSlotTape p)[i]?=some (hnnWireGateSlot p.width p.gates i) := by
  let W := 2*p.width
  have hW : 0<W := by dsimp [W]; have := p.widthValid; omega
  let r := i/W
  let j := i%W
  have hj : j < W := Nat.mod_lt _ hW
  have hi' : i=W*r+j := (Nat.mod_add_div i W).symm.trans (Nat.add_comm ..)
  have hr : r < p.gates.length+1 := (Nat.div_lt_iff_lt_mul hW).mpr (by simpa [Nat.mul_comm,W] using hi)
  have hRows : ∀ row∈(hnnGateScheduleBlocks p).map (fun row => row.flatMap rawSlotPair), row.length=W := by
    intro row h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    rw [rawSlotPair_length,hnnGateScheduleBlockwidth p b hb]
  have hGet := sameLengthRows_getElem? _ W r j hj hRows
  change (fullGateSlotTape p)[W*r+j]?=_ at hGet
  rw [← hi',List.getElem?_map] at hGet
  rw [hGet]
  have hJ : j%2=0 ∨ j%2=1 := by omega
  rcases hJ with hEven|hOdd
  · have he : j=2*(j/2) := by omega
    have hEvenI : i=2*(p.width*r+j/2) := by
      calc
        i = W*r+j := hi'
        _ = 2*(p.width*r)+j := by dsimp [W]; ring
        _ = 2*(p.width*r+j/2) := by omega
    rw [hEvenI,hnnGateSchedule_even]
    have hM : r<(hnnGateScheduleBlocks p).length := by simpa [hnnGateScheduleBlocks,scheduleRows] using hr
    let row := (hnnGateScheduleBlocks p)[r]
    have hL : row.length=p.width :=
      hnnGateScheduleBlockwidth p row (List.getElem_mem hM)
    have hB : j/2 < row.length := by rw [hL]; dsimp [W] at hj; omega
    rw [List.getElem?_eq_getElem hM,Option.map_some,Option.bind_some]
    conv_lhs => rw [he]
    exact rawSlotPair_evenAt row (j/2) hB
  · have he : j=2*(j/2)+1 := by omega
    have hb (xs : Option (List (Option CircuitAdjacentGate))) :
        (xs.map (fun x => x.flatMap rawSlotPair)).bind (fun row => row[j]?)=xs.bind (fun row => row[j/2]?) := by
      cases xs with
      | none => rfl
      | some x =>
        simp only [Option.map_some,Option.bind_some]
        conv_lhs => rw [he]
        exact rawSlotPair_oddAt x (j/2)
    rw [hb]
    have hJ' : j/2 < p.width := by dsimp [W] at hj; omega
    cases hR : r with
    | zero =>
      change ((hnnGateScheduleBlocks p).head?).bind _=_
      rw [hnnGateScheduleBlocks_first,Option.bind_some,List.getElem?_replicate,
        if_pos hJ',hnnWireGateSlot_first p.width p.gates i]
      rwa [hi',hR,Nat.mul_zero,Nat.zero_add]
    | succ r' =>
      have hr' : r' < p.gates.length := by omega
      let k : Fin p.gates.length := ⟨r',hr'⟩
      let t : Fin p.width := ⟨j/2,hJ'⟩
      have hh := hnnGateScheduleBlocks_at p k t
      change ((hnnGateScheduleBlocks p)[r'+1]?).bind (fun block => block[j/2]?)=
        some (hnnWireGateSlot p.width p.gates (2*p.width*(r'+1)+(2*(j/2)+1))) at hh
      rw [hh]
      congr 2
      rw [hi',hR]
      exact congrArg (fun u => W*(r'+1)+u) he.symm

def hnnPhysicalGateSlotTape (p : HNNGateScheduleInput) : List (Option CircuitAdjacentGate) :=
  (fullGateSlotTape p).dropLast

theorem hnnPhysicalGateSlotTape_exact (p : HNNGateScheduleInput) :
    hnnPhysicalGateSlotTape p=(List.range (2*p.width*(p.gates.length+1)-1)).map (hnnWireGateSlot p.width p.gates) := by
  apply List.ext_getElem
  · simp only [hnnPhysicalGateSlotTape,List.length_dropLast,fullGateSlotTape_length,List.length_map,List.length_range]
  · intro i hi hj
    have h : i<2*p.width*(p.gates.length+1) := by simp only [List.length_map,List.length_range] at hj; omega
    have he := fullGateSlotTape_exact p i h
    rw [List.getElem?_eq_getElem (by rw [fullGateSlotTape_length]; exact h),Option.some.injEq] at he
    simpa only [hnnPhysicalGateSlotTape,List.getElem_dropLast,List.getElem_map,List.getElem_range] using he

private def expandGateSlot : Option (Option CircuitAdjacentGate) →
    Option (Option CircuitAdjacentGate) × Option (Option CircuitAdjacentGate)
  | none => (none,none)
  | some g => (some none,some g)

private theorem expandGateSlot_row (row : List (Option CircuitAdjacentGate)) :
    (row.map some++[none]).flatMap
      (fun x => (expandGateSlot x).1.toList++(expandGateSlot x).2.toList)=row.flatMap rawSlotPair := by
  induction row with
  | nil => rfl
  | cons g gs ih => exact congrArg (fun xs => none::g::xs) ih

private theorem expandGateSlot_rows (rows : List (List (Option CircuitAdjacentGate))) :
    (encodedRows id rows).flatMap
      (fun x => (expandGateSlot x).1.toList++(expandGateSlot x).2.toList)=
      (rows.map (fun row => row.flatMap rawSlotPair)).flatten := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    change ((row.map some++[none])++encodedRows id rest).flatMap
      (fun x => (expandGateSlot x).1.toList++(expandGateSlot x).2.toList)=_
    rw [List.flatMap_append,expandGateSlot_row,ih]
    rfl

private def skipFirstCell {A : Type} (seen : Bool) (x : A) :
    Bool × Option A := (true,if seen then some x else none)

private theorem skipFirstCell_all {A : Type} (xs : List A) :
    columnScan skipFirstCell (fun _ => []) true xs=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (x::·) ih

private theorem skipFirstCell_exact {A : Type} (xs : List A) :
    columnScan skipFirstCell (fun _ => []) false xs=xs.tail := by
  cases xs with
  | nil => rfl
  | cons x xs => exact skipFirstCell_all xs

private noncomputable def dropFinalCell_polytime {A : Type} [Fintype A] (blank : A) :
    TM2ComputableInPolyTime (fun xs : List A => xs) id List.dropLast := by
  let F := machineComposition_polytime (wordReverse_polytime blank)
    (columnScanOptional_polytime false skipFirstCell (fun _ => none) blank) blank
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,Option.toList,skipFirstCell_exact,List.tail_reverse,List.reverse_reverse,id]
    using F.outputsFun p

/-- Turn the verified schedule blocks into the ordered list of physical bond
tags. Even positions are generated on the tape and the final nonbond slot is
dropped. -/
noncomputable def hnnAdjacentPhysicalSlots_polytime :
    TM2ComputableInPolyTime hnnAdjacentScheduleEncoding id hnnPhysicalGateSlotTape := by
  let F := wordExpandTwo_polytime expandGateSlot none
  let G : TM2ComputableInPolyTime (encodedRows (id : List (Option CircuitAdjacentGate) → _)) id
      (fun rows => (rows.map (fun row => row.flatMap rawSlotPair)).flatten) := by
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro rows
    simpa only [expandGateSlot_rows,id] using F.outputsFun (encodedRows id rows)
  let A := machineComposition_polytime hnnAdjacentGateSchedule_polytime G none
  let B := machineComposition_polytime A (dropFinalCell_polytime (none : Option CircuitAdjacentGate)) none
  exact B

def hnnPairPhysicalSlots (p : HNNPairScheduleInput) : List (Option CircuitAdjacentGate) :=
  hnnPhysicalGateSlotTape (hnnAdjacentScheduleInput p)

theorem hnnPairPhysicalSlots_exact (p : HNNPairScheduleInput) :
    hnnPairPhysicalSlots p=
      (List.range (2*p.width*((routeCircuitWithWork p.gates).1.length+1)-1)).map
        (hnnWireGateSlot p.width (routeCircuitWithWork p.gates).1) :=
  hnnPhysicalGateSlotTape_exact (hnnAdjacentScheduleInput p)

noncomputable def hnnPairPhysicalSlots_polytime :
    TM2ComputableInPolyTime hnnPairScheduleEncoding id hnnPairPhysicalSlots :=
  machineComposition_polytime hnnRouteWithWidth_polytime hnnAdjacentPhysicalSlots_polytime (.inl ())

def hnnPairPositions (p : HNNPairScheduleInput) : List HNNBondPosition :=
  (hnnClockPositions (hnnScheduledClockInput (hnnAdjacentScheduleInput p))).dropLast

theorem hnnPairPositions_exact (p : HNNPairScheduleInput) :
    hnnPairPositions p=(List.range (2*p.width*((routeCircuitWithWork p.gates).1.length+1)-1)).map
      (hnnBondPosition p.width) := by
  unfold hnnPairPositions hnnClockPositions
  apply List.ext_getElem
  · simp only [List.length_dropLast,List.length_map,List.length_range,hnnAdjacentScheduleInput,hnnScheduledClockInput]
  · intro j hj hk
    simp only [List.getElem_dropLast,List.getElem_map,List.getElem_range,hnnAdjacentScheduleInput,hnnScheduledClockInput]

noncomputable def hnnPairPositions_polytime :
    TM2ComputableInPolyTime hnnPairScheduleEncoding id hnnPairPositions := by
  let A := machineComposition_polytime hnnRouteWithWidth_polytime hnnScheduleClockSize_polytime (.inl ())
  let B := machineComposition_polytime A hnnClockGeometry_polytime (.inl ())
  let C := machineComposition_polytime B hnnClockPositions_polytime (.inr false)
  exact machineComposition_polytime C (dropFinalCell_polytime HNNBondPosition.firstPair) .firstPair

def hnnPairPositionGateRows (p : HNNPairScheduleInput) : List (HNNBondPosition × Option CircuitAdjacentGate) :=
  (hnnPairPositions p).zip (hnnPairPhysicalSlots p)

theorem hnnPairPositionGateRows_exact (p : HNNPairScheduleInput) :
    hnnPairPositionGateRows p=(List.range (2*p.width*((routeCircuitWithWork p.gates).1.length+1)-1)).map
      (fun i => (hnnBondPosition p.width i,hnnWireGateSlot p.width (routeCircuitWithWork p.gates).1 i)) := by
  unfold hnnPairPositionGateRows
  rw [hnnPairPositions_exact,hnnPairPhysicalSlots_exact]
  apply List.ext_getElem
  · simp only [List.length_zip,List.length_map,List.length_range,Nat.min_self]
  · intro j hj hk
    simp only [List.getElem_zip,List.getElem_map,List.getElem_range]

/-- Align each gate tag with its physical position class in bond order. -/
noncomputable def hnnPairPositionGateRows_polytime :
    TM2ComputableInPolyTime hnnPairScheduleEncoding id hnnPairPositionGateRows := by
  let F := machineEncodedFanout_polytime hnnPairPositions_polytime hnnPairPhysicalSlots_polytime
    (.inl ()) .firstPair none
  let A : TM2ComputableInPolyTime hnnPairScheduleEncoding
      (fun p : HNNPairScheduleInput =>
        (hnnPairPositions p).map (Sum.inl : HNNBondPosition → HNNBondPosition ⊕ Option CircuitAdjacentGate)++
          (hnnPairPhysicalSlots p).map Sum.inr) id := by
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    exact F.outputsFun p
  let Z := taggedZip_polytime HNNBondPosition.firstPair (none : Option CircuitAdjacentGate)
  let B : TM2ComputableInPolyTime
      (fun p : HNNPairScheduleInput =>
        (hnnPairPositions p).map (Sum.inl : HNNBondPosition → HNNBondPosition ⊕ Option CircuitAdjacentGate)++
          (hnnPairPhysicalSlots p).map Sum.inr) id hnnPairPositionGateRows := by
    refine {toTM2ComputableAux:=Z.toTM2ComputableAux,time:=Z.time,outputsFun:=?_}
    intro p
    let xs := hnnPairPositions p
    let ys := hnnPairPhysicalSlots p
    let inp := xs.map (Sum.inl : HNNBondPosition → HNNBondPosition ⊕ Option CircuitAdjacentGate)++ys.map Sum.inr
    have h := Z.outputsFun inp
    have hn : xs.length=ys.length := by
      simp only [xs,ys,hnnPairPositions_exact,hnnPairPhysicalSlots_exact,List.length_map,List.length_range]
    have he : taggedZip inp=xs.zip ys := by
      unfold taggedZip inp
      rw [taggedLeft_concat,taggedRight_concat]
      change (List.zipWith Prod.mk xs.reverse ys.reverse).reverse=_
      rw [← List.reverse_zipWith hn,List.reverse_reverse]
      rfl
    change TM2OutputsInTime Z.tm _ (some ((taggedZip inp).map _)) _ at h
    rw [he] at h
    exact h
  let C := machineComposition_polytime A B (.inl .firstPair)
  exact C

end QMA1D

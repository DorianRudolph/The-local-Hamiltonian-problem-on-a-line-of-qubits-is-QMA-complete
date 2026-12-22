import QMA1D.QuantumReversibleControl
import QMA1D.BinaryCircuitRoutingMachine

/-! A finite gate-template compiler from reversible Boolean control to the
arbitrary-wire quantum gate tape. -/

namespace QMA1D

open Turing

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

inductive ReversibleOpcode
  | flip | copy | andInto
  deriving DecidableEq

private instance : Fintype ReversibleOpcode :=
  ⟨{.flip,.copy,.andInto},by intro x; cases x <;> decide⟩

private def gateOpcode : ReversibleBitGate → ReversibleOpcode
  | .flip _ => .flip
  | .copy .. => .copy
  | .andInto .. => .andInto

private def roleAddresses (w : ℕ) : ReversibleBitGate → Fin 4 → ℕ
  | .flip i => ![i,w,0,0]
  | .copy i j => ![i,j,0,0]
  | .andInto i j k => ![i,j,k,0]

private def gateTemplate : ReversibleOpcode → List (CircuitPairInstruction 4)
  | .flip => bitFlipCircuit 0 1 (by decide)
  | .copy => [⟨0,1,by decide,.cnot⟩]
  | .andInto => toffoliCircuit 0 1 2 (by decide) (by decide) (by decide)

private abbrev ControlColumn := Fin 4 → Bool
abbrev CircuitTemplateLetter (α : Type) := ControlColumn ⊕ Option α
abbrev ReversibleControlLetter := CircuitTemplateLetter ReversibleOpcode
private abbrev GatePacketLetter := Option CircuitPairLetter

def circuitTemplateWord {α : Type} (w : ℕ) (op : α) (addresses : Fin 4 → ℕ) :
    List (CircuitTemplateLetter α) :=
  .inr (some op) ::
    ((List.range w).map (fun n => .inl (fun j => decide (n < addresses j)))).reverse++[.inr none]

def reversibleControlWord (w : ℕ) (g : ReversibleBitGate) : List ReversibleControlLetter :=
  circuitTemplateWord w (gateOpcode g) (roleAddresses w g)

private def keepPairColumn (a : Bool × Bool) : Option (Bool × Bool) :=
  if a.1 || a.2 then some a else none

theorem circuitTemplateWord_length {α : Type} (w : ℕ) (op : α) (address : Fin 4 → ℕ) :
    (circuitTemplateWord w op address).length=w+2 := by
  simp only [circuitTemplateWord,List.length_cons,List.length_append,List.length_reverse,List.length_map,
    List.length_range,List.length_nil]

private theorem unaryPairColumns (w i j : ℕ) (hi : i ≤ w) (hj : j ≤ w) :
    ((List.range w).map (fun n => (decide (n < i),decide (n < j)))).filterMap keepPairColumn =
      zipWithDefaults false false (List.replicate i true) (List.replicate j true) := by
  induction w generalizing i j with
  | zero =>
    have : i=0 := by omega
    have : j=0 := by omega
    subst i
    subst j
    rfl
  | succ w ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map]
    rcases i with _|i <;> rcases j with _|j
    · have he := ih 0 0 (by omega) (by omega)
      simpa only [Nat.not_lt_zero,decide_false,Function.comp_def,List.filterMap_cons,keepPairColumn,
        Bool.or_false,Bool.false_eq_true,ite_false,List.replicate_zero,zipWithDefaults] using he
    · have he := ih 0 j (by omega) (by omega)
      simpa only [Nat.not_lt_zero,Nat.zero_lt_succ,Nat.succ_lt_succ_iff,decide_false,decide_true,Function.comp_def,
        List.filterMap_cons,keepPairColumn,Bool.or_true,ite_true,List.replicate_succ,List.replicate_zero,
        zipWithDefaults,List.map_cons,Prod.mk.injEq,true_and] using congrArg (List.cons (false,true)) he
    · have he := ih i 0 (by omega) (by omega)
      have hd (i : ℕ) : zipWithDefaults false false (List.replicate i true) []=
          List.replicate i (true,false) := by
        cases i <;> simp [zipWithDefaults,List.replicate_succ]
      simp only [List.replicate_zero,hd] at he ⊢
      simpa only [Nat.not_lt_zero,Nat.zero_lt_succ,Nat.succ_lt_succ_iff,decide_false,decide_true,Function.comp_def,
        List.filterMap_cons,keepPairColumn,Bool.true_or,ite_true,List.replicate_succ,Prod.mk.injEq,true_and] using
        congrArg (List.cons (true,false)) he
    · have he := ih i j (by omega) (by omega)
      simpa only [Nat.zero_lt_succ,Nat.succ_lt_succ_iff,decide_true,Function.comp_def,List.filterMap_cons,
        keepPairColumn,Bool.true_or,ite_true,List.replicate_succ,zipWithDefaults] using
        congrArg (List.cons (true,true)) he

private def templateScanStep {α : Type} [DecidableEq α] (op : α) (a : CircuitPairInstruction 4) (active : Bool) :
    CircuitTemplateLetter α → Bool × Option GatePacketLetter
  | .inr (some m) => (decide (m=op),none)
  | .inr none => (active,if active then some (some (.inr a.gate)) else none)
  | .inl v => (active,if active then (keepPairColumn (v a.left,v a.right)).map (fun b => some (.inl b)) else none)

private def templateScanEnd (active : Bool) : Option GatePacketLetter :=
  if active then some none else none

private def templateWord {α : Type} [DecidableEq α] (op : α) (a : CircuitPairInstruction 4) (xs : List (CircuitTemplateLetter α)) :
    List GatePacketLetter :=
  columnScan (templateScanStep op a) (fun s => (templateScanEnd s).toList) false xs

private noncomputable def templateWord_polytime {α : Type} [Fintype α] [DecidableEq α] (op : α) (a : CircuitPairInstruction 4) :
    TM2ComputableInPolyTime (fun xs => xs) (fun ys => ys) (templateWord op a) := by
  let F := columnScanOptional_polytime false (templateScanStep op a) templateScanEnd none
  let G := machineComposition_polytime F (wordReverse_polytime (none : GatePacketLetter)) none
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro xs
  simpa only [templateWord,Function.comp_def,id,List.reverse_reverse] using G.outputsFun xs

private def templateColumn (a : CircuitPairInstruction 4) (v : ControlColumn) : Option (Bool × Bool) :=
  keepPairColumn (v a.left,v a.right)

private theorem templateScan_exact {α : Type} [DecidableEq α] (op : α) (a : CircuitPairInstruction 4) (active : Bool)
    (xs : List ControlColumn) :
    columnScan (templateScanStep op a) (fun s => (templateScanEnd s).toList) active
      (xs.map Sum.inl++[.inr none])=
    if active then ((xs.filterMap (templateColumn a)).map (fun x => some (.inl x)))++[some (.inr a.gate),none] else [] := by
  induction xs with
  | nil => cases active <;> rfl
  | cons v xs ih =>
    cases h : keepPairColumn (v a.left,v a.right) with
    | none =>
      have he : templateColumn a v=none := h
      cases active <;> simp [List.map_cons,List.cons_append,columnScan,templateScanStep,ih,h,he]
    | some b =>
      have he : templateColumn a v=some b := h
      cases active <;> simp [List.map_cons,List.cons_append,columnScan,templateScanStep,ih,h,he]

private def pairPacket (i j : ℕ) (g : CircuitAdjacentGate) : List GatePacketLetter :=
  ((zipWithDefaults false false (List.replicate i true) (List.replicate j true)).reverse.map
    (fun col => some (.inl col)))++[some (.inr g),none]

private theorem pairPacket_exact {w : ℕ} (a : CircuitPairInstruction w) :
    (circuitPairWord a).map some++[none]=pairPacket a.left.val a.right.val a.gate := by
  simp [circuitPairWord,pairPacket,List.map_map,List.append_assoc,Function.comp_def]

private theorem templateWord_exact {α : Type} [DecidableEq α] (w : ℕ) (tag op : α) (address : Fin 4 → ℕ)
    (a : CircuitPairInstruction 4) (hl : address a.left ≤ w) (hr : address a.right ≤ w) :
    templateWord op a (circuitTemplateWord w tag address)=
      if tag=op then pairPacket (address a.left) (address a.right) a.gate else [] := by
  let cols := (List.range w).map (fun n j => decide (n < address j))
  have he : circuitTemplateWord w tag address=.inr (some tag) ::
      (cols.reverse.map Sum.inl++[.inr none]) := by
    simp only [circuitTemplateWord,cols,List.map_reverse,List.map_map,Function.comp_def,List.cons_append]
  have hp : (cols.reverse.filterMap (templateColumn a)) =
      (zipWithDefaults false false (List.replicate (address a.left) true)
        (List.replicate (address a.right) true)).reverse := by
    rw [List.filterMap_reverse,← unaryPairColumns w _ _ hl hr]
    simp only [cols,List.filterMap_map,Function.comp_def,templateColumn]
  rw [he,templateWord,columnScan]
  change columnScan (templateScanStep op a) (fun s => (templateScanEnd s).toList)
    (decide (tag=op)) (cols.reverse.map Sum.inl++[.inr none])=_
  rw [templateScan_exact,hp]
  simp only [decide_eq_true_eq,pairPacket]

private def templateList : List (ReversibleOpcode × CircuitPairInstruction 4) :=
  [ReversibleOpcode.flip,.copy,.andInto].flatMap (fun op => (gateTemplate op).map (fun a => (op,a)))

private def controlLowerWord (xs : List ReversibleControlLetter) : List GatePacketLetter :=
  templateList.flatMap (fun t => templateWord t.1 t.2 xs)

private noncomputable def lowerTemplateList_polytime {α : Type} [Fintype α] [DecidableEq α]
    (ts : List (α × CircuitPairInstruction 4)) :
    TM2ComputableInPolyTime (fun xs : List (CircuitTemplateLetter α) => xs) (fun ys : List GatePacketLetter => ys)
      (fun xs => ts.flatMap (fun t => templateWord t.1 t.2 xs)) := by
  induction ts with
  | nil =>
    let F := wordFilterMap_polytime (fun _ : CircuitTemplateLetter α => (none : Option GatePacketLetter)) none
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro xs
    simpa only [List.filterMap_none,List.flatMap_nil,id] using F.outputsFun xs
  | cons t ts ih =>
    let F := machineFanout_polytime (templateWord_polytime t.1 t.2) ih (.inr none) none none
    let B := wordFilterMap_polytime (fun a : GatePacketLetter ⊕ GatePacketLetter => some (Sum.elim id id a)) none
    let G := machineComposition_polytime F B (.inl none)
    refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
    intro xs
    simpa only [Function.comp_def,List.flatMap_cons,List.filterMap_append,List.filterMap_map,Sum.elim_inl,
      Sum.elim_inr,id,List.filterMap_some] using G.outputsFun xs

/-- The selected template is applied to four aligned unary wire addresses. -/
structure CircuitTemplateInput (α : Type) where
  tag : α
  width : ℕ
  address : Fin 4 → ℕ
  bounded : ∀ i, address i ≤ width

def circuitTemplateInputWord {α : Type} (p : CircuitTemplateInput α) : List (CircuitTemplateLetter α) :=
  circuitTemplateWord p.width p.tag p.address

def circuitTemplateResult {α : Type} [DecidableEq α] (ts : List (α × CircuitPairInstruction 4))
    (p : CircuitTemplateInput α) : List GatePacketLetter :=
  (ts.filter (fun t => p.tag=t.1)).flatMap (fun t => pairPacket (p.address t.2.left) (p.address t.2.right) t.2.gate)

private theorem templateList_exact {α : Type} [DecidableEq α] (ts : List (α × CircuitPairInstruction 4))
    (p : CircuitTemplateInput α) :
    ts.flatMap (fun t => templateWord t.1 t.2 (circuitTemplateInputWord p))=circuitTemplateResult ts p := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons,ih,circuitTemplateInputWord,templateWord_exact _ _ _ _ _ (p.bounded _) (p.bounded _)]
    by_cases h : p.tag=t.1
    · simp only [circuitTemplateResult,List.filter_cons,decide_eq_true h,if_pos h,ite_true,List.flatMap_cons]
    · simp only [circuitTemplateResult,List.filter_cons,decide_eq_false h,if_neg h,Bool.false_eq_true,ite_false,List.nil_append]

theorem circuitTemplatePacket_exact {w : ℕ} (a : CircuitPairInstruction w) :
    pairPacket a.left.val a.right.val a.gate=(circuitPairWord a).map some++[none] :=
  (pairPacket_exact a).symm

def circuitPairSignature {w : ℕ} (a : CircuitPairInstruction w) : ℕ × ℕ × CircuitAdjacentGate :=
  (a.left.val,a.right.val,a.gate)

theorem circuitTemplateResult_exact {α : Type} [DecidableEq α] {w : ℕ}
    (ts : List (α × CircuitPairInstruction 4)) (p : CircuitTemplateInput α) (g : List (CircuitPairInstruction w))
    (h : ((ts.filter (fun t => p.tag=t.1)).map (fun t =>
        (p.address t.2.left,p.address t.2.right,t.2.gate)))=g.map circuitPairSignature) :
    circuitTemplateResult ts p=circuitPairTape g := by
  let pack := fun s : ℕ × ℕ × CircuitAdjacentGate => pairPacket s.1 s.2.1 s.2.2
  have he := congrArg (List.flatMap pack) h
  simp only [List.flatMap_map,Function.comp_def,pack,circuitPairSignature] at he
  simpa only [circuitTemplateResult,circuitPairTape,encodedRows,circuitTemplatePacket_exact] using he

/-- Expand fixed templates for every input row, using a single tape machine. -/
noncomputable def circuitTemplateBatch_polytime {α : Type} [Fintype α] [DecidableEq α]
    (ts : List (α × CircuitPairInstruction 4)) :
    TM2ComputableInPolyTime (encodedRows (circuitTemplateInputWord (α := α))) (fun xs => xs)
      (fun ps => (ps.map (circuitTemplateResult ts)).flatten) := by
  let M := machineMapRows_polytime (lowerTemplateList_polytime ts) (.inr none)
  let F := wordFilterMap_polytime (id : Option GatePacketLetter → _) (none : GatePacketLetter)
  let B : TM2ComputableInPolyTime (encodedRows (id : List GatePacketLetter → _))
      (fun x : List GatePacketLetter => x) List.flatten := by
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro xs
    have hf (xs : List (List GatePacketLetter)) :
        (encodedRows id xs).filterMap id=xs.flatten := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        change ((x.map some++[none])++encodedRows id xs).filterMap id=x++xs.flatten
        rw [List.filterMap_append,ih]
        simp
    have h := F.outputsFun (encodedRows id xs)
    rw [hf] at h
    exact h
  let G := machineComposition_polytime M B none
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro ps
  have he : encodedRows (fun xs => xs) (ps.map circuitTemplateInputWord)=encodedRows circuitTemplateInputWord ps := by
    simp [encodedRows,List.flatMap_map]
  have h := G.outputsFun (ps.map circuitTemplateInputWord)
  simpa only [Function.comp_def,List.map_map,templateList_exact,he] using h

private theorem roleAddresses_bounded (w : ℕ) (g : ReversibleBitGate) (h : g.valid w)
    (j : Fin 4) : roleAddresses w g j ≤ w := by
  cases g with
  | flip i =>
    have hi : i < w := h
    fin_cases j <;> simp [roleAddresses,Matrix.cons_val] <;> omega
  | copy i j' =>
    obtain ⟨hi,hj,_⟩ := h
    fin_cases j <;> simp [roleAddresses,Matrix.cons_val] <;> omega
  | andInto i j' k =>
    obtain ⟨hi,hj,hk,_,_,_⟩ := h
    fin_cases j <;> simp [roleAddresses,Matrix.cons_val] <;> omega

def reversibleControlTemplateInput (w : ℕ) (g : ReversibleBitGate) (h : g.valid w) :
    CircuitTemplateInput ReversibleOpcode :=
  ⟨gateOpcode g,w,roleAddresses w g,roleAddresses_bounded w g h⟩

theorem reversibleControlTemplateInput_exact (w : ℕ) (g : ReversibleBitGate) (h : g.valid w) :
    circuitTemplateInputWord (reversibleControlTemplateInput w g h)=reversibleControlWord w g := rfl

private theorem controlLowerWord_exact (w : ℕ) (g : ReversibleBitGate) (h : g.valid w) :
    controlLowerWord (reversibleControlWord w g)=encodedRows circuitPairWord (g.toPairCircuit w h) := by
  have hRoles := roleAddresses_bounded w g h
  have hLower (op : ReversibleOpcode) :
      (gateTemplate op).flatMap (fun a => templateWord op a (reversibleControlWord w g)) =
        if gateOpcode g=op then (gateTemplate op).flatMap (fun a =>
          pairPacket (roleAddresses w g a.left) (roleAddresses w g a.right) a.gate) else [] := by
    have H (a : CircuitPairInstruction 4) :=
      templateWord_exact w (gateOpcode g) op (roleAddresses w g) a (hRoles a.left) (hRoles a.right)
    simp only [reversibleControlWord,H]
    by_cases he : gateOpcode g=op
    · simp only [he,ite_true]
    · simp only [he,ite_false,List.flatMap_eq_nil_iff,implies_true]
  simp only [controlLowerWord,templateList,List.flatMap_assoc,List.flatMap_map,hLower,encodedRows,pairPacket_exact]
  cases g with
  | flip i =>
    simp [List.flatMap_cons,gateOpcode]
    <;> rfl
  | copy i j =>
    obtain ⟨hi,hj,he⟩ := h
    simp [List.flatMap_cons,gateOpcode]
    <;> rfl
  | andInto i j k =>
    obtain ⟨hi,hj,hk,hij,hik,hjk⟩ := h
    simp [List.flatMap_cons,gateOpcode]
    <;> rfl

structure ReversibleControlMachineInput where
  width : ℕ
  gates : List ReversibleBitGate
  valid : ∀ g∈gates, g.valid width

def reversibleControlEncoding (p : ReversibleControlMachineInput) : List (Option ReversibleControlLetter) :=
  encodedRows (reversibleControlWord p.width) p.gates

theorem reversibleControlEncoding_length_le (p : ReversibleControlMachineInput) :
    (reversibleControlEncoding p).length≤p.gates.length*(p.width+3) := by
  exact encodedRows_length_le _ _ (p.width+2) (fun g _ => (circuitTemplateWord_length _ _ _).le)

def reversibleControlResult (p : ReversibleControlMachineInput) : List (CircuitPairInstruction (p.width+1)) :=
  pairedControlProgram p.width p.gates p.valid

private theorem controlTape_exact (w : ℕ) (gs : List ReversibleBitGate) (hv : ∀ g∈gs, g.valid w) :
    (gs.map (controlLowerWord ∘ reversibleControlWord w)).flatten=
      circuitPairTape (pairedControlProgram w gs hv) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons,List.flatten_cons,ih (fun a ha => hv a (List.mem_cons_of_mem _ ha))]
    rw [pairedControlProgram]
    change controlLowerWord (reversibleControlWord w g)++_ = _
    rw [controlLowerWord_exact w g (hv g (List.mem_cons_self ..))]
    simp only [circuitPairTape,encodedRows,List.flatMap_append]

/-- Expand each Boolean control instruction into its finite quantum-gate
template and emit the same pair tape consumed by the arbitrary-wire router. -/
noncomputable def pairedControlProgram_polytime :
    TM2ComputableInPolyTime reversibleControlEncoding
      (fun p : Σ w, List (CircuitPairInstruction w) => circuitPairTape p.2)
      (fun p => ⟨p.width+1,reversibleControlResult p⟩) := by
  let M := machineMapRows_polytime (lowerTemplateList_polytime templateList) (.inr none)
  let F := wordFilterMap_polytime (id : Option GatePacketLetter → _) (none : GatePacketLetter)
  let B : TM2ComputableInPolyTime (encodedRows (id : List GatePacketLetter → _))
      (fun x : List GatePacketLetter => x) List.flatten := by
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro xs
    have hf (xs : List (List GatePacketLetter)) :
        (encodedRows id xs).filterMap id=xs.flatten := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        change ((x.map some++[none])++encodedRows id xs).filterMap id=x++xs.flatten
        rw [List.filterMap_append,ih]
        simp
    have h := F.outputsFun (encodedRows id xs)
    rw [hf] at h
    exact h
  let G := machineComposition_polytime M B none
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  have h := G.outputsFun (p.gates.map (reversibleControlWord p.width))
  have hi : encodedRows (fun xs => xs) (p.gates.map (reversibleControlWord p.width))=
      reversibleControlEncoding p := by
    simp [reversibleControlEncoding,encodedRows,List.flatMap_map]
  change TM2OutputsInTime G.tm _ (some
    ((((p.gates.map (reversibleControlWord p.width)).map controlLowerWord).flatten).map G.outputAlphabet.invFun)) _ at h
  rw [List.map_map] at h
  rw [controlTape_exact p.width p.gates p.valid,hi] at h
  exact h

/-- Lower and route a whole reversible program using two fixed machines. -/
noncomputable def reversibleControlAdjacent_polytime :
    TM2ComputableInPolyTime reversibleControlEncoding
      (fun p : Σ w, FiniteAdjacentCircuit w => adjacentCircuitWord p.2)
      (fun p => ⟨p.width+1,(routeCircuitWithWork (reversibleControlResult p)).1⟩) :=
  machineComposition_polytime pairedControlProgram_polytime routeCircuitUniform_polytime none

end QMA1D

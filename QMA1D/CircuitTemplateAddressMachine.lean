import QMA1D.ReversibleControlMachine
import QMA1D.TuringMachineTaggedMap

/-! Build the aligned columns required by the gate-template compiler from
the unary width and unary address fields. -/

namespace QMA1D

open Turing

private abbrev AddressLetter (Tag : Type) := Tag ⊕ Option (Fin 4)

def circuitTemplateAddressTape {Tag : Type} (p : CircuitTemplateInput Tag) : List (AddressLetter Tag) :=
  .inl p.tag::List.replicate p.width (.inr none)++
    (List.ofFn fun i : Fin 4 => List.replicate (p.address i) (.inr (some i))).flatten

private def addressLaneCell {Tag : Type} (j : Fin 4) : AddressLetter Tag → Option (Bool ⊕ Bool)
  | .inl _ => none
  | .inr none => some (.inr false)
  | .inr (some i) => if i=j then some (.inl true) else none

private theorem addressLaneCell_exact {Tag : Type} (j : Fin 4) (p : CircuitTemplateInput Tag) :
    (circuitTemplateAddressTape p).filterMap (addressLaneCell j)=
      (List.replicate p.width false).map Sum.inr++(List.replicate (p.address j) true).map Sum.inl := by
  simp only [circuitTemplateAddressTape,List.cons_append,List.filterMap_cons,List.filterMap_append,addressLaneCell,
    List.filterMap_replicate,List.filterMap_flatten,List.map_ofFn,List.map_replicate]
  congr 1
  fin_cases j <;> simp [List.ofFn_succ,addressLaneCell,List.filterMap_replicate]

private theorem templateLaneExact (a w : ℕ) (h : a ≤ w) :
    (zipWithDefaults false false (List.replicate a true) (List.replicate w false)).map Prod.fst=
      (List.range w).map (fun i => decide (i<a)) := by
  induction w generalizing a with
  | zero =>
    have : a=0 := by omega
    subst a
    rfl
  | succ w ih =>
    cases a with
    | zero =>
      simp only [List.replicate_zero,zipWithDefaults,List.map_map,Function.comp_def,List.map_const',List.length_replicate,
        List.length_range,Nat.not_lt_zero,decide_false]
    | succ a =>
      simp only [List.replicate_succ,zipWithDefaults,List.map_cons,List.range_succ_eq_map,List.map_map,Function.comp_def,
        Nat.zero_lt_succ,decide_true,Nat.succ_lt_succ_iff]
      exact congrArg (true::·) (ih a (Nat.le_of_succ_le_succ h))

private noncomputable def addressLane_polytime {Tag : Type} [Fintype Tag] (j : Fin 4) :
    TM2ComputableInPolyTime (circuitTemplateAddressTape (Tag := Tag)) id
      (fun p => (List.range p.width).map (fun i => decide (i<p.address j))) := by
  let F := wordFilterMap_polytime (addressLaneCell (Tag := Tag) j) (.inr false)
  let G := machineComposition_polytime F (taggedPadZip_polytime false false) (.inr false)
  let H := machineMapOutputLetters_polytime G Prod.fst (false,false) false
  refine {toTM2ComputableAux:=H.toTM2ComputableAux,time:=H.time,outputsFun:=?_}
  intro p
  have he : taggedPadZip false false ((List.replicate p.width false).map Sum.inr++
      (List.replicate (p.address j) true).map Sum.inl)=
      zipWithDefaults false false (List.replicate (p.address j) true) (List.replicate p.width false) := by
    simp only [taggedPadZip,taggedLeft,taggedRight,List.filterMap_append,List.filterMap_map,Function.comp_def,
      Sum.elim_inl,Sum.elim_inr,List.filterMap_none,List.filterMap_some,List.nil_append,List.append_nil]
  have h := H.outputsFun (circuitTemplateAddressTape p)
  simp only [Function.comp_def,addressLaneCell_exact,he,templateLaneExact _ _ (p.bounded j),id] at h
  exact h

private theorem zipRangeColumns {A B : Type} (f : ℕ → A) (g : ℕ → B) (w : ℕ) :
    ((List.range w).map f).zip ((List.range w).map g)=(List.range w).map (fun i => (f i,g i)) := by
  apply List.ext_getElem
  · simp only [List.length_zip,List.length_map,List.length_range,Nat.min_self]
  · intro j hj hk
    simp only [List.getElem_zip,List.getElem_map,List.getElem_range]

private noncomputable def pairAddressLanes {X A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    {encoding : X → List A} {w : X → ℕ} {f : X → ℕ → B} {g : X → ℕ → C}
    (a : A) (b : B) (c : C)
    (F : TM2ComputableInPolyTime encoding id (fun p => (List.range (w p)).map (f p)))
    (G : TM2ComputableInPolyTime encoding id (fun p => (List.range (w p)).map (g p))) :
    TM2ComputableInPolyTime encoding id (fun p => (List.range (w p)).map (fun i => (f p i,g p i))) := by
  let U := machineEncodedFanout_polytime F G a b c
  let V := machineComposition_polytime U (taggedZip_polytime b c) (.inl b)
  refine {toTM2ComputableAux:=V.toTM2ComputableAux,time:=V.time,outputsFun:=?_}
  intro p
  let bs := (List.range (w p)).map (f p)
  let cs := (List.range (w p)).map (g p)
  have he : taggedZip (bs.map Sum.inl++cs.map Sum.inr)=(List.range (w p)).map (fun i => (f p i,g p i)) := by
    rw [taggedZip,taggedLeft_concat,taggedRight_concat]
    have hn : bs.length=cs.length := by simp [bs,cs]
    change (List.zipWith Prod.mk bs.reverse cs.reverse).reverse=_
    rw [← List.reverse_zipWith hn,List.reverse_reverse]
    exact zipRangeColumns _ _ _
  have h := V.outputsFun p
  simp only [Function.comp_def,id] at h
  change TM2OutputsInTime V.tm _ (some ((taggedZip (bs.map Sum.inl++cs.map Sum.inr)).map _)) _ at h
  rw [he] at h
  exact h

private def fourColumns (b : (Bool × Bool) × (Bool × Bool)) : Fin 4 → Bool :=
  ![b.1.1,b.1.2,b.2.1,b.2.2]

private theorem fourColumns_exact (p : Fin 4 → ℕ) (i : ℕ) :
    fourColumns ((decide (i<p 0),decide (i<p 1)),(decide (i<p 2),decide (i<p 3)))=
      (fun j => decide (i<p j)) := by
  funext j
  fin_cases j <;> rfl

/-- Emit the exact template word from a unary width and one unary count
for each address field. -/
noncomputable def circuitTemplateAddress_polytime {Tag : Type} [Fintype Tag] :
    TM2ComputableInPolyTime (circuitTemplateAddressTape (Tag := Tag)) circuitTemplateInputWord id := by
  let a : AddressLetter Tag := .inr none
  let z : CircuitTemplateLetter Tag := .inr none
  let A := pairAddressLanes a false false (addressLane_polytime (Tag := Tag) 0) (addressLane_polytime 1)
  let B := pairAddressLanes a false false (addressLane_polytime (Tag := Tag) 2) (addressLane_polytime 3)
  let G := pairAddressLanes a (false,false) (false,false) A B
  let P := machineMapOutputLetters_polytime G (fun b => (.inl (fourColumns b) : CircuitTemplateLetter Tag))
    ((false,false),(false,false)) z
  let V := machineComposition_polytime (wordReverse_polytime z) (wordAppendOne_polytime z) z
  let C : TM2ComputableInPolyTime (fun xs : List ((Bool × Bool) × (Bool × Bool)) =>
      xs.map (fun b => (.inl (fourColumns b) : CircuitTemplateLetter Tag))) id
      (fun xs => (xs.map (fun b => (.inl (fourColumns b) : CircuitTemplateLetter Tag))).reverse++[z]) :=
    {toTM2ComputableAux:=V.toTM2ComputableAux,time:=V.time,outputsFun:=fun xs => V.outputsFun _}
  let D := machineComposition_polytime P C z
  let head : AddressLetter Tag → Option (CircuitTemplateLetter Tag) :=
    Sum.elim (fun t => some (.inr (some t))) (fun _ => none)
  let L := wordFilterMap_polytime head z
  let K : TM2ComputableInPolyTime circuitTemplateAddressTape (id : List (CircuitTemplateLetter Tag) → _)
      (fun p : CircuitTemplateInput Tag => [.inr (some p.tag)]) := by
    refine {toTM2ComputableAux:=L.toTM2ComputableAux,time:=L.time,outputsFun:=?_}
    intro p
    have e : (circuitTemplateAddressTape p).filterMap head=[.inr (some p.tag)] := by
      simp only [circuitTemplateAddressTape,List.cons_append,List.filterMap_cons,List.filterMap_append,Sum.elim_inl,
        List.filterMap_replicate,Sum.elim_inr,List.filterMap_flatten,List.map_ofFn,List.flatten_replicate_nil,
        List.nil_append,List.append_nil,head,Function.comp_def]
      rfl
    have h := L.outputsFun (circuitTemplateAddressTape p)
    rw [e] at h
    exact h
  let M := machineCollect_polytime K D a z
  refine {toTM2ComputableAux:=M.toTM2ComputableAux,time:=M.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,List.map_map,fourColumns_exact,circuitTemplateInputWord,circuitTemplateWord,
    List.singleton_append,List.append_assoc,List.cons_append,List.nil_append,id,z] using M.outputsFun p

private def reversibleAddressRows (p : ReversibleControlMachineInput) : List (CircuitTemplateInput ReversibleOpcode) :=
  p.gates.attach.map (fun g => reversibleControlTemplateInput p.width g.val (p.valid g.val g.property))

def reversibleControlAddressTape (p : ReversibleControlMachineInput) :
    List (Option (AddressLetter ReversibleOpcode)) :=
  encodedRows circuitTemplateAddressTape (reversibleAddressRows p)

private theorem reversibleAddressRows_exact (p : ReversibleControlMachineInput) :
    (reversibleAddressRows p).map circuitTemplateInputWord=p.gates.map (reversibleControlWord p.width) := by
  simp only [reversibleAddressRows,List.map_map,Function.comp_def,reversibleControlTemplateInput_exact]
  change p.gates.attach.map (reversibleControlWord p.width ∘ Subtype.val)=_
  rw [← List.map_map,List.attach_map_subtype_val]

/-- Create every aligned reversible instruction record from the unary
addresses, then feed the records to the verified quantum gate emitter. -/
noncomputable def reversibleControlAddressProgram_polytime :
    TM2ComputableInPolyTime reversibleControlAddressTape
      (fun p : Σ w, List (CircuitPairInstruction w) => circuitPairTape p.2)
      (fun p => ⟨p.width+1,reversibleControlResult p⟩) := by
  let F := machineMapRows_polytime (circuitTemplateAddress_polytime (Tag := ReversibleOpcode)) (.inr none)
  let A : TM2ComputableInPolyTime reversibleControlAddressTape reversibleControlEncoding id := by
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    have he : encodedRows circuitTemplateInputWord (reversibleAddressRows p)=reversibleControlEncoding p := by
      have h := congrArg (encodedRows (id : List ReversibleControlLetter → _)) (reversibleAddressRows_exact p)
      simpa only [reversibleControlEncoding,encodedRows,List.flatMap_map,id,Function.comp_def] using h
    simpa only [he,List.map_id_fun,id,reversibleControlAddressTape] using F.outputsFun (reversibleAddressRows p)
  let G := machineComposition_polytime A pairedControlProgram_polytime none
  exact G

end QMA1D

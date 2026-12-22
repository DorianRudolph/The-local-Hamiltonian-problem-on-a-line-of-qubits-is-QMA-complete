import QMA1D.RawCoherentLayoutMachine
import QMA1D.BinaryCircuitRoutingMachine

/-! Generate and lower every coin address on the raw verifier tape. -/

namespace QMA1D

open Turing

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private abbrev VerifierLetter := RawVerifierBoundsLetter ⊕ Option RawVerifierCoefficientLetter

private def prefixRows (xs : List (List Unit)) : List (Option Unit) :=
  xs.flatMap (fun x => none::x.map some)

private theorem prefixRows_append (xs : List (List Unit)) :
    prefixRows xs++[none]=none::encodedRows id xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (none::x.map some++prefixRows xs)++[none]=_
    simp only [List.append_assoc,ih,List.cons_append,List.nil_append,encodedRows,List.flatMap_cons,id]

private theorem prefixRows_reverse (xs : List (List Unit)) :
    (encodedRows id xs).reverse=prefixRows xs.reverse := by
  simp only [encodedRows,List.reverse_flatMap,Function.comp_def,List.reverse_append,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.singleton_append,id,prefixRows]
  congr 1
  funext x
  have h (xs : List Unit) : xs=List.replicate xs.length () := by
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
      cases hd
      exact congrArg (()::·) ih
  rw [h x,List.map_replicate,List.reverse_replicate]

private def reverseRowStep (seen : Bool) (x : Option Unit) : Bool × Option (Option Unit) :=
  (true,if seen then some x else none)

private def reverseRowEnd (seen : Bool) : Option (Option Unit) :=
  if seen then some none else none

private theorem reverseRows_all (xs : List (Option Unit)) :
    columnScan reverseRowStep (fun s => (reverseRowEnd s).toList) true xs=xs++[none] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (x::·) ih

private theorem reverseRows_exact (xs : List (List Unit)) :
    columnScan reverseRowStep (fun s => (reverseRowEnd s).toList) false (prefixRows xs)=encodedRows id xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have h := prefixRows_append (x::xs)
    change (none::(x.map some++prefixRows xs))++[none]=_ at h
    exact (reverseRows_all _).trans (List.cons.inj h).2

private noncomputable def reverseUnaryRows_polytime :
    TM2ComputableInPolyTime (encodedRows (id : List Unit → _)) (encodedRows id) List.reverse := by
  let F := machineComposition_polytime (wordReverse_polytime (none : Option Unit))
    (columnScanOptional_polytime false reverseRowStep reverseRowEnd none) none
  let G := machineComposition_polytime F (wordReverse_polytime (none : Option Unit)) none
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  have h := G.outputsFun (encodedRows id p)
  change TM2OutputsInTime G.tm _ (some ((columnScan reverseRowStep (fun s => (reverseRowEnd s).toList)
    false (encodedRows id p).reverse).reverse.reverse.map _)) _ at h
  rw [List.reverse_reverse,prefixRows_reverse,reverseRows_exact] at h
  exact h

private noncomputable def rawCoinSpare_polytime :
    TM2ComputableInPolyTime rawVerifierInputTape unaryRationalWord (fun p => (trialSpare (rawCoherentNumerators p)).val) :=
  machineComposition_polytime rawCoherentSelectorWidthOnTape unaryPred_polytime ()

private noncomputable def rawCoinAddresses_polytime :
    TM2ComputableInPolyTime rawVerifierInputTape (encodedRows id)
      (fun p => (unaryOffsetRows 1 (rawVerifierCoinCount p)).reverse) := by
  let blank : VerifierLetter := .inl (.inl ())
  let Z := wordFilterMap_polytime (fun _ : VerifierLetter => (none : Option Unit)) ()
  let F := machineComposition_polytime Z (wordAppendOne_polytime ()) ()
  let A : TM2ComputableInPolyTime rawVerifierInputTape unaryRationalWord (fun _ => 1) := by
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    simpa only [Function.comp_def,List.filterMap_none,List.nil_append,unaryRationalWord,List.replicate_one]
      using F.outputsFun (rawVerifierInputTape p)
  let B := unaryAddressInputOn blank A rawCoinCount_polytime
  let C := machineComposition_polytime B unaryOffsetRows_polytime none
  exact machineComposition_polytime C reverseUnaryRows_polytime none

private def coinAddressFrame (p : RawVerifierInstance) : List Unit × List (List Unit) :=
  (unaryRationalWord (trialSpare (rawCoherentNumerators p)).val,
    (unaryOffsetRows 1 (rawVerifierCoinCount p)).reverse)

private noncomputable def coinAddressFrame_polytime :
    TM2ComputableInPolyTime rawVerifierInputTape rowFrameTaggedEncoding coinAddressFrame := by
  let F := machineEncodedFanout_polytime rawCoinSpare_polytime rawCoinAddresses_polytime (.inl (.inl ())) () none
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  exact F.outputsFun p

private def coinPacketWord (p : List Unit × List Unit) : List CircuitPairLetter :=
  (zipWithDefaults false false (p.1.map (fun _ => true)) (p.2.map (fun _ => true))).reverse.map Sum.inl++
    [.inr (.left .hadamard)]

private def coinFramedWord (p : List Unit × List Unit) : List (Unit ⊕ Unit) :=
  framedRow p.2 p.1

private noncomputable def coinPacket_polytime :
    TM2ComputableInPolyTime coinFramedWord id coinPacketWord := by
  let A := wordFilterMap_polytime (fun x : Unit ⊕ Unit => some (x.map (fun _ => true) (fun _ => true))) (.inl false)
  let B := machineComposition_polytime A (taggedPadZip_polytime false false) (.inl false)
  let C := machineComposition_polytime B (wordReverse_polytime (false,false)) (false,false)
  let D := wordFilterMap_polytime (fun x : Bool × Bool => some (.inl x : CircuitPairLetter)) (.inl (false,false))
  let G := machineComposition_polytime D (wordAppendOne_polytime (.inr (.left .hadamard) : CircuitPairLetter))
    (.inl (false,false))
  let E := machineComposition_polytime C G (false,false)
  refine {toTM2ComputableAux:=E.toTM2ComputableAux,time:=E.time,outputsFun:=?_}
  intro p
  have he : (coinFramedWord p).filterMap (fun x : Unit ⊕ Unit => some (x.map (fun _ => true) (fun _ => true)))=
      (p.1.map (fun _ => true)).map Sum.inl++(p.2.map (fun _ => true)).map Sum.inr := by
    simp only [coinFramedWord,framedRow,List.filterMap_eq_map',List.map_append,List.map_map,Function.comp_def,Sum.map_inl,Sum.map_inr]
  have h := E.outputsFun (coinFramedWord p)
  have ht : taggedPadZip false false ((coinFramedWord p).filterMap
      (fun x : Unit ⊕ Unit => some (x.map (fun _ => true) (fun _ => true))))=
      zipWithDefaults false false (p.1.map (fun _ => true)) (p.2.map (fun _ => true)) := by
    rw [he,taggedPadZip,taggedLeft_concat,taggedRight_concat]
  simp only [Function.comp_def] at h
  rw [ht] at h
  simpa only [List.filterMap_eq_map',coinPacketWord,id] using h

private def coinPairedRows (p : RawVerifierInstance) : List (List Unit × List Unit) :=
  (coinAddressFrame p).2.map (fun row => (row,(coinAddressFrame p).1))

private noncomputable def rawCoinRows_polytime :
    TM2ComputableInPolyTime rawVerifierInputTape (encodedRows coinFramedWord) coinPairedRows := by
  let F := machineComposition_polytime coinAddressFrame_polytime (machineRowFrameTagged_polytime ()) (.inl ())
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,coinPairedRows,encodedRows,List.flatMap_map,id,coinFramedWord] using F.outputsFun p

private theorem coinWord_exact {w : ℕ} (a b : Fin w) (h : a≠b) :
    coinPacketWord (unaryRationalWord a.val,unaryRationalWord b.val)=circuitPairWord (hadamardInstruction a b h) := by
  simp only [coinPacketWord,unaryRationalWord,List.map_replicate,circuitPairWord,hadamardInstruction]

private theorem coinHadamardTape_exact {w : ℕ} (s : Fin w) (xs : List (Fin w)) (h : ∀ i∈xs, i≠s) :
    encodedRows coinPacketWord (xs.reverse.map (fun i => (unaryRationalWord i.val,unaryRationalWord s.val)))=
      circuitPairTape (coinHadamardCircuit s xs h) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.reverse_cons,List.map_append,coinHadamardCircuit,circuitPairTape,encodedRows,List.flatMap_append,
      List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      coinWord_exact x s (h x (List.mem_cons_self ..))]
    have e := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp only [circuitPairTape,encodedRows] at e
    rw [e]

private theorem rawCoinRows_exact (p : RawVerifierInstance) :
    coinPairedRows p=
      (trialCoinWires (rawCoherentNumerators p)).reverse.map
        (fun i => (unaryRationalWord i.val,unaryRationalWord (trialSpare (rawCoherentNumerators p)).val)) := by
  simp only [coinPairedRows,coinAddressFrame,List.map_reverse,unaryOffsetRows,
    List.map_map,Function.comp_def,Nat.mul_one,trialCoinWires,List.map_ofFn,trialCoinWire]
  apply congrArg List.reverse
  apply List.ext_getElem
  · simp only [List.length_map,List.length_range,List.length_ofFn,rawVerifierCoinCount_matches]
  · intro j hj hk
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn,unaryRationalWord]

/-- From the unrounded Hamiltonian and original bounds, generate every coin
wire and its spare wire, then emit the exact Hadamard prefix. -/
noncomputable def rawCoherentCoinGates_polytime :
    TM2ComputableInPolyTime rawVerifierInputTape
      (fun p => circuitPairTape (trialCoinGates (rawCoherentNumerators p))) id := by
  let F := machineComposition_polytime rawCoinRows_polytime (machineMapRows_polytime coinPacket_polytime (.inl ())) none
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  let zs := rawCoherentNumerators p
  have h := F.outputsFun p
  have he : encodedRows id ((coinPairedRows p).map coinPacketWord)=circuitPairTape (trialCoinGates zs) := by
    simpa only [rawCoinRows_exact,encodedRows,List.flatMap_map,id,zs,trialCoinGates] using
      coinHadamardTape_exact (trialSpare zs) (trialCoinWires zs) (by
        intro u hu
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
        exact trialCoinWire_ne_spare zs i)
  simpa only [Function.comp_def,he,zs,id] using h

end QMA1D
